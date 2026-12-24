"""Keep the shipped examples, generated proofs and offline demo in agreement."""

import ast
import json
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import z3 as z

import demo
import python_formal as pf
from python_formal.frontend import CMP
from python_formal.lean_export import INFIX, emit

PAIRS = (("fixed", "Cookies"), ("reader", "Reader"), ("interval", "Interval"))
PROOFS = demo.ROOT / "proofs"


def count(n):
    """Count up to x with n updates. Each one uses the previous value twice."""
    updates = "".join(f"    if x > {i}:\n        y += 1\n" for i in range(n))
    return f'''def count(x: int) -> int:
    """
    requires 0 <= x <= {n}
    ensures result == x
    """
    y = 0
{updates}    return y
'''


def ordered(names):
    """Check that the inputs start at zero or more and never go down, one flag update at a time."""
    pairs = list(zip(["0", *names], names))
    updates = "".join(f"    if ok and {b} < {a}:\n        ok = False\n" for a, b in pairs)
    return f'''def ordered({", ".join(f"{name}: int" for name in names)}) -> bool:
    """ensures result == ({" and ".join(f"{a} <= {b}" for a, b in pairs)})"""
    ok = True
{updates}    return ok
'''


class ArtifactTests(unittest.TestCase):
    def test_proof_snapshots_are_current(self):
        for example, proof in PAIRS:
            program = demo.read(example)
            # All examples admit a zero input. Keep snapshots independent of solver choices.
            witness = {
                key: False if arg.sort().name() == "Bool" else 0
                for key, arg in program.args.items()
            }
            expected = (PROOFS / f"{proof}.lean").read_text(encoding="utf-8")
            self.assertEqual(emit(program, witness), expected)
            self.assertNotIn("sorry", expected)
            for claim in ("nonempty", "correct", "unique", "verified"):
                self.assertIn(f"theorem {claim}", expected)

    def test_models_name_values_instead_of_repeating_them(self):
        source = '''def cap(x: int) -> int:
    """ensures result == (9 if x > 9 or x < -9 else x if x >= 0 else -x)"""
    if x < 0:
        x = -x
    if x > 9:
        x = 9
    return x
'''
        model = emit(pf.parse(source), {"x": 0}).split("def model ")[1].split("\n\n")[0]
        self.assertEqual(
            model,
            "(p_x : Int) : Int :=\n"
            "  let v1 : Int := (if (p_x < (0 : Int)) then (- p_x) else p_x)\n"
            "  (if (v1 > (9 : Int)) then (9 : Int) else v1)",
        )

    def test_export_grows_with_the_code_and_not_with_its_paths(self):
        for write in (count, lambda n: ordered("abcdefghij"[:n])):
            with self.subTest(source=write(1)):
                programs = [pf.parse(write(n)) for n in (5, 10)]
                small, large = (len(emit(p, dict.fromkeys(p.args, 0))) for p in programs)
                self.assertLess(large, 2.5 * small)

    def test_few_flags_get_a_name(self):
        # Each named flag doubles the cases in the proof. One per update would never finish.
        program = pf.parse(ordered("abcdefgh"))
        model = emit(program, dict.fromkeys(program.args, 0)).split("def model ")[1]
        self.assertLessEqual(model.split("\n\n")[0].count(": Bool := decide"), 4)

    def test_offline_source_matches_examples_and_proof(self):
        page = (demo.ROOT / "docs/index.html").read_text(encoding="utf-8")
        data = page.split("const source = ", 1)[1]
        embedded = json.JSONDecoder().raw_decode(data)[0]
        files = [demo.ROOT / "examples" / f"{name}.py" for name, _ in demo.SCENES]
        files.append(PROOFS / "Cookies.lean")
        self.assertEqual(
            embedded,
            [{"name": path.name, "content": path.read_text(encoding="utf-8")} for path in files],
        )

    def test_existing_proof_survives(self):
        program = demo.read("fixed")
        with tempfile.TemporaryDirectory() as folder:
            target = Path(folder) / "Existing.lean"
            target.write_text("keep this", encoding="utf-8")
            with self.assertRaises(FileExistsError):
                pf.check_lean(program, pf.verify(program).args, target)
            self.assertEqual(target.read_text(encoding="utf-8"), "keep this")

    def test_empty_lean_output_or_sorry_never_succeeds(self):
        program = demo.read("fixed")
        with tempfile.TemporaryDirectory() as folder:
            target = Path(folder) / "Fake.lean"
            claims = "PF_give.nonempty PF_give.correct PF_give.unique PF_give.verified"
            for text in ("", claims + " sorryAx"):
                result = subprocess.CompletedProcess(["lean"], 0, stdout=text, stderr="")
                with patch("subprocess.run", return_value=result):
                    with self.assertRaises(pf.Inconclusive):
                        pf.check_lean(program, pf.verify(program).args, target)
                self.assertFalse(target.exists())


@unittest.skipUnless(shutil.which("lean"), "Lean is optional for a local Z3-only run")
class LeanTests(unittest.TestCase):
    def test_export_and_recheck_all_proofs(self):
        with tempfile.TemporaryDirectory() as folder:
            for example, proof in PAIRS:
                with self.subTest(proof=proof):
                    p = demo.read(example)
                    target = Path(folder) / f"{proof}.lean"
                    pf.check_lean(p, pf.verify(p).args, target)
                    self.assertTrue(target.is_file())
                    run = subprocess.run(
                        ["lean", str(PROOFS / target.name)],
                        capture_output=True,
                        text=True,
                        timeout=45,
                    )
                    self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
                    self.assertNotIn("sorryAx", run.stdout + run.stderr)

    def test_simple_correct_functions_get_a_proof(self):
        cases = {
            "count": count(10),
            "ordered": ordered("abcd"),
            "negate": '''def negate(a: bool) -> bool:
    """ensures result == (not a)"""
    return not a
''',
            "between": '''def between(x: int, low: int, high: int) -> bool:
    """ensures result == (low <= x <= high)"""
    return low <= x and x <= high
''',
            "both_or_neither": '''def both_or_neither(x: int, y: int) -> bool:
    """ensures result == ((0 <= x <= 9) == (0 <= y <= 9))"""
    return (0 <= x <= 9) == (0 <= y <= 9)
''',
            "clamp": '''def clamp(x: int, low: int, high: int) -> int:
    """
    requires low <= high
    ensures low <= result <= high
    ensures result == x or (x < low and result == low) or (x > high and result == high)
    """
    if x < low:
        y = low
    elif x > high:
        y = high
    else:
        y = x
    return y
''',
            "withdraw": '''def withdraw(balance: int, amount: int) -> int:
    """
    requires balance >= 0
    ensures 0 <= amount <= balance => result == balance - amount
    ensures amount < 0 or amount > balance => result == balance
    """
    if amount < 0 or amount > balance:
        amount = 0
    balance -= amount
    return balance
''',
            "sign": '''def sign(x: int) -> int:
    """
    ensures x > 0 => result == 1
    ensures x == 0 => result == 0
    ensures x < 0 => result == -1
    """
    if x > 0:
        return 1
    if x == 0:
        return 0
    return -1
''',
        }
        with tempfile.TemporaryDirectory() as folder:
            for name, source in cases.items():
                with self.subTest(name=name):
                    program = pf.parse(source)
                    target = Path(folder) / f"{name}.lean"
                    pf.check_lean(program, pf.verify(program).args, target)
                    self.assertTrue(target.is_file())

    def test_named_values_cannot_hide_a_wrong_update(self):
        for source in (
            count(6).replace("y += 1", "y += 2", 1),
            ordered("abcd").replace("d < c", "d <= c", 1),
        ):
            with self.subTest(source=source), tempfile.TemporaryDirectory() as folder:
                program = pf.parse(source)
                report = pf.verify(program)
                self.assertEqual(report.status, "VIOLATION")
                output = Path(folder) / "FalseClaim.lean"
                with self.assertRaisesRegex(pf.Inconclusive, "correct"):
                    pf.check_lean(program, dict.fromkeys(program.args, 0), output)
                self.assertFalse(output.exists())

    def test_lean_rejects_a_wrong_translation(self):
        # The same mistake in the code and in the contract goes unnoticed in the formulas alone.
        source = '''def below(x: int, limit: int) -> bool:
    """ensures result == (x < limit)"""
    return x < limit
'''
        for table, mistake in (
            (CMP, {ast.Lt: z.ArithRef.__le__}),
            (INFIX, {z.Z3_OP_LT: "≤"}),
        ):
            with self.subTest(mistake=mistake), tempfile.TemporaryDirectory() as folder:
                output = Path(folder) / "Below.lean"
                with patch.dict(table, mistake):
                    program = pf.parse(source)
                    report = pf.verify(program)
                    self.assertEqual(report.status, "OK")
                    with self.assertRaises(pf.Inconclusive) as error:
                        pf.check_lean(program, report.args, output)
                self.assertFalse(output.exists())
                axioms = [line for line in str(error.exception).splitlines() if "axioms" in line]
                failed = [line.split("'")[1] for line in axioms if "sorryAx" in line]
                self.assertEqual(failed, ["PF_below.verified"])

    def test_lean_rejects_false_claims_even_if_export_is_requested_directly(self):
        with tempfile.TemporaryDirectory() as folder:
            for name in ("broken", "failures/limit", "loose"):
                with self.subTest(name=name):
                    program = demo.read(name)
                    output = Path(folder) / "FalseClaim.lean"
                    with self.assertRaises(pf.Inconclusive):
                        pf.check_lean(program, pf.verify(program).args, output)
                    self.assertFalse(output.exists())
