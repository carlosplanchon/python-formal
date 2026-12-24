"""Compare random programs with CPython, which decides what the code means."""

import random
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

import z3 as z

import python_formal as pf
from python_formal import lean_source
from python_formal.lean_export import PRELUDE, Export
from tests.test_examples import replay

DEPTH = 2
VALUES = {"int": range(-4, 5), "bool": (False, True)}
ORDER = ("<", "<=", ">", ">=")
EQUAL = ("==", "!=")


class Sample:
    """A random function that the front end must accept. Each seed gives a different one."""

    def __init__(self, seed):
        self.random = random.Random(seed)
        pick = self.random.choice
        self.params = {name: pick(("int", "bool")) for name in "abc"[: pick((1, 2, 3))]}
        self.result = pick(("int", "bool"))
        requires = [self.clause(self.params) for _ in range(pick((0, 1, 1)))]
        ensures = [self.clause({**self.params, "result": self.result}) for _ in range(pick((1, 2)))]
        body, _ = self.block(self.params, DEPTH, end=True)
        params = ", ".join(f"{name}: {kind}" for name, kind in self.params.items())
        contract = [f"requires {text}" for text, _ in requires]
        contract += [f"ensures {text}" for text, _ in ensures]
        lines = ['"""', *contract, '"""', *body]
        self.source = f"def f({params}) -> {self.result}:\n    " + "\n    ".join(lines) + "\n"
        self.requires, self.ensures = ([code for _, code in part] for part in (requires, ensures))
        self.program = pf.parse(self.source)
        namespace = {}
        exec(self.source, namespace)
        self.function = namespace["f"]

    def chance(self, share):
        return self.random.random() < share

    def expression(self, kind, names, depth):
        """Use the given names, a dict from each one to its type."""
        pick = self.random.choice

        def part(kind):
            return self.expression(kind, names, depth - 1)

        if depth == 0 or self.chance(0.2):
            known = [name for name, other in names.items() if other == kind]
            constant = str(pick(range(4)) if kind == "int" else pick((True, False)))
            return pick([*known, *known, constant])
        if self.chance(0.15):
            return f"({part(kind)} if {part('bool')} else {part(kind)})"
        if kind == "int":
            return pick((f"({part('int')} {pick('+-')} {part('int')})", f"(-{part('int')})"))
        return pick(
            (
                f"({part('int')} {pick(ORDER + EQUAL)} {part('int')})",
                f"({part('int')} {pick(ORDER)} {part('int')} {pick(ORDER + EQUAL)} {part('int')})",
                f"({part('bool')} {pick(EQUAL)} {part('bool')})",
                f"({part('bool')} {pick(('and', 'or'))} {part('bool')})",
                f"(not {part('bool')})",
            )
        )

    def clause(self, names):
        """Write a contract clause and the same claim in plain Python."""
        claim = self.expression("bool", names, 2)
        if self.chance(0.5):
            return claim, claim
        test = self.expression("bool", names, 2)
        return f"{test} => {claim}", f"({claim} if {test} else True)"

    def assignment(self, names, nested):
        name = self.random.choice([*names, "m", "n"])
        kind = self.random.choice(("int", "bool"))
        if nested:
            # Both branches of an if must leave a name with the same type.
            kind = names.get(name, "int" if name == "m" else "bool")
        value = self.expression(kind, names, 2)
        if kind == names.get(name) == "int" and self.chance(0.5):
            return f"{name} {self.random.choice('+-')}= {value}"
        names[name] = kind
        return f"{name} = {value}"

    def block(self, names, depth, end):
        """Write some statements. Also give the names they leave, or None after a return."""
        names, lines = dict(names), []
        for _ in range(self.random.randint(1, 3)):
            if depth == 0 or self.chance(0.5):
                lines.append(self.assignment(names, nested=depth < DEPTH))
                continue
            test = self.expression("bool", names, 2)
            body, yes = self.block(names, depth - 1, end=self.chance(0.3))
            lines += [f"if {test}:", *(f"    {line}" for line in body)]
            no = names
            if self.chance(0.5):
                body, no = self.block(names, depth - 1, end=self.chance(0.3))
                lines += ["else:", *(f"    {line}" for line in body)]
            if yes is None and no is None:
                return lines, None
            yes, no = yes or no, no or yes
            names = {name: kind for name, kind in yes.items() if name in no}
        if end:
            lines.append(f"return {self.expression(self.result, names, 2)}")
            return lines, None
        return lines, names

    def inputs(self, count):
        for _ in range(count):
            yield {name: self.random.choice(VALUES[kind]) for name, kind in self.params.items()}

    def valid(self, args):
        return all(eval(code, {}, args) for code in self.requires)

    def allows(self, args, result):
        return all(eval(code, {}, {**args, "result": result}) for code in self.ensures)


class RandomTests(unittest.TestCase):
    def test_formulas_agree_with_python(self):
        for seed in range(100):
            sample = Sample(seed)
            p = sample.program
            for args in sample.inputs(5):
                with self.subTest(source=sample.source, args=args):
                    result = replay(p, *args.values())
                    self.assertIs(type(result), type(sample.function(**args)))
                    self.assertEqual(result, sample.function(**args))
                    self.assertEqual(replay(p, *args.values(), term=p.pre), sample.valid(args))
                    # The contract must also give the right answer for other results.
                    other = sample.random.choice(VALUES[sample.result])
                    post = p.spec(z.BoolVal(other) if type(other) is bool else z.IntVal(other))
                    allowed = replay(p, *args.values(), term=post)
                    self.assertEqual(allowed, sample.allows(args, other))

    def test_reports_agree_with_python(self):
        seen = set()
        for seed in range(100):
            sample = Sample(seed)
            report = pf.verify(sample.program)
            seen.add(report.status)
            with self.subTest(source=sample.source, report=report):
                if report.outputs:
                    self.assertTrue(sample.valid(report.args))
                allowed = [sample.allows(report.args, output) for output in report.outputs]
                if report.status == "VIOLATION":
                    self.assertEqual(list(report.outputs), [sample.function(**report.args)])
                    self.assertEqual(allowed, [False])
                    continue
                if report.status == "AMBIGUOUS":
                    self.assertNotEqual(*report.outputs)
                    self.assertEqual(allowed, [True, True])
                # The other reports make a claim about every valid input.
                for args in filter(sample.valid, sample.inputs(20)):
                    self.assertNotEqual(report.status, "EMPTY")
                    result = sample.function(**args)
                    self.assertTrue(sample.allows(args, result))
                    if report.status == "OK":
                        others = set(VALUES[sample.result]) - {result}
                        self.assertFalse(any(sample.allows(args, other) for other in others))
        self.assertEqual(seen, {"EMPTY", "VIOLATION", "AMBIGUOUS", "OK"})


# Print the result of the code and then the value of each clause, one line per input.
TABLE = """
def shown : Option Py.Val → String
  | some (.int n) => toString n
  | some (.bool b) => toString b
  | none => "none"

def table (code : List Py.Stmt) (contract : List Py.Expr)
    (rows : List (List (String × Py.Val))) : IO Unit :=
  for row in rows do
    let env := row.foldl (fun env (x, v) => env.set x v) Py.Env.empty
    let result := match Py.run code env with
      | some (.ret v) => some v
      | _ => none
    IO.println (" ".intercalate (shown result :: contract.map fun c => shown (c.eval env)))
"""


@unittest.skipUnless(shutil.which("lean"), "Lean is optional for a local Z3-only run")
class LeanTests(unittest.TestCase):
    def lean(self, text):
        with tempfile.TemporaryDirectory() as folder:
            file = Path(folder) / "Random.lean"
            file.write_text(PRELUDE + text, encoding="utf-8")
            run = subprocess.run(["lean", str(file)], capture_output=True, text=True, timeout=90)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        return run.stdout.splitlines()

    def test_semantics_agree_with_python(self):
        text, expected = [TABLE], []
        for seed in range(40):
            sample = Sample(seed)
            rows = []
            for args in sample.inputs(5):
                names = {**args, "result": sample.random.choice(VALUES[sample.result])}
                pairs = [
                    f'("{name}", .{"bool" if type(value) is bool else "int"} ({value}))'.lower()
                    for name, value in names.items()
                ]
                rows.append(f"[{', '.join(pairs)}]")
                contract = [eval(code, {}, names) for code in sample.requires + sample.ensures]
                answers = " ".join(map(str, [sample.function(**args), *contract])).lower()
                expected.append((sample.source, names, answers))
            p = sample.program
            code, contract = lean_source.block(p.code), lean_source.clauses(p.requires + p.ensures)
            text.append(f"#eval table {code} {contract} [{', '.join(rows)}]")
        lines = [line for line in self.lean("\n".join(text)) if line]
        for line, (source, names, answers) in zip(lines, expected, strict=True):
            with self.subTest(source=source, names=names):
                self.assertEqual(line, answers)

    def test_formulas_match_the_copied_code(self):
        text = []
        # The last three have a condition with many parts, tests that never change and x != x.
        for seed in (*range(10), 1050, 2000, 4076):
            e = Export(Sample(seed).program)
            text += [f"namespace Sample{seed}", e.definitions(), e.links(), f"end Sample{seed}"]
        self.assertNotIn("sorry", "\n".join(self.lean("\n".join(text))))
