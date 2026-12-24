"""Exercise the dialect boundary, solver outcomes and order of the checks."""

import unittest
from unittest.mock import patch

import z3 as z

import python_formal as pf


def function(body="x", spec="ensures result == x", signature="x: int"):
    return f'def f({signature}) -> int:\n    """{spec}"""\n    return {body}\n'


class CheckerTests(unittest.TestCase):
    def test_an_exact_rule_can_still_be_useless(self):
        p = pf.parse(function("0", "ensures result == 0"))
        self.assertEqual(pf.verify(p).status, "OK")

    def test_no_artificial_integer_bound(self):
        p = pf.parse(function(f"x if x < {10**40} else -1"))
        report = pf.verify(p)
        self.assertEqual(report.status, "VIOLATION")
        self.assertGreaterEqual(report.args["x"], 10**40)

    def test_violation_precedes_ambiguity(self):
        report = pf.verify(pf.parse(function("-1", "ensures result >= 0")))
        self.assertEqual(report.status, "VIOLATION")

    def test_first_matching_guard_wins(self):
        source = '''def sign(x: int) -> int:
    """
    ensures x >= 0 => result == 1
    ensures x < 0 => result == -1
    """
    if x >= 0:
        return 1
    if x == 0:
        return 0
    return -1
'''
        self.assertEqual(pf.verify(pf.parse(source)).status, "OK")

    def test_comments_never_change_the_contract(self):
        source = '''def f(size: int, more: bool) -> int:
    """
    requires size >= 0
    ensures more => result == size
    ensures not more => result == 0
    ensures result > 0
    """
    return size if more else 0
'''
        plain = pf.parse(source)
        self.assertEqual(pf.verify(plain).status, "VIOLATION")
        for clause in (
            "requires size >= 0",
            "ensures more => result == size",
            "ensures result > 0",
        ):
            for comment in ("# note", "# => more", "# it's (open"):
                with self.subTest(clause=clause, comment=comment):
                    program = pf.parse(source.replace(clause, f"{clause}  {comment}"))
                    self.assertTrue(program.pre.eq(plain.pre))
                    self.assertTrue(program.post.eq(plain.post))
        with self.assertRaises(SyntaxError):
            pf.parse(function(spec="ensures # result == x"))

    def test_boolean_result_can_be_ambiguous(self):
        source = 'def flag(x: bool) -> bool:\n    """ensures True"""\n    return x'
        report = pf.verify(pf.parse(source))
        self.assertEqual(report.status, "AMBIGUOUS")
        self.assertEqual(set(report.outputs), {False, True})
        self.assertTrue(all(type(v) is bool for v in report.outputs))

    def test_reject_unsupported_expressions(self):
        for body in (
            "True",
            "x or True",
            "x + 1.0",
            "x // 2",
            "x / 2",
            "x * x",
            "len(x)",
            "x[0]",
            "x.value",
            "f(x)",
            "unknown",
            "x + True",
            "0 if x else 1",
            "0 if x == 0 else True",
            "x == False",
        ):
            with self.subTest(expression=body), self.assertRaises(pf.Unsupported):
                pf.parse(function(body))

    def test_reject_unsupported_structure(self):
        for source in (
            function(spec="ensures 1"),
            function(spec="requires x >= 0"),
            function(spec="requires result > 0\nensures True"),
            function(spec="ensures False => False => True"),
            function(signature="x"),
            function(signature="x: int = 1"),
            function(signature="x: float"),
            function(signature="result: int"),
            function().replace("return x", "while False:\n        pass\n    return x"),
            function().replace("return x", "if x > 0:\n        return x"),
            "import os\n" + function(),
            "@decorator\n" + function(),
            function() + function(),
        ):
            with self.subTest(source=source), self.assertRaises(pf.Unsupported):
                pf.parse(source)

    def test_statements_match_conditional_expressions(self):
        for expected, body in (
            (
                "x if x > 0 else -x",
                "if x > 0:\n        return x\n    else:\n        return -x",
            ),
            (
                "1 if x > 0 else 0 if x == 0 else -1",
                "if x > 0:\n        return 1\n    elif x == 0:\n        return 0\n"
                "    else:\n        return -1",
            ),
            (
                "x if x > 0 else -x",
                "if x > 0:\n        y = x\n    else:\n        y = -x\n    return y",
            ),
            (
                "1 if x > 0 else x + 1",
                "if x > 0:\n        return 1\n    else:\n        y = x\n    return y + 1",
            ),
            (
                "9 if x >= 0 and x > 9 else 0 if not x >= 0 else x",
                "if x >= 0:\n        if x > 9:\n            return 9\n"
                "    else:\n        return 0\n    return x",
            ),
            ("x + 1", "x = x + 1\n    return x"),
            ("x + 1 - x", "y = x\n    y += 1\n    y -= x\n    return y"),
            ("x if x > 0 else 0", "y = 0\n    if x > 0:\n        y = x\n    return y"),
            # Names that saw the old value keep it after the parameter changes.
            ("x - 0", "y = x\n    x = 0\n    return y - x"),
            ("0 if x > 9 else x", "big = x > 9\n    if big:\n        x = 0\n    return x"),
            # The second test reads the value that the first branch left.
            (
                "9 if (-x if x < 0 else x) > 9 else (-x if x < 0 else x)",
                "if x < 0:\n        x = -x\n    if x > 9:\n        x = 9\n    return x",
            ),
        ):
            with self.subTest(body=body):
                program = pf.parse(function().replace("return x", body))
                self.assertTrue(program.body.eq(pf.parse(function(expected)).body), program.body)

    def test_reject_branches_with_an_unclear_result(self):
        for message, body in (
            ("return on every path", "if x > 0:\n        return x"),
            ("return on every path", "if x > 0:\n        return x\n    else:\n        y = x"),
            ("unbound name: y", "if x > 0:\n        y = x\n    return y"),
            (
                "unbound name: y",
                "if x > 0:\n        y = x\n    else:\n        return y\n    return x",
            ),
            ("same type", "if x > 0:\n        y = x\n    else:\n        y = True\n    return x"),
            ("same type", "y = 0\n    if x > 0:\n        y = True\n    return y"),
            ("unreachable code", "return x\n    return x"),
            # This yield never runs, yet it makes Python return a generator instead of x.
            (
                "unreachable code",
                "if x > 0:\n        return x\n    else:\n        return x\n    yield x",
            ),
        ):
            with self.subTest(body=body), self.assertRaisesRegex(pf.Unsupported, message):
                pf.parse(function().replace("return x", body))

    def test_reject_unsupported_assignments(self):
        for message, body in (
            ("invalid name: result", "result = x\n    return result"),
            ("unbound name: y", "y += x\n    return y"),
            ("unsupported expression: x \\* 2", "x *= 2\n    return x"),
            ("expected int", "x += True\n    return x"),
            ("expected int", "x = x > 0\n    return x"),
            ("unsupported statement", "x[0] += 1\n    return x"),
            ("unsupported statement", "x = y = 0\n    return x"),
        ):
            with self.subTest(body=body), self.assertRaisesRegex(pf.Unsupported, message):
                pf.parse(function().replace("return x", body))

    def test_many_updates_in_a_row(self):
        # Written out as text, this model would repeat the first value about 2**40 times.
        updates = "".join(f"    if x > {i}:\n        y += 1\n" for i in range(40))
        source = function(spec="requires 0 <= x <= 40\n    ensures result == x")
        source = source.replace("    return x", f"    y = 0\n{updates}    return y")
        self.assertEqual(pf.verify(pf.parse(source)).status, "OK")

    def test_unknown_never_counts_as_success(self):
        p = pf.parse(function())
        with patch.object(z.Solver, "check", return_value=z.unknown):
            with self.assertRaises(pf.Inconclusive):
                pf.verify(p)
