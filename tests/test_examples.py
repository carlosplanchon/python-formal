"""Check the worked examples and compare their symbolic models with CPython."""

import itertools
import unittest

import z3 as z

import demo
import python_formal as pf
from examples import broken, fixed, loose
from examples.failures import limit, no_progress
from examples.interval import fits
from examples.reader import accumulate
from python_formal.checker import solve


def replay(program, *args, term=None):
    """Give the value of a formula for one input. The default is the result of the function."""
    pairs = []
    for symbol, arg in zip(program.args.values(), args, strict=True):
        pairs.append((symbol, z.BoolVal(arg) if type(arg) is bool else z.IntVal(arg)))
    term = program.body if term is None else term
    term = z.simplify(z.substitute(term, *pairs))
    if z.is_int_value(term):
        return term.as_long()
    if z.is_true(term) or z.is_false(term):
        return z.is_true(term)
    raise AssertionError(f"Expected a concrete value, got {term}")


def load(source, name):
    namespace = {}
    exec(source, namespace)
    return pf.parse(source), namespace[name]


class CookieTests(unittest.TestCase):
    def test_story(self):
        for name, expected, answers, shipped in [
            ("loose", "AMBIGUOUS", [0, 1, 2, 3], 0),
            ("broken", "VIOLATION", [3], 0),
            ("fixed", "OK", [3], 3),
        ]:
            with self.subTest(example=name):
                program = demo.read(name)
                self.assertEqual(pf.verify(program).status, expected)
                self.assertEqual(demo.allowed(program), answers)
                self.assertEqual(demo.amount(program, 5, 3), shipped)

    def test_correct_code_with_a_weak_contract(self):
        source = (demo.ROOT / "examples/fixed.py").read_text(encoding="utf-8")
        source = source.replace("    ensures result == order or result == stock\n", "")
        program = pf.parse(source)
        self.assertEqual(demo.amount(program, 5, 3), 3)
        report = pf.verify(program)
        self.assertEqual(report.status, "AMBIGUOUS")
        self.assertNotEqual(*report.outputs)
        for output in report.outputs:
            self.assertLessEqual(0, output)
            self.assertLessEqual(output, min(report.args.values()))

    def test_counterexample_replays_in_python(self):
        report = pf.verify(demo.read("broken"))
        self.assertEqual(report.status, "VIOLATION")
        self.assertEqual(broken.give(**report.args), report.outputs[0])
        self.assertGreater(fixed.give(**report.args), report.outputs[0])

    def test_large_orders(self):
        program = demo.read("fixed")
        self.assertEqual(demo.amount(program, 5, 10**12), 5)
        self.assertEqual(demo.amount(program, 10**60, 10**50), 10**50)

    def test_python_and_symbolic_cookies_agree(self):
        for name, function in [
            ("loose", loose.give),
            ("broken", broken.give),
            ("fixed", fixed.give),
        ]:
            program = demo.read(name)
            for stock, order in itertools.product(range(7), [*range(100), 10**12]):
                actual = replay(program, stock, order)
                self.assertIs(type(actual), int)
                self.assertEqual(actual, function(stock, order))
                if name == "fixed":
                    self.assertEqual(actual, min(stock, order))


class BranchTests(unittest.TestCase):
    source = '''def price(total: int, member: bool) -> int:
    """
    requires total >= 0
    ensures member or total >= 100 => result == total
    ensures not member and total < 100 => result == total + 5
    """
    if member:
        fee = 0
    elif total < 100:
        fee = 5
    else:
        return total
    return total + fee
'''

    def test_python_and_symbolic_branches_agree(self):
        program, price = load(self.source, "price")
        self.assertEqual(pf.verify(program).status, "OK")
        for total, member in itertools.product((0, 1, 99, 100, 101, 10**40), (True, False)):
            self.assertEqual(replay(program, total, member), price(total, member))

    def test_wrong_branch_has_a_counterexample_in_python(self):
        wrong = self.source.replace("elif total < 100", "elif total <= 100")
        program, price = load(wrong, "price")
        report = pf.verify(program)
        self.assertEqual(report.status, "VIOLATION")
        self.assertEqual(report.args, {"total": 100, "member": False})
        self.assertEqual(price(**report.args), report.outputs[0])


class ReassignmentTests(unittest.TestCase):
    # The body changes both parameters. The contract still means the values the caller passed.
    source = '''def withdraw(balance: int, amount: int) -> int:
    """
    requires balance >= 0
    ensures 0 <= amount <= balance => result == balance - amount
    ensures amount < 0 or amount > balance => result == balance
    """
    if amount < 0 or amount > balance:
        amount = 0
    balance -= amount
    return balance
'''

    def test_python_and_symbolic_updates_agree(self):
        program, withdraw = load(self.source, "withdraw")
        self.assertEqual(pf.verify(program).status, "OK")
        for args in itertools.product((0, 1, 5, 10**40), (-1, 0, 1, 5, 6, 10**40)):
            self.assertEqual(replay(program, *args), withdraw(*args), args)

    def test_missing_guard_has_a_counterexample_in_python(self):
        wrong = self.source.replace("if amount < 0 or amount > balance:", "if amount > balance:")
        program, withdraw = load(wrong, "withdraw")
        report = pf.verify(program)
        self.assertEqual(report.status, "VIOLATION")
        self.assertLess(report.args["amount"], 0)
        self.assertEqual(withdraw(**report.args), report.outputs[0])
        self.assertGreater(report.outputs[0], report.args["balance"])


class ReaderTests(unittest.TestCase):
    def test_pass_and_empty_domain(self):
        self.assertEqual(pf.verify(demo.read("reader")).status, "OK")
        self.assertEqual(pf.verify(demo.read("interval")).status, "OK")
        self.assertEqual(pf.verify(demo.read("failures/empty")).status, "EMPTY")

    def test_boundary_cases(self):
        self.assertEqual(accumulate(4095, 1, 4096, False), 4096)
        self.assertEqual(accumulate(4095, 2, 4096, False), -1)
        self.assertEqual(accumulate(4, 0, 4096, True), -1)
        self.assertEqual(accumulate(4, 0, 4096, False), 4)

    def test_counterexamples_replay_in_python(self):
        for name, function in [
            ("limit", limit.accumulate),
            ("no_progress", no_progress.accumulate),
        ]:
            report = pf.verify(demo.read(f"failures/{name}"))
            self.assertEqual(report.status, "VIOLATION")
            self.assertEqual(function(**report.args), report.outputs[0])
            self.assertNotEqual(accumulate(**report.args), report.outputs[0])

    def test_two_allowed_results(self):
        p = demo.read("failures/ambiguous")
        report = pf.verify(p)
        self.assertEqual(report.status, "AMBIGUOUS")
        self.assertTrue(report.args["more"])
        self.assertEqual(report.args["size"], 0)
        self.assertEqual(set(report.outputs), {-1, report.args["received"]})
        self.assertIsNone(solve(p.pre, z.Not(p.spec(p.body))))
        for result in (-1, 4):
            self.assertIsNotNone(
                solve(
                    p.pre,
                    p.post,
                    p.args["received"] == 4,
                    p.args["size"] == 0,
                    p.args["limit"] == 4096,
                    p.args["more"],
                    p.result == result,
                )
            )

    def test_omission_alone_leaves_room_for_a_different_reader(self):
        src = (demo.ROOT / "examples/reader.py").read_text(encoding="utf-8")
        src = src.replace("ensures size == 0 and more => result == -1", "")
        self.assertEqual(pf.verify(pf.parse(src)).status, "AMBIGUOUS")

    def test_python_and_symbolic_reader_and_interval_agree(self):
        limits = (0, 1, 2, 3, 4, 4096, 10**40)
        for name, function, cases in [
            ("reader", accumulate, itertools.product(limits, limits, limits, (True, False))),
            ("interval", fits, itertools.product(limits, repeat=3)),
        ]:
            program = demo.read(name)
            for args in cases:
                if args[0] <= args[2]:
                    result = replay(program, *args)
                    expected = function(*args)
                    self.assertEqual(result, expected, args)
                    self.assertIs(type(result), type(expected))
