"""Check satisfiability, correctness and uniqueness in that order."""

from dataclasses import dataclass
from typing import Literal

import z3 as z

from .frontend import Program


class Inconclusive(Exception):
    """A failed check never counts as success."""


def solve(*conditions: z.BoolRef) -> z.ModelRef | None:
    """Return a witness for SAT and None only when Z3 establishes UNSAT."""
    solver = z.Solver()
    solver.set(timeout=5000)
    solver.add(*conditions)
    status = solver.check()
    if status == z.unsat:
        return None
    if status == z.sat:
        return solver.model()
    raise Inconclusive("Z3: " + solver.reason_unknown())


def value(model, expr):
    v = model.eval(expr, model_completion=True)
    return z.is_true(v) if z.is_bool(v) else v.as_long()


def inputs(program, model):
    return {name: value(model, arg) for name, arg in program.args.items()}


@dataclass
class Report:
    """A concrete input and, for a violation or ambiguity, relevant output values."""

    status: Literal["EMPTY", "VIOLATION", "AMBIGUOUS", "OK"]
    args: dict[str, int | bool]
    outputs: tuple[int | bool, ...] = ()


def verify(p: Program) -> Report:
    """Stop at the first failing obligation. Ambiguity depends only on the contract."""
    witness = solve(p.pre)
    if witness is None:
        return Report("EMPTY", {})
    bug = solve(p.pre, z.Not(p.spec(p.body)))
    if bug is not None:
        return Report("VIOLATION", inputs(p, bug), (value(bug, p.body),))

    # Neither candidate is tied to the implementation. Both share the exact same input.
    other = z.Const("s", p.result.sort())
    gap = solve(p.pre, p.post, p.spec(other), p.result != other)
    if gap is not None:
        return Report("AMBIGUOUS", inputs(p, gap), (value(gap, p.result), value(gap, other)))
    return Report("OK", inputs(p, witness))
