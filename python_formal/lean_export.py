"""Export formulas without treating a Z3 verdict as a Lean axiom."""

import subprocess
import tempfile
from collections import Counter
from importlib.resources import files
from pathlib import Path
from typing import NamedTuple

import z3 as z

from . import lean_source
from .checker import Inconclusive
from .frontend import Program, require

SEMANTICS = files(__package__).joinpath("semantics.lean").read_text(encoding="utf-8")
PRELUDE = f"""import Std

{SEMANTICS}
-- Lean's default gives up on conditions with many parts.
set_option synthInstance.maxSize 1000
"""

INFIX = {
    z.Z3_OP_ADD: "+",
    z.Z3_OP_SUB: "-",
    z.Z3_OP_GT: ">",
    z.Z3_OP_GE: "≥",
    z.Z3_OP_LT: "<",
    z.Z3_OP_LE: "≤",
    z.Z3_OP_AND: "∧",
    z.Z3_OP_OR: "∨",
    z.Z3_OP_IMPLIES: "→",
}

# A proof may repeat values of up to this many symbols. Omega handles them faster in place, but a
# value that uses the previous one twice doubles with every step, so longer ones keep their name.
LONG = 30


class Value(NamedTuple):
    """A value that the model names, with its Lean text."""

    name: str
    term: z.ExprRef
    text: str
    long: bool


def is_branch(term):
    return z.is_app_of(term, z.Z3_OP_ITE)


def written(term):
    """List the parts of a term as its text uses them. A Boolean branch writes its test twice."""
    parts = term.children()
    return [parts[0], *parts] if is_branch(term) and z.is_bool(term) else parts


def subterms(term):
    """List each distinct part once, after its own parts, and count its uses in the text."""
    order, uses = [], Counter()

    def visit(part):
        key = part.get_id()
        uses[key] += 1
        if uses[key] == 1:
            for child in written(part):
                visit(child)
            order.append(part)

    visit(term)
    return order, uses


def repeated(term):
    """Pick the values that deserve a name, in the order they are computed, and flag long ones."""
    order, uses = subterms(term)
    size, picked = {}, []
    for part in order:
        key = part.get_id()
        size[key] = 1 + sum(size[child.get_id()] for child in written(part))
        long = size[key] > LONG
        if uses[key] > 1 and (long or (is_branch(part) and z.is_int(part))):
            picked.append((part, long))
            if long:
                # From here on the text only shows the name. Fewer names also mean fewer cases,
                # because each named Boolean doubles them in the proof.
                size[key] = 1
    return picked


def formula(term, known={}):
    """Use Lean Int for integers and Prop for conditions. Known values appear by name."""
    if term.get_id() in known:
        return known[term.get_id()]
    op = term.decl().kind()
    if z.is_int_value(term):
        return f"({term.as_long()} : Int)"
    if z.is_true(term) or z.is_false(term):
        return str(term)
    if op == z.Z3_OP_UNINTERPRETED:
        name = str(term.decl().name())
        return f"({name} = true)" if z.is_bool(term) else name
    parts = [formula(child, known) for child in term.children()]
    if op in INFIX:
        return "(" + f" {INFIX[op]} ".join(parts) + ")"
    if op in (z.Z3_OP_UMINUS, z.Z3_OP_NOT):
        prefix = "¬" if op == z.Z3_OP_NOT else "-"
        return f"({prefix} {parts[0]})"
    if op in (z.Z3_OP_EQ, z.Z3_OP_DISTINCT, z.Z3_OP_IFF):
        left, right = parts
        eq = "↔" if z.is_bool(term.arg(0)) else "="
        same = f"({left} {eq} {right})"
        return f"(¬ {same})" if op == z.Z3_OP_DISTINCT else same
    if op == z.Z3_OP_ITE:
        c, t, e = parts
        if z.is_bool(term):
            return f"(({c} ∧ {t}) ∨ (¬ {c} ∧ {e}))"
        return f"(if {c} then {t} else {e})"
    raise ValueError(f"unsupported operator: {op}")


# Omega splits these two cases faster than an equation with an if inside.
BRANCH = """
theorem branch {c : Prop} [Decidable c] {v a b : Int} (h : v = if c then a else b) :
    (c ∧ v = a) ∨ (¬ c ∧ v = b) := by
  split at h <;> simp_all
"""

KIND = {"Int": "int", "Bool": "bool"}

# These rules run the copied code step by step until it matches the model word for word. They
# turn off Lean's shortcut for x = x, which could change a value after the model named it.
LOGIC = """-eq_self, -iff_self, Py.true_true, Bool.false_eq_true, decide_true, decide_false,
    decide_eq_true_eq, Bool.decide_eq_true, ne_eq, ite_self, Py.same_or"""
VALUES = f"""Py.Expr.eval, Py.Cmp.holds, Py.get_set, Py.negate_int, Py.ints_int, Py.compare_int,
    Py.compare_eq, Py.compare_ne, Py.opposite_bool, Py.both_bool, Py.either_bool, Py.arrow_bool,
    Py.test_same, Py.test_int, Py.test_bool, String.reduceBEq, cond_true, cond_false,
    {LOGIC}"""
CONTRACT = f"Py.all_none, Py.all_one, Py.all_more, Py.holds,\n    {VALUES}"
CODE = f"""Py.run, Py.Stmt.run, Py.some_map, Py.next_andThen, Py.ret_andThen, Py.test_next,
    Py.ret_test, Py.early_next, Py.early_goesOn, Py.goesOn_andThen, Py.goesOn_test, Py.next_ret,
    Py.next_goesOn, Py.early_same, Py.early_int, Py.early_bool, Py.get_join,
    {VALUES}"""


def evaluate(names, rules):
    # Record every step. Otherwise the kernel repeats them, and the work doubles with each branch.
    return f"simp -implicitDefEqProofs only [{', '.join(names)},\n    {rules}] <;> rfl"


def clauses(term):
    if z.is_and(term):
        return " ∧\n  ".join(map(formula, term.children()))
    return formula(term)


class Export:
    """One program in Lean, in parts that share the names of its parameters and values."""

    def __init__(self, p: Program):
        self.p = p
        self.args = list(p.args.values())
        self.names = " ".join(map(str, self.args))
        self.params = self.parameters()
        self.ret = str(p.result.sort())
        self.kind = KIND[self.ret]
        self.values, known = [], {}

        def text(term):
            return f"decide {formula(term, known)}" if z.is_bool(term) else formula(term, known)

        for term, long in repeated(p.body):
            v = Value(f"v{len(self.values) + 1}", term, text(term), long)
            self.values.append(v)
            known[term.get_id()] = f"({v.name} = true)" if z.is_bool(term) else v.name
        self.body = text(p.body)

    def parameters(self, expr=None):
        # Keep the argument order even for parameters a definition ignores.
        used = {x.get_id() for x in (self.args if expr is None else subterms(expr)[0])}
        return " ".join(f"({'' if x.get_id() in used else '_'}{x} : {x.sort()})" for x in self.args)

    def proof(self, extra=()):
        """Prove a goal about formulas, with two cases for each Boolean."""
        steps = [f"cases {x}" for x in [*filter(z.is_bool, self.args), *extra]]
        if self.ret == "Bool":
            # Unwrap the model first. Otherwise simp pushes decide inward, where omega cannot read it.
            steps.append("(try simp only [decide_eq_true_eq] at *)")
        # Avoid simp_all. It rewrites hypotheses with each other and can lose facts omega needs.
        return " <;> ".join([*steps, "(try simp at *)", "omega"])

    def for_any_values(self, goal, steps):
        """Prove the goal for any values that satisfy the equations. Then supply the real ones."""
        lines = ["have steps"]
        for v in self.values:
            lines.append(f"    ({v.name} : {v.term.sort()}) (h{v.name} : {v.name} = {v.text})")
        lines += [f"    : {goal} := by", *(f"  {step}" for step in steps)]
        return "\n  ".join([*lines, "exact steps" + " _ rfl" * len(self.values)])

    def definitions(self) -> str:
        p = self.p
        sets = [f'|>.set "{k}" (.{KIND[str(v.sort())]} {v})' for k, v in p.args.items()]
        inputs = "\n    ".join(["Py.Env.empty", *sets])
        lets = "".join(f"  let {v.name} : {v.term.sort()} := {v.text}\n" for v in self.values)
        return f"""def source : List Py.Stmt := {lean_source.block(p.code)}

def requires : List Py.Expr := {lean_source.clauses(p.requires)}

def ensures : List Py.Expr := {lean_source.clauses(p.ensures)}

def inputs {self.params} : Py.Env :=
  {inputs}

-- Z3 checked the next three formulas. The theorems below tie them to the code above.
def pre {self.parameters(p.pre)} : Prop :=
  {clauses(p.pre)}

def post {self.parameters(p.post)} (r : {self.ret}) : Prop :=
  {clauses(p.post)}

def model {self.parameters(p.body)} : {self.ret} :=
{lets}  {self.body}
"""

    def claims(self, witness) -> str:
        """Prove the claims about the formulas. Only nonempty uses the concrete input."""
        names, params = self.names, self.params
        values = ", ".join(str(witness[k]).lower() for k in self.p.args)
        helper = ""
        correct = ["unfold pre at _h", "unfold post model", self.proof()]
        if self.values:
            split = [
                v.name for v in self.values if v.long and is_branch(v.term) and z.is_int(v.term)
            ]
            flags = [v.name for v in self.values if z.is_bool(v.term)]
            correct = [f"replace h{name} := branch h{name}" for name in split]
            correct += ["unfold pre at _h", "unfold post", self.proof(flags)]
            short = [f"h{v.name}" for v in self.values if not v.long]
            if short:
                correct.insert(0, "subst " + " ".join(short))
            goal = f"({self.body})" if self.ret == "Bool" else self.body
            correct = [self.for_any_values(f"post {names} {goal}", correct)]
            helper = BRANCH if split else ""
        correct = "\n  ".join(correct)
        return f"""{helper}
theorem nonempty : ∃ {names}, pre {names} := by
  exact ⟨{values}, by unfold pre; decide⟩

theorem correct {params} (_h : pre {names}) :
    post {names} (model {names}) := by
  {correct}

theorem unique {params} (r s : {self.ret}) (_h : pre {names})
    (hr : post {names} r) (hs : post {names} s) : r = s := by
  unfold pre at _h
  unfold post at hr hs
  {self.proof(["r", "s"] if self.ret == "Bool" else [])}
"""

    def links(self) -> str:
        """Prove that the formulas mean the same as the copied code."""
        names, params, kind = self.names, self.params, self.kind
        if self.values:
            equations = [f"h{v.name}" for v in self.values]
            uses = [f"← {name}" for name in equations]
            steps = [
                f"try simp only [{LOGIC}] at {' '.join(equations)}",
                evaluate(["source", "inputs", *uses], CODE),
            ]
            goal = f"Py.run source (inputs {names}) = some (.ret (.{kind} ({self.body})))"
            model = self.for_any_values(goal, steps)
        else:
            model = evaluate(["source", "inputs", "model"], CODE)
        return f"""theorem model_matches {params} :
    Py.run source (inputs {names}) = some (.ret (.{kind} (model {names}))) := by
  {model}

theorem pre_matches {params} :
    Py.all (inputs {names}) requires ↔ pre {names} := by
  {evaluate(["requires", "inputs", "pre"], CONTRACT)}

theorem post_matches {params} (r : {self.ret}) :
    Py.all ((inputs {names}).set "result" (.{kind} r)) ensures ↔ post {names} r := by
  {evaluate(["ensures", "inputs", "post"], CONTRACT)}
"""


def emit(p: Program, witness: dict[str, int | bool]) -> str:
    """Use one concrete input in nonempty. The other claims quantify over all inputs."""
    for name, arg in p.args.items():
        expected = bool if z.is_bool(arg) else int
        require(type(witness.get(name)) is expected, f"invalid witness for {name}")
    e = Export(p)
    names, kind, commas = e.names, e.kind, e.names.replace(" ", ", ")
    return f"""-- Generated by Python Formal. Compare source, requires and ensures with the Python file.
-- The last theorem, verified, is about them. The namespace Py says what each construct means.
{PRELUDE}
namespace PF_{p.name}

{e.definitions()}{e.claims(witness)}
{e.links()}
/-- Some input satisfies the contract. For every such input the code returns a value, and that
value is the only one the contract allows. -/
theorem verified :
    (∃ {names}, Py.all (inputs {names}) requires) ∧
    ∀ {names}, Py.all (inputs {names}) requires →
      ∃ r, Py.run source (inputs {names}) = some (.ret (.{kind} r)) ∧
        ∀ s, Py.all ((inputs {names}).set "result" (.{kind} s)) ensures ↔ s = r := by
  constructor
  · obtain ⟨{commas}, h⟩ := nonempty
    exact ⟨{commas}, (pre_matches {names}).mpr h⟩
  · intro {names} h
    have h := (pre_matches {names}).mp h
    refine ⟨model {names}, model_matches {names}, fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
    · exact unique {names} s _ h ((post_matches {names} s).mp hs) (correct {names} h)
    · exact (post_matches {names} s).mpr (hs ▸ correct {names} h)

#print axioms nonempty
#print axioms correct
#print axioms unique
#print axioms verified

end PF_{p.name}
"""


def check_lean(p: Program, witness: dict[str, int | bool], destination: Path) -> None:
    """Save only after Lean checks the generated file. Never overwrite a proof."""
    require(destination.suffix == ".lean", "the output path must end in .lean")
    if destination.exists():
        raise FileExistsError(f"proof file already exists: {destination}")
    source = emit(p, witness)
    with tempfile.TemporaryDirectory() as temp:
        test = Path(temp) / "Check.lean"
        test.write_text(source, encoding="utf-8")
        run = subprocess.run(["lean", str(test)], capture_output=True, text=True, timeout=45)
    report = run.stdout + run.stderr
    # Check for every #print axioms message as well as the process exit code.
    claims = ("nonempty", "correct", "unique", "verified")
    missing = any(f"PF_{p.name}.{claim}" not in report for claim in claims)
    if run.returncode or missing or "sorryAx" in report:
        raise Inconclusive("Lean could not verify the theorems.\n" + report)
    with destination.open("x", encoding="utf-8") as f:
        f.write(source)
