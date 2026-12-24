# Language and verification reference

## Write a contract

Put one plain, synchronous function in a file. It must take at least one parameter. Annotate each parameter and the return type with `int` or `bool`. Use a docstring with one clause per line.

```python
def fits(start: int, length: int, end: int) -> bool:
    """
    requires 0 <= start <= end
    requires length >= 0
    ensures result == (start + length <= end)
    """
    return length <= end - start
```

- `requires` describes the input domain. With no preconditions, every input of the declared types is valid.
- `ensures` constrains the output. At least one such clause is required. The name `result` stands for the return value and is reserved.
- All clauses of the same kind apply together. Preconditions may refer to parameters. Postconditions may also refer to `result`. Local variables belong only to the implementation. In a contract, a parameter always stands for the value the caller passed, even if the body assigns a new one.
- A contract clause can use one implication, written `condition => consequence`. It imposes its consequence only when the condition holds.
- A `#` starts a comment that runs to the end of the line. The checker ignores it.
- Running the function in ordinary Python leaves the docstring inert. The caller must pass exact built-in values of the declared types and respect the preconditions.

## Supported expressions

| Construct | Accepted forms |
| --- | --- |
| Names | ASCII identifiers for parameters and local variables |
| Constants | Integers, `True`, `False` |
| Arithmetic | Integer `+`, `-`, unary `-` |
| Comparison | `==` and `!=` between values of the same type, integer order comparisons, chained comparisons |
| Logic | `and`, `or`, `not` on Booleans |
| Alternatives | `a if test else b` with a Boolean test and equal branch types |
| Statements | Assignment to one name with `=`, `+=` or `-=`; `if`, `elif` and `else`; `return` with a value |

Every path must end in a `return`, and no code may follow the point where all paths have returned. Assigning to a name again, parameters included, replaces its value for the code that follows. After an `if`, each name has the value from the branch that ran, so both branches must leave it with the same type. A name that only one branch defines cannot be used after the `if`.

The subset excludes imports, decorators, defaults, variadic or keyword-only parameters, functions with type parameters, calls, loops, recursion, collections, indexing, mutable objects and floating point. It treats Booleans and integers as distinct types. Multiplication and division are also outside this first version.

## What the checker asks

The [front end](../python_formal/frontend.py) compiles the source to check Python syntax and walks its abstract syntax tree without importing the module or calling the function. It replaces each name with its current value, joins the values from two branches and nests returns as conditional expressions. Each `return` appears once in the model, in source order, and the first one whose conditions hold decides the result. All accepted operations are total in the model.

Let `P(x)` be the preconditions, `Q(x, r)` the postconditions for candidate result `r`, and `f(x)` the translated body. The [checker](../python_formal/checker.py) asks Z3 the following questions in order and stops at the first problem.

| Query | Reported outcome |
| --- | --- |
| Can `P(x)` hold? | `EMPTY` if no such input exists. |
| Can `P(x) ∧ ¬Q(x, f(x))` hold? | `VIOLATION` with an input and its forbidden result. |
| Can `P(x) ∧ Q(x, r) ∧ Q(x, s) ∧ r ≠ s` hold? | `AMBIGUOUS` with an input and two allowed results. |

The last query ignores the implementation. A deterministic function can satisfy a contract that leaves several answers open. Projects that intentionally allow ties should interpret this result as a design choice.

An `OK` result combines three facts. The domain is inhabited, the model supplies one legal result for every valid input, and at most one result is legal per input. Z3 reasons over mathematical integers without a user-supplied upper bound.

## Commands and exit codes

```sh
python pf.py examples/interval.py
python pf.py examples/failures/empty.py
python pf.py examples/reader.py --lean MyReader.lean
```

The second command illustrates contradictory preconditions. The third requires Lean on `PATH`, an existing parent directory and a new filename ending in `.lean`.

| Exit | Result |
| ---: | --- |
| 0 | `OK`. When requested, the Lean export also succeeded. |
| 1 | `EMPTY`, `VIOLATION` or `AMBIGUOUS`. |
| 2 | Unsupported input, an inconclusive check, an invalid command or an I/O error. |

Each solver call has a five-second timeout. The Lean subprocess has a 45-second timeout. A timeout, an unknown solver result or a failed proof cannot yield `OK`. A failed automated proof alone does not refute the claim. Lean checks how the branches combine, so a long run of `if` statements can exceed its limit even when Z3 answers at once. About twenty in a row fit when they compare the same input. When each one tests a different input, eight can already be too many.

## Python API

```python
from pathlib import Path
from python_formal import parse, verify

program = parse(Path("examples/loose.py").read_bytes())
report = verify(program)
assert report.status == "AMBIGUOUS"
print(report.args)  # One witness input
print(report.outputs)  # Two distinct permitted results
```

`parse` accepts source bytes or text. Invalid Python can raise `SyntaxError`. Unsupported constructs raise `Unsupported`. An unknown Z3 result raises `Inconclusive`. Both custom exceptions are exported by `python_formal`.

## How to audit a proof

Open [Cookies.lean](../proofs/Cookies.lean) beside [fixed.py](../examples/fixed.py) and review three things.

1. **The namespace `Py`** says what each Python construct means. Its text comes from [semantics.lean](../python_formal/semantics.lean) and is the same in every proof, so one review is enough. A comment marks where the lemmas begin. Those need no review.
2. **`source`, `requires`, `ensures` and `inputs`** copy the function, its contract and its parameters, one construct at a time. Compare them with the Python file.
3. **The statement of `verified`**, the last theorem. Some input satisfies `requires`. For every such input, running `source` returns a value, and `ensures` allows that value and no other.

Lean checks everything else. The formulas that Z3 used appear as `pre`, `post` and `model`. The theorems `nonempty`, `correct` and `unique` are about them, and `pre_matches`, `post_matches` and `model_matches` prove that they agree with the copied code. A mistake in the translation makes one of these fail. When the code reuses a value that an `if` chose, or a long expression, the model names it `v1`, `v2` and so on instead of repeating it.

The [exporter](../python_formal/lean_export.py) writes the proofs without using Z3's verdict. Lean checks a concrete domain witness by evaluation. Its tactics split Boolean cases, simplify and use `omega` for linear integer arithmetic. If the model names values, the proofs first cover any values that satisfy the same equations, then supply the real ones. Each file includes `#print axioms` for inspection.

An `OK` without a Lean proof also relies on the Python translation. The tests run random programs in CPython and compare the results with the formulas and with the meanings in `Py`. They cannot establish equivalence for every program. The checker assumes trusted source files, sufficient resources and a working toolchain. It does not model device behavior, runtime changes to Python objects, or the intent behind a written contract.

[Back to Python Formal](../README.md)
