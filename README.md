# Python Formal

**Can two functions obey the same rules and still disagree?**

Write a contract in the docstring of a small Python function. Python Formal uses Z3 to look for a counterexample to your code and for gaps in the contract itself. It can also generate a proof that Lean 4 checks.

[Try the demo](https://carlosplanchon.github.io/python-formal/) · [Watch the 30-second video](docs/cookies.mp4) · [Read a generated proof](proofs/Cookies.lean) · [Language and limits](docs/reference.md)

[![A machine has five cookies. You order three and get zero. Did it break the rule?](docs/preview.png)](docs/cookies.mp4)

## Try the demo

Open [the demo](https://carlosplanchon.github.io/python-formal/) in a browser. Pick an answer, change one rule, then change one line of code. **Code & proof** shows the checked examples. The page illustrates saved results. It also works offline: download the project and open [docs/index.html](docs/index.html).

To run Z3 yourself, use Python 3.11 to 3.15 from the project root.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install .
python demo.py
```

On Windows, create the environment with `py -3.12 -m venv .venv` and activate it with `.venv\Scripts\Activate.ps1` in PowerShell.

## The missing promise

A machine has five cookies. You ask for three. Its first two promises say it must give a nonnegative number, at most five and at most three. **Zero, one, two and three all qualify.** A machine that always gives zero obeys those rules.

The last `ensures` clause changes that. The machine must fill the order or empty its stock.

```python
def give(stock: int, order: int) -> int:
    """
    requires stock >= 0 and order >= 0
    ensures 0 <= result <= stock
    ensures result <= order
    ensures result == order or result == stock
    """
    return order if order <= stock else stock
```

| Experiment | Allowed when stock is 5 and order is 3 | Returned | Z3 verdict |
| --- | --- | --- | --- |
| [Upper bounds only](examples/loose.py) | 0, 1, 2, 3 | 0 | `AMBIGUOUS` |
| [Add the missing promise](examples/broken.py) | 3 | 0 | `VIOLATION` |
| [Change the return line](examples/fixed.py) | 3 | 3 | `OK` |

**Try a fourth case.** Delete only the last `ensures` from a copy of [fixed.py](examples/fixed.py). The function still returns three. Python Formal reports `AMBIGUOUS` because it checks uniqueness independently of the function body.

## Check one function

```sh
python-formal examples/fixed.py
```

```text
OK · give meets the contract, which specifies exactly one result for each valid input.
```

Try `python-formal examples/broken.py` for a counterexample. The solver can pick any valid input, including one cookie in stock and one ordered. The command returns exit code 1 for this deliberate failure.

The same CLI is available as `python -m python_formal`. To run the code of a checkout directly, install its dependency with `python -m pip install .` and use `python pf.py examples/fixed.py`.

## Check the proof in Lean

Install [Lean 4 via elan](https://lean-lang.org/install/) and use the version pinned in [lean-toolchain](lean-toolchain). Run these commands from the project root.

```sh
elan toolchain install leanprover/lean4:v4.19.0
python-formal examples/fixed.py --lean MyCookies.lean
lean MyCookies.lean
```

Choose a fresh filename. The exporter saves the file only after Lean checks every theorem in it. You can also run `lean proofs/Cookies.lean` directly with the Lean standard library.

| Theorem | What Lean checks |
| --- | --- |
| `nonempty` | At least one input satisfies the preconditions. |
| `correct` | For every valid input, the model returns a permitted value. |
| `unique` | Two permitted values for the same valid input must be equal. |
| `verified` | All three hold for the Python code itself, not only for the model that Z3 checked. |

## Beyond cookies

- [A reader receiving one more chunk](examples/reader.py) must distinguish an empty final chunk from a stalled transfer. Explore the [FirmaUY-inspired example](docs/reader.md) and its three failure cases.
- [An interval check](examples/interval.py) uses subtraction in the code and addition in the contract. Its [proof](proofs/Interval.lean) covers a Boolean result.

## Related Work

### Does the contract determine the answer?

Kuncak et al. describe a non-uniqueness check in [*Complete Functional Synthesis*](https://lara.epfl.ch/~kuncak/papers/KuncakETAL10CompleteFunctionalSynthesis.pdf) (PLDI 2010). They hold the inputs fixed and ask whether two distinct outputs can satisfy the same constraints. Python Formal uses this test in its [ambiguity check](python_formal/checker.py).

[Quodlang](https://github.com/quod-lang/quodlang) also uses Z3 to show an input and two permitted results. Its [`clamp` example](https://dev.to/malek_aitouaret_f026758c/a-compiler-that-refuses-a-contract-that-says-too-little-5521) illustrates the same gap as the cookie machine. Requiring the output to lie between 0 and 1 still allows either integer when the input is 0. The missing rule says to preserve an input that is already in range.

[*DafnyCert*](https://arxiv.org/abs/2611.15548) (Silva et al., 2026, Definition 2.1) calls a specification strong when it admits at least one input and exactly one output for every admitted input. The [cookie proof](proofs/Cookies.lean) splits that argument into three parts. `nonempty` supplies a valid input, `correct` uses the implementation to exhibit a permitted output for each valid input, and `unique` rules out a second answer.

### From Python to proofs

[*PastaLean*](https://arxiv.org/abs/2610.34205) translates Python programs and their contracts into Lean 4 definitions and theorems. [Deppy](https://github.com/thehalleyyoung/deppy) supports Z3 verification and Lean 4 export for annotated Python functions. Python Formal combines these techniques in a small language where you can [remove a single promise](#the-missing-promise), keep the implementation unchanged, and see why the contract now admits a second answer.

## Scope

This research prototype accepts one pure function per file, with integers, Booleans, local variables and `if`/`else` statements. It rejects loops, calls, mutable objects and floating-point arithmetic. Use trusted inputs.

Z3 relies on the translation from Python to symbolic expressions. The Lean proof does not. Each proof file carries a copy of the code, says what every Python construct means and proves that the symbolic expressions agree. What remains to trust is Lean, those [meanings](python_formal/semantics.lean) and the [copy](python_formal/lean_source.py). The tests compare all of it with Python on random programs.

A contract can also specify the wrong goal precisely. Replace every promise with `ensures result == 0` and the body with `return 0`. Both checkers can accept a machine that hands out nothing.

[How the checker works](docs/reference.md) · [Tests and contributions](CONTRIBUTING.md) · [MIT license](LICENSE)

The offline demo embeds DM Sans and Fraunces under the SIL Open Font License 1.1. The HTML includes the font notices and license text.
