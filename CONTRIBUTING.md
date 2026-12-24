# Contributing

A useful bug report includes a small function, its contract, one concrete input, the expected result and the actual report. For a translation mismatch, show the Python result next to the symbolic result. For a proof issue, include the Lean version and the smallest failing theorem.

## Local checks

Use an activated environment with Python 3.11 to 3.15 at the project root.

```sh
python -m pip install -e .
python -m unittest discover -s tests -v
python demo.py
```

With Lean available, run the full suite and the proof demo.

```sh
lean --version
python -m unittest discover -s tests -v
python demo.py --lean
```

Use Lean 4.19.0 as pinned in [lean-toolchain](lean-toolchain). The local suite skips seven subprocess tests when Lean is missing. The proof job in [.github/workflows/ci.yml](.github/workflows/ci.yml) requires the toolchain.

## Changing the language

For a new expression, document its Python behavior and its mathematical interpretation. Update the [front end](python_formal/frontend.py), the [Lean exporter](python_formal/lean_export.py) and the [reference](docs/reference.md). Give the expression a meaning in [semantics.lean](python_formal/semantics.lean) and a copy in [lean_source.py](python_formal/lean_source.py). Every proof trusts these two files, so keep them short and literal. Add the expression to the [random programs](tests/test_random.py), and include tests for valid inputs, rejected inputs and a deliberately wrong claim. Where possible, replay a solver witness in Python.

## Changing a worked example

Keep the function executable in Python and make the intended rule clear. Generate a proof to a fresh path, inspect it, then replace the matching example proof after review.

```sh
mkdir -p local-proofs
python pf.py examples/fixed.py --lean local-proofs/Cookies.lean
lean local-proofs/Cookies.lean
```

The stored proofs use zero and false as domain witnesses for reproducibility. Other witnesses are valid if they satisfy the preconditions. The tests compare the checked-in definitions with the exporter and verify the files embedded in the offline demo. If you change the cookie examples, update the `const source` array in [docs/index.html](docs/index.html) as well.

Open the HTML file offline, step through both answers, inspect the code and try ordering a trillion cookies. A final check with zero stock should give zero cookies.
