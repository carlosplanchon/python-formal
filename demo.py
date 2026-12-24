"""Run the three real Z3 checks and show the cookie puzzle in a terminal."""

import argparse
import tempfile
from pathlib import Path

import python_formal as pf
from python_formal.checker import solve, value

ROOT = Path(__file__).resolve().parent
SCENES = (
    ("loose", "Never give more than you have or more than the customer ordered."),
    ("broken", "Fill the order, or give all you have if there is too little."),
    ("fixed", "Same rule. The code gives the smaller number."),
)


def read(name):
    return pf.parse((ROOT / "examples" / (name + ".py")).read_bytes())


def allowed(program, stock=5, order=3):
    """Ask Z3 for every answer allowed for this small illustrative order."""
    facts = [
        program.pre,
        program.post,
        program.args["stock"] == stock,
        program.args["order"] == order,
    ]
    results = []
    while True:
        model = solve(*facts)
        if model is None:
            return sorted(results)
        if len(results) >= 20:
            raise pf.Inconclusive("Too many outputs for this small illustration.")
        answer = value(model, program.result)
        results.append(answer)
        facts.append(program.result != answer)


def amount(program, stock, order):
    model = solve(program.pre, program.args["stock"] == stock, program.args["order"] == order)
    if model is None:
        raise ValueError("Input outside the contract.")
    return value(model, program.body)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean", action="store_true", help="also generate and check the final proof")
    args = cli.parse_args()
    print("PYTHON FORMAL  /  The cookie machine\n")
    print("Five cookies in stock. You order three.")
    reports = []
    for i, (name, rule) in enumerate(SCENES, start=1):
        print(f"\n{i}. {rule}")
        p = read(name)
        report = pf.verify(p)
        reports.append(report.status)
        print("   In this example the machine gives", amount(p, 5, 3))
        print("   Allowed answers for this order", allowed(p))
        print("   Z3 check across all valid inputs  · ", report.status)
    if reports != ["AMBIGUOUS", "VIOLATION", "OK"]:
        raise SystemExit("An example has changed. Check the source files.")
    print("\nTry a trillion. The machine gives", amount(p, 5, 10**12))
    if args.lean:
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "Cookies.lean"
            pf.check_lean(p, report.args, path)
            print("Lean checked every theorem. See proofs/Cookies.lean for the proof.")
    print("\nThe last rule fixes exactly one answer for each valid pair of counts.")
    print("Z3 checks a translation of the code. The Lean proof also covers that translation.")


if __name__ == "__main__":
    main()
