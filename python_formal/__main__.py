"""Check a contract on one pure Python function with Z3 and optional Lean 4 proofs."""

import argparse
import subprocess
import sys
from pathlib import Path

import z3 as z

from . import Inconclusive, Unsupported, __version__, check_lean, parse, verify


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--version", action="version", version=f"Python Formal {__version__}")
    parser.add_argument("program", type=Path, metavar="FILE.py", help="one annotated function")
    parser.add_argument(
        "--lean",
        type=Path,
        metavar="PROOF.lean",
        help="prove the result with Lean and save a new proof file",
    )
    opts = parser.parse_args(argv)
    try:
        if opts.lean and opts.lean.suffix != ".lean":
            raise Unsupported("the output path must end in .lean")
        program = parse(opts.program.read_bytes())
        report = verify(program)
        args = ", ".join(f"{k}={v}" for k, v in report.args.items())
        call = f"{program.name}({args})"
        if report.status == "EMPTY":
            print("EMPTY · No input satisfies the preconditions.")
        elif report.status == "VIOLATION":
            print(f"VIOLATION · {call} returns {report.outputs[0]}, which the contract forbids.")
        elif report.status == "AMBIGUOUS":
            a, b = report.outputs
            print(
                f"AMBIGUOUS · The code meets the contract. For {call} the rules allow both {a} and {b}."
            )
        elif report.status == "OK":
            if opts.lean:
                check_lean(program, report.args, opts.lean)
                print(f"Lean proved it for the code and its contract. Saved {opts.lean}")
            print(
                f"OK · {program.name} meets the contract, which specifies exactly one result for each valid input."
            )
            return 0
        else:
            raise Inconclusive(f"unexpected status {report.status}")
        return 1
    except (Unsupported, SyntaxError, UnicodeError) as err:
        print(f"UNSUPPORTED · {err}", file=sys.stderr)
    except (
        Inconclusive,
        OSError,
        subprocess.TimeoutExpired,
        z.Z3Exception,
        RecursionError,
        ValueError,
    ) as err:
        print(f"INCONCLUSIVE · {err}", file=sys.stderr)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
