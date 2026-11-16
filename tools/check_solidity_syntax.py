"""Check that the contract part of KindHML input files is syntactically valid Solidity.

For each file, the text before the first property or invariant (found with the KindHML
parser) is given to `solc --stop-after parsing`, which runs only the parser of Solidity. The
type `real` and `pragma balance real;` pass this check: solc parses `real` as the name of a
user-defined type and accepts any pragma tokens; later phases of solc would reject them.

Usage: python tools/check_solidity_syntax.py [--solc PATH] [FILE ...]
       (default: every tracked .sol file of contracts/, tests/contracts/, experiments/)
Exit status 1 if some file is rejected.
"""

import argparse
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src"))

from kindhml.builder import _parser  # noqa: E402


def contract_part(text: str) -> str:
    """The text before the first property or invariant (comments before it included)."""
    _, parser = _parser(text)
    tree = parser.program()
    props = tree.property_()
    return text if not props else text[:props[0].start.start]


def default_files():
    out = subprocess.run(["git", "ls-files", "*.sol"], cwd=ROOT, check=True,
                         capture_output=True, text=True).stdout.split()
    return [os.path.join(ROOT, f) for f in out
            if f.startswith(("contracts/", "tests/contracts/", "experiments/"))]


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--solc", default="solc")
    ap.add_argument("files", nargs="*")
    args = ap.parse_args()
    files = args.files or default_files()
    version = subprocess.run([args.solc, "--version"], capture_output=True, text=True).stdout
    print(version.strip().splitlines()[-1])
    rejected = 0
    with tempfile.TemporaryDirectory() as tmp:
        for path in files:
            src = os.path.join(tmp, "input.sol")
            with open(path) as f, open(src, "w") as g:
                g.write(contract_part(f.read()))
            run = subprocess.run([args.solc, "--stop-after", "parsing", src],
                                 capture_output=True, text=True)
            errors = [ln for ln in run.stderr.splitlines() if "Error" in ln]
            if run.returncode != 0 or errors:
                rejected += 1
                print(f"REJECTED {os.path.relpath(path, ROOT)}")
                print("   " + run.stderr.strip().replace("\n", "\n   "))
    print(f"{len(files) - rejected}/{len(files)} files accepted by the Solidity parser")
    sys.exit(1 if rejected else 0)


if __name__ == "__main__":
    main()
