import os
import sys

# Formulas and Lustre terms are traversed recursively, a few Python frames per level. With three
# contracts, the conjunction of the Houdini candidates had 320 levels (lending-amm, 2026-11-28),
# beyond the default limit of 1000 frames: every check raised RecursionError. The forked workers
# inherit the limit.
sys.setrecursionlimit(max(sys.getrecursionlimit(), 10000))


def fix_hash_seed():
    """Runs this program again with PYTHONHASHSEED=0, unless it is already set so: the order of
    the sets of strings, and of what is built from them, is then the same in every run. A
    safeguard: with the seeds 1 and 2, the Lustre programs of all 370 properties, the
    candidate invariants and the traces of the fuzzer were the same (2026-10-29)."""
    if os.environ.get("PYTHONHASHSEED") != "0":
        os.environ["PYTHONHASHSEED"] = "0"
        os.execv(sys.executable, sys.orig_argv)
