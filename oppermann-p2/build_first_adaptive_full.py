"""Generate optional Lean modules that check the full adaptive error word.

By default this only generates source files. With --build it asks Lake for one
target whose replay modules form a linear dependency chain. Both the order
data and each checkpoint are imported exactly once.
"""

import argparse
import os
import subprocess
from pathlib import Path


PROJECT = Path(__file__).resolve().parent
TRACE = Path("data/first-adaptive-dense.tsv")
DESTINATION = Path("OppermannP2/Analytic/AdaptiveFull")
MODULE = "OppermannP2.Analytic"
WIDTH = 829
END = 190
SCORES = [*range(8, END, 8), END]


def validate_checkpoints():
    lanes = {}
    for line in (PROJECT / TRACE).read_text(encoding="utf-8").splitlines():
        tag, *fields = line.split("\t")
        if tag == "dense" and tuple(map(int, fields)) != (END, WIDTH, 22, 16):
            raise ValueError("unexpected archived trace parameters")
        if tag == "checkpoint":
            v, sign, *words = map(int, fields)
            if sign not in (0, 1) or len(words) != WIDTH or (v, sign) in lanes:
                raise ValueError(f"bad checkpoint at {(v, sign)}")
            if any(word < 0 or word >= 2**64 for word in words):
                raise ValueError(f"bad directed word at {(v, sign)}")
            lanes[v, sign] = True
    if set(lanes) != {(v, sign) for v in SCORES for sign in (0, 1)}:
        raise ValueError("unexpected checkpoint scores")


def chunk_source(start, stop):
    previous = (f"{MODULE}.AdaptiveFullData" if start == 0
                else f"{MODULE}.AdaptiveFull.Score{start:03}")
    return f"""import {previous}

namespace OppermannP2.AdaptiveFull

open AdaptiveReplay

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def at{stop:03} : ErrorGrid := adaptiveCheckpoint% "{TRACE.as_posix()}" {stop}

/-- Check the directed integer replay against the next archived checkpoint. -/
theorem replay{stop:03} : advance orders width {start} {stop - start} at{start:03} = at{stop:03} := by
  decide +kernel

theorem agrees{stop:03} : Agrees {stop} at{stop:03} :=
  advance_checked (start := {start}) (steps := {stop - start}) (stop := {stop})
    (old := at{start:03}) (new := at{stop:03}) agrees{start:03} (by decide) replay{stop:03}

end OppermannP2.AdaptiveFull
"""


def generate():
    validate_checkpoints()
    directory = PROJECT / DESTINATION
    directory.mkdir(exist_ok=True)
    for start, stop in zip([0, *SCORES], SCORES):
        path = directory / f"Score{stop:03}.lean"
        source = chunk_source(start, stop)
        if not path.exists() or path.read_text(encoding="utf-8") != source:
            path.write_text(source, encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true", help="build after generating")
    parser.add_argument("--through", type=int, choices=SCORES,
                        help="build this checkpoint instead of the final theorem")
    args = parser.parse_args()
    if args.through is not None and not args.build:
        parser.error("--through requires --build")
    generate()
    if args.build:
        target = (f"{MODULE}.AdaptiveFullResult" if args.through is None
                  else f"{MODULE}.AdaptiveFull.Score{args.through:03}")
        subprocess.run(["lake", "--fail-fast", "build", target], cwd=PROJECT,
                       env={**os.environ, "LEAN_NUM_THREADS": "1"}, check=True)
