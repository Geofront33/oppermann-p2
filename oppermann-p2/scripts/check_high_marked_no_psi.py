#!/usr/bin/env python3
"""Read and certify the selected harmonic cells of the A8 score-1440 word."""
import argparse
import os
import struct
import subprocess
from pathlib import Path


def ceil(numerator, denominator):
    return (numerator + denominator - 1) // denominator


def mark_charge(state, i, level):
    unit = 1 << 43
    first = 16 * i
    span = 16
    cut = 4 * 7062
    log_floor = 69 * first // 1600
    mass = (ceil(unit * span, first) - unit * span**2 // (2 * first**2)
            + ceil(unit * span**3, 3 * first**3) + ceil(650 * unit, log_floor**5))
    weighted = min(ceil(ceil(unit * (cut - first), cut) * mass, unit),
                   mass - unit * span // cut)
    error = ceil(state[28252 + level], 32)
    return ceil(weighted * (unit + error), unit)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("--memory", type=int, default=12288)
    args = parser.parse_args()
    if args.memory <= 0:
        parser.error("Memory must be positive")
    work = args.work.resolve()
    directory = work / "NoPsiA8Replay"
    project = Path(__file__).resolve().parent.parent
    if not (directory / "Checkpoint1440.olean").exists():
        raise SystemExit("The exact score-1440 checkpoint must be built first")
    state = struct.unpack("<56504Q", (work / "starts/1440.bin").read_bytes())
    levels = struct.unpack("<1386H", (project / "data/high-3555.levels").read_bytes())
    charges = [mark_charge(state, i, level) for i, level in enumerate(levels, 359)]

    source = [
        """import NoPsiA8Replay.Checkpoint1440
import OppermannP2.Analytic.HighMarkedHarmonicNoPsiReadout
import LegendreP2.ProofNumeral

namespace OppermannP2.HighMarkedHarmonicNoPsi

open Finset LegendreP2
open Rosser.Groups.VectorWords (Words)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
set_option Elab.async false

open Lean Elab Term in
elab "provedA8Snapshot%" : term => do
  let declaration ← getConstInfo ``TailA8Repriced.NoFinitePsi.checkpoint1440
  let some (_, _, rhs) := declaration.type.eq?
    | throwError "expected a proof of the score-1440 checkpoint equality"
  return rhs.appArg!

def snapshot : Words := provedA8Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 1440 = some snapshot :=
  TailA8Repriced.NoFinitePsi.checkpoint1440

open Lean Elab Term in
elab "provedA8Upper%" : term => do
  let declaration ← getConstInfo ``snapshot
  let some lane := LegendreP2.ProofNumeral.read? declaration.value!.getAppArgs[1]!
    | throwError "expected the literal upper checkpoint lane"
  return mkRawNatLit lane

private def flatUpper : ℕ := provedA8Upper%

private theorem upper_eq : snapshot.side true = flatUpper := rfl
"""
    ]
    count = 0
    total = 0
    for start in range(0, len(charges), 32):
        chunk = charges[start:start + 32]
        size = len(chunk)
        cost = sum(chunk)
        source.append(f"""private theorem row{start} :
    checkedRowSum flatUpper {359+start} {size} = {cost} := by decide +kernel
""")
        new_count = count + size
        new_total = total + cost
        if start:
            source.append(f"""private theorem prefix{new_count} :
    checkedRowSum flatUpper 359 {new_count} = {new_total} :=
  checkedRowSum_append_eq snapshot upper_eq 359 {count} {size} {total} {cost} {new_total}
    prefix{count} row{start} (by decide)
""")
        else:
            source.append(f"private theorem prefix{new_count} : "
                          f"checkedRowSum flatUpper 359 {new_count} = {new_total} := row0\n")
        count, total = new_count, new_total

    source.append(f"""theorem exact_total :
    (∑ i ∈ Ico 359 1745, mainWord snapshot i) = {total} :=
  (checkedRowSum_eq snapshot upper_eq 359 1386).symm.trans prefix1386

#print axioms snapshot_checked
#print axioms exact_total

end OppermannP2.HighMarkedHarmonicNoPsi
""")
    lean_path = directory / "HighMarked1440.lean"
    lean_path.write_text("\n".join(source))
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(work), env.get("LEAN_PATH", "")])
    env["LEAN_NUM_THREADS"] = "1"
    pending = directory / "HighMarked1440.pending.olean"
    log = directory / "HighMarked1440.log"
    with log.open("w") as stream:
        subprocess.run(
            ["lean", "-j1", f"-M{args.memory}", f"--root={work}",
             "-o", str(pending), str(lean_path)],
            cwd=project, env=env, stdout=stream, stderr=subprocess.STDOUT, check=True,
        )
    pending.replace(directory / "HighMarked1440.olean")
    print(log.read_text(), end="")


if __name__ == "__main__":
    main()
