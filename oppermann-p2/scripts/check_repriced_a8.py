#!/usr/bin/env python3
"""Replay the repriced A8 machine in a resumable, single-worker directory.

Run inside the oppermann-p2 Lake environment after building
TailA8RepricedPilot and TailA10RepricedCertificates. The caller supplies
the Legendre Lean and local build prefixes on LEAN_PATH.
"""
import argparse
import os
import re
import subprocess
import time
from pathlib import Path


def prepare(project, work, sibling, *, finite_psi=True, additional_snapshots=()):
    rows = []
    source = sibling / "lean" / "LegendreP2" / "ScoredModel"
    for path in source.glob("Slabs*.lean"):
        rows.extend(
            tuple(map(int, match))
            for match in re.findall(
                r"^verifyScoredSlab\s+(\d+),(\d+),(\d+),\d+,\d+",
                path.read_text(), re.MULTILINE,
            )
        )
    rows.sort()
    if [index for index, _, _ in rows] != list(range(240)):
        raise SystemExit("Expected the 240 published A10 rows")
    proposed = work / "slabs.rows"
    peaks = work / "peaks.rows"
    maxima = work / "maxima.bin"
    targets = work / "targets.rows"
    generator = work / "gen_repriced_a8"
    proposed.write_text(
        "240 1782 1787\n" + "".join(f"{i} {lo} {hi}\n" for i, lo, hi in rows)
    )
    subprocess.run(
        [os.environ.get("CXX", "c++"), "-std=c++20", "-O3", f"-I{sibling}",
         str(project / "scripts" / "gen_repriced_a8.cpp"), "-o", str(generator)],
        check=True,
    )
    snapshots = work / "starts"
    mode = [] if finite_psi else ["--no-finite-psi"]
    extra = []
    if additional_snapshots:
        scores = work / "snapshot-scores.txt"
        selected = set(additional_snapshots) | {hi for _, _, hi in rows} | {1787}
        scores.write_text("".join(f"{v}\n" for v in sorted(selected)))
        extra.append(scores)
    subprocess.run([generator, proposed, peaks, maxima, targets, snapshots, *extra, *mode], check=True)
    stored = "tail-a8-repriced-peaks.rows" if finite_psi else "tail-a8-no-psi-peaks.rows"
    if peaks.read_bytes() != (project / "data" / stored).read_bytes():
        raise SystemExit("Regenerated peaks differ from the stored Lean input")
    rows = [tuple(map(int, row.split())) for row in targets.read_text().splitlines()]
    below_old_target = [str(index) for index, _, _, target in rows
                        if 100000 * target <= 630 * (1 << 48)]
    print("Below the old .0063 threshold:", ",".join(below_old_target), flush=True)
    return rows, maxima, snapshots


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("--step", type=int, default=16)
    parser.add_argument("--memory", type=int, default=7168)
    parser.add_argument("--until", type=int, default=6369)
    parser.add_argument("--group-size", type=int, default=2)
    parser.add_argument("--group-from", type=int, default=512)
    args = parser.parse_args()
    if not (143 < args.until <= 6369 and args.step > 0 and args.memory > 0 and args.group_size > 0):
        parser.error("Expected positive step/memory and an endpoint between 144 and 6369")

    project = Path(__file__).resolve().parent.parent
    sibling = project.parent / "legendre-p2"
    work = args.work.resolve()
    files = work / "RepricedA8Replay"
    files.mkdir(parents=True, exist_ok=True)
    rows, maxima, snapshots = prepare(project, work, sibling)
    at_exit = {hi: (row, idx, lo, target) for row, (idx, lo, hi, target) in enumerate(rows)}
    environment = os.environ.copy()
    environment["LEAN_PATH"] = os.pathsep.join(
        [str(work), environment.get("LEAN_PATH", "")]
    )
    environment["LEAN_NUM_THREADS"] = "1"
    settings = """set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
"""
    def compile_module(label, source):
        lean = files / f"{label}.lean"
        output = files / f"{label}.olean"
        if output.exists() and lean.exists() and lean.read_text() == source:
            return False
        lean.write_text(source)
        temporary = files / f"{label}.pending.olean"
        log = files / f"{label}.log"
        with log.open("w") as stream:
            result = subprocess.run(
                ["lean", "-j1", f"-M{args.memory}", f"--root={work}",
                 "-o", str(temporary), str(lean)],
                cwd=project, env=environment, stdout=stream, stderr=subprocess.STDOUT,
            )
        if result.returncode:
            raise SystemExit(f"Lean exited {result.returncode}. See {log}")
        temporary.replace(output)
        return True

    finished = 143
    previous = "OppermannP2.Analytic.TailA8RepricedPilot"
    block_starts = [143, *range(256, 6369, 256)]
    block_ends = [*block_starts[1:], 6369]
    blocks = dict(zip(block_starts, block_ends))
    block = 143
    namespace = "OppermannP2.TailA8Repriced"
    last_module = {}
    row_block = {}
    previous_join = None
    requested = sorted({*range(143 + args.step, 6369, args.step), *at_exit, *block_ends, args.until})
    groups = []
    pending = []
    for stop in requested:
        if stop > args.until:
            break
        pending.append(stop)
        count = args.group_size if stop > args.group_from else 1
        if len(pending) == count or stop in at_exit or stop in block_ends or stop == args.until:
            groups.append(pending)
            pending = []

    for group in groups:
        stop = group[-1]
        if finished == blocks[block]:
            old_block = block
            old_final = previous
            block = finished
            namespace = f"OppermannP2.TailA8Repriced.Block{block}"
            label = f"Entry{block}"
            source = (
                "import OppermannP2.Analytic.TailA8RepricedReplay\n\n"
                f"namespace {namespace}\n{settings}"
                f'repricedEntry {block} from "{snapshots / f"{block}.bin"}"\n'
                f"end {namespace}\n"
            )
            compile_module(label, source)
            previous = f"RepricedA8Replay.{label}"
            join = f"Join{block}"
            joined_input = (f"at{block}" if old_block == 143
                            else f"(Block{old_block}.at{block} joined{old_block})")
            match = f"Block{block}.at{block} {joined_input}"
            imports = f"import {old_final}\nimport {previous}\n"
            if previous_join:
                imports += f"import {previous_join}\n"
            joined = (
                imports +
                "\nnamespace OppermannP2.TailA8Repriced\n" + settings +
                f"theorem joined{block} : type_of% ({match}) := {match}\n"
                "end OppermannP2.TailA8Repriced\n"
            )
            if compile_module(join, joined):
                print(f"Joined exact checkpoint {block}", flush=True)
            previous_join = f"RepricedA8Replay.{join}"
        label = f"Batch{finished}_{stop}"
        mark = ""
        if stop in at_exit:
            row, index, lo, target = at_exit[stop]
            mark = f'verifyRepricedSlab row{index} {row},{lo},{stop},{target} from "{maxima}"\n'
            row_block[index] = block
        stages = "".join(
            f"replayRepriced {a} through {b}\n"
            for a, b in zip([finished, *group], group)
        )
        source = (
            f"import {previous}\n"
            "import OppermannP2.Analytic.TailA10RepricedCertificates\n\n"
            f"namespace {namespace}\n{settings}\n{stages}{mark}"
            f"end {namespace}\n"
        )
        start = time.monotonic()
        if compile_module(label, source):
            print(f"Checked {finished}–{stop} in {time.monotonic()-start:.2f}s", flush=True)
        finished = stop
        previous = f"RepricedA8Replay.{label}"
        last_module[block] = previous
    if finished != 6369:
        return

    last_block = block_starts[-1]
    last_claim = f"Block{last_block}.at6369 joined{last_block}"

    def row_claim(index):
        block = row_block[index]
        return f"Block{block}.row{index} joined{block}"

    compile_module(
        "AllSlabs",
        "".join(f"import {last_module[block]}\n" for block in blocks) +
        f"import {previous_join}\n"
        "import OppermannP2.Analytic.TailA10RepricedFinite\n\n"
        "namespace OppermannP2.TailA8Repriced\n"
        f"{settings}\n"
        f"theorem checkpoint6369 : type_of% ({last_claim}) := {last_claim}\n\n"
        "theorem allSlabs : AllSlabs := by\n"
        f"  refine ⟨{row_claim(240)}, ?_⟩\n"
        "  have rows : ∀ i : Fin 240, Certified\n"
        "      (LegendreP2.ScoredSieve.Design.Slabs.lo i.val)\n"
        "      (LegendreP2.ScoredSieve.Design.Slabs.hi i.val) := by\n"
        "    intro i\n"
        "    fin_cases i\n" + "".join(f"    · exact {row_claim(i)}\n" for i in range(240)) +
        "  exact fun i hi => rows ⟨i,hi⟩\n"
        "theorem explicit_band_verified (rh : RiemannHypothesis)\n"
        "    (early : OppermannP2.ButheTransfer.PsiBand (5*10^10) 0.81)\n"
        "    (theta : LegendreP2.DyadicPrimeMass.Theta4) {n : ℕ}\n"
        "    (lo : 4952*10^537≤n) (hi : n<4*10^1932) : OppermannP2.HoldsAt n :=\n"
        "  explicit_band rh early theta allSlabs lo hi\n"
        "#print axioms allSlabs\n#print axioms explicit_band_verified\n"
        "end OppermannP2.TailA8Repriced\n",
    )
    print((files / "AllSlabs.log").read_text(), end="", flush=True)


if __name__ == "__main__":
    main()
