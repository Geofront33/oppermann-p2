#!/usr/bin/env python3
"""Replay the no-finite-ψ A8 machine and its checked score-1440 mark word.

Run from the Oppermann Lake environment after building TailA8NoPsiReplay.
The working directory retains each independently checked block and its joins.
"""
import argparse
import os
import subprocess
import time
from pathlib import Path

from check_repriced_a8 import prepare


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("--memory", type=int, default=8192)
    parser.add_argument("--step", type=int, default=16)
    parser.add_argument("--until", type=int, default=1440)
    parser.add_argument("--snapshots-after", type=int,
                        help="Read proposed checkpoint words from C++ after this score")
    parser.add_argument("--group-size", type=int, default=2)
    args = parser.parse_args()
    if min(args.step, args.memory, args.group_size) <= 0:
        parser.error("Memory, step and group size must be positive")
    if not 1440 <= args.until <= 6369:
        parser.error("The endpoint must be between the mark checkpoint 1440 and the final slab 6369")

    project = Path(__file__).resolve().parent.parent
    work = args.work.resolve()
    files = work / "NoPsiA8Replay"
    files.mkdir(parents=True, exist_ok=True)
    additional = []
    if args.snapshots_after is not None and args.snapshots_after < args.until:
        additional.append(args.until)
        for lower in (88, *range(256, args.until, 256)):
            stop = min(256 * (lower // 256 + 1), args.until)
            additional.extend(v for v in range(lower+args.step, stop, args.step)
                              if args.snapshots_after < v)
    rows, maxima, snapshots = prepare(project, work, project.parent / "legendre-p2",
                                      finite_psi=False, additional_snapshots=additional)
    at_exit = {hi: (row, idx, lo, target) for row, (idx, lo, hi, target) in enumerate(rows)}
    row_block = {}
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(work), env.get("LEAN_PATH", "")])
    env["LEAN_NUM_THREADS"] = "1"
    namespace = "OppermannP2.TailA8Repriced.NoFinitePsi"
    settings = """set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
"""

    def compile_module(name, src):
        source = files / f"{name}.lean"
        out = files / f"{name}.olean"
        if out.exists() and source.exists() and source.read_text() == src:
            return False
        source.write_text(src)
        temporary = files / f"{name}.pending.olean"
        log = files / f"{name}.log"
        with log.open("w") as stream:
            result = subprocess.run(
                ["lean", "-j1", f"-M{args.memory}", f"--root={work}",
                 "-o", str(temporary), str(source)],
                cwd=project, env=env, stdout=stream, stderr=subprocess.STDOUT,
            )
        if result.returncode:
            raise SystemExit(f"Lean exited {result.returncode}. See {log}")
        temporary.replace(out)
        return True

    first = 88
    final = args.until
    last_modules = []
    old_final = "OppermannP2.Analytic.TailA8NoPsiReplay"
    old_lo = first
    old_join = None
    for lo, hi in zip([first, *range(256, final, 256)], [*range(256, final, 256), final]):
        here = namespace if lo == first else f"{namespace}.Block{lo}"
        if lo != first:
            name = f"Entry{lo}"
            compile_module(name, f'import OppermannP2.Analytic.TailA8NoPsiReplay\n\n'
                           f'namespace {here}\n{settings}'
                           f'a8NoPsiEntry {lo} from "{snapshots / f"{lo}.bin"}"\n'
                           f'end {here}\n')
            before = f"at{lo}" if old_lo == first else f"(Block{old_lo}.at{lo} joined{old_lo})"
            joined = f"Block{lo}.at{lo} {before}"
            imports = f"import {old_final}\nimport NoPsiA8Replay.{name}\n"
            if old_join:
                imports += f"import NoPsiA8Replay.{old_join}\n"
            old_join = f"Join{lo}"
            if compile_module(old_join, f"{imports}\nnamespace {namespace}\n{settings}"
                              f"theorem joined{lo} : type_of% ({joined}) := {joined}\n"
                              f"end {namespace}\n"):
                print(f"Joined exact checkpoint {lo}", flush=True)
            previous = f"NoPsiA8Replay.{name}"
        else:
            previous = old_final

        stops = {*range(lo + args.step, hi, args.step), hi}
        stops.update(score for score in at_exit if lo < score <= hi)
        if lo < 1440 <= hi:
            stops.add(1440)
        start = lo
        group = []
        for stop in sorted(stops):
            group.append(stop)
            if len(group) != args.group_size and stop not in (1440, hi) and stop not in at_exit:
                continue
            name = f"Batch{start}_{stop}"
            def command(a, b):
                if args.snapshots_after is not None and args.snapshots_after < b:
                    return f'replayA8NoPsiSnapshot {a} through {b} from "{snapshots / f"{b}.bin"}"\n'
                return f"replayA8NoPsi {a} through {b}\n"
            replay = "".join(command(a, b) for a, b in zip([start, *group], group))
            imports = f"import {previous}\n"
            if stop in at_exit:
                row, idx, left, target = at_exit[stop]
                imports += "import OppermannP2.Analytic.TailA10NoPsiCertificates\n"
                replay += f'verifyA10NoPsiSlab row{idx} {row},{left},{stop},{target} from "{maxima}"\n'
                row_block[idx] = lo
            started = time.monotonic()
            if compile_module(name, f"{imports}\nnamespace {here}\n{settings}"
                              f"{replay}end {here}\n"):
                print(f"Checked {start}–{stop} in {time.monotonic()-started:.2f}s", flush=True)
            previous = f"NoPsiA8Replay.{name}"
            start = stop
            group = []

            if stop == 1440:
                module = "Checkpoint1440"
                exact = f"Observed1440.at1440 (Block{lo}.at1440 joined{lo})"
                compile_module(module, f"import {previous}\nimport NoPsiA8Replay.{old_join}\n\n"
                               f"namespace {namespace}.Observed1440\n{settings}"
                               f'a8NoPsiEntry 1440 from "{snapshots / "1440.bin"}"\n'
                               f"end {namespace}.Observed1440\n\n"
                               f"namespace {namespace}\n{settings}"
                               f"theorem checkpoint1440 : type_of% ({exact}) := {exact}\n"
                               f"#print axioms checkpoint1440\nend {namespace}\n")
                print((files / f"{module}.log").read_text(), end="", flush=True)
        old_final, old_lo = previous, lo
        last_modules.append(previous)

    if final != 6369:
        return

    def row_claim(index):
        block = row_block[index]
        return f"Block{block}.row{index} joined{block}"

    module = "AllSlabs"
    compile_module(
        module,
        "".join(f"import {last}\n" for last in last_modules) +
        f"import NoPsiA8Replay.{old_join}\n"
        "import OppermannP2.Analytic.TailA10NoPsiFinite\n\n"
        f"namespace {namespace}\n{settings}"
        "theorem allSlabs : AllSlabs := by\n"
        f"  refine ⟨{row_claim(240)}, ?_⟩\n"
        "  have rows : ∀ i : Fin 240, Certified\n"
        "      (LegendreP2.ScoredSieve.Design.Slabs.lo i.val)\n"
        "      (LegendreP2.ScoredSieve.Design.Slabs.hi i.val) := by\n"
        "    intro i\n"
        "    fin_cases i\n" + "".join(f"    · exact {row_claim(i)}\n" for i in range(240)) +
        "  exact fun i hi => rows ⟨i,hi⟩\n"
        "theorem explicit_band_verified {n : ℕ}\n"
        "    (lo : 4952*10^537≤n) (hi : n<4*10^1932) : OppermannP2.HoldsAt n :=\n"
        "  explicit_band allSlabs lo hi\n"
        f"#print axioms allSlabs\n#print axioms explicit_band_verified\nend {namespace}\n",
    )
    print((files / f"{module}.log").read_text(), end="", flush=True)


if __name__ == "__main__":
    main()
