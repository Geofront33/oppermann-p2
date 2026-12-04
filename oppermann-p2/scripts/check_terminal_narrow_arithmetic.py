#!/usr/bin/env python3
"""Replay the kernel-checked arithmetic for the first narrow terminal row."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory

from check_first_terminal_even_stage import NAMESPACE, PAGE_COUNT, PROJECT, checked_module, replay_env


ARCHIVE = PROJECT / "terminal-narrow-lean-candidate.tar.gz"
MODULES = (
    "NarrowCache", "NarrowArithmetic", "NarrowLowScan", "NarrowMedium",
    *(f"HighGroup{i}" for i in range(8)), "NarrowHighJoined", "NarrowCandidate", "NarrowShortCandidate",
)
SECOND_PAGE_MODULES = ("VerifiedPrefix50", "PhysicalSecondPage16", "NarrowReuseSecond")
SPARSE_NAMESPACE = "TerminalNarrowSparseReplay"
SPARSE_MODULES = (
    "Stage1Data", "Stage1Page0", "Stage1Page1", "Stage1Page2", "Stage1Page3", "Stage1",
    "Stage2Data", "Stage2Page0", "Stage2Page1", "Stage2",
    "Stage3Data", "Stage3Page0", "Stage3",
    "Stage4Data", "Stage4Page0", "Stage4",
    "Readouts",
)
NEXT_NAMESPACE = "TerminalNarrowSparseNext"
NEXT_MODULES = (
    "Prefix",
    "Stage1Data", "Stage1Page0", "Stage1Page1", "Stage1",
    "Stage2Data", "Stage2Page0", "Stage2Page1", "Stage2Page2", "Stage2Page3", "Stage2Page4", "Stage2",
    "Stage3Data", "Stage3Page0", "Stage3Page1", "Stage3Page2", "Stage3",
    "Stage4Data", "Stage4Page0", "Stage4",
    "Stage5Data", "Stage5Page0", "Stage5",
    "Stage6Data", "Stage6Page0", "Stage6",
    "Readouts", "ShortTailReadouts", "RebatedReadouts",
)
THIRD_NAMESPACE = "TerminalNarrowSparseThird"
THIRD_MODULES = (
    "Stage1",
    *(module for i in range(2, 8) for module in (f"Stage{i}Data", f"Stage{i}")),
    "Readouts", "SharedReadout", "BatchReadout",
)


def check_project_module(name, env, memory):
    module = Path("OppermannP2") / name
    source = PROJECT / module.with_suffix(".lean")
    artifact = PROJECT / ".lake/build/lib/lean" / module.with_suffix(".olean")
    if not artifact.exists() or artifact.stat().st_mtime < source.stat().st_mtime:
        subprocess.run(["lean", "-j1", f"-M{memory}", "-o", str(artifact), str(source)],
                       cwd=PROJECT, env=env, check=True)


def replay(work, memory, second_checkpoint=None, sparse_prefix=False, next_prefix=False, third_prefix=False):
    (work / NAMESPACE).mkdir(parents=True, exist_ok=True)
    env = replay_env(work)
    extra = os.environ.get("LEAN_PATH")
    if extra:
        env["LEAN_PATH"] = os.pathsep.join((env["LEAN_PATH"], extra))
    modules = MODULES
    if second_checkpoint is not None:
        subprocess.run(
            [sys.executable, str(Path(__file__).with_name("check_first_terminal_even_stage.py")),
             str(second_checkpoint), str(work), "--stage", "2", "--stop", "0", "--memory", str(memory)],
            check=True,
        )
        modules += SECOND_PAGE_MODULES
    module_sets = [(NAMESPACE, modules)]
    if sparse_prefix or next_prefix:
        sparse_modules = SPARSE_MODULES
        if second_checkpoint is not None:
            sparse_modules += ("MixedReadouts",)
        module_sets.append((SPARSE_NAMESPACE, sparse_modules))
    if next_prefix:
        check_project_module("HalfTerminalQuadraticCenteredSharper", env, memory)
        module_sets.append((NEXT_NAMESPACE, NEXT_MODULES))
    if third_prefix:
        check_project_module("HalfTerminalQuadraticPackedReadout", env, memory)
        check_project_module("HalfTerminalQuadraticPackedBatch", env, memory)
        module_sets.append((THIRD_NAMESPACE, THIRD_MODULES))
    with tarfile.open(ARCHIVE) as witness:
        for namespace, names in module_sets:
            (work / namespace).mkdir(exist_ok=True)
            for module in names:
                with witness.extractfile(f"{namespace}/{module}.lean") as source:
                    checked_module(work, module, source.read().decode("utf-8"), env, memory, namespace=namespace)
    print("Lean checked the candidate's integer budget and its reduction to the remaining physical prices.")
    if second_checkpoint is not None:
        print("Lean checked the physical quotes through score 1611 by reusing the second checkpoint page.")
    if sparse_prefix:
        print("Lean checked the exact physical quotes through score 1609 without spending the integer budget difference.")
    if sparse_prefix and second_checkpoint is not None:
        print("Lean checked the combined reduction to the remaining scores in [1613, 26454).")
    if next_prefix:
        print("Lean checked the exact physical quotes through score 1613 and the reduction to [1614, 26280).")
    if third_prefix:
        print("Lean checked the exact physical quotes through score 1615 and the reduction to [1616, 26280).")
        print("Lean checked two physical quotes on adjacent score rows from one shared address and span.")
        print("Lean accepted seven distinct keys for eight requests across four checked checkpoints.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, help="directory for retaining the checked modules")
    parser.add_argument("--memory", type=int, default=8000)
    parser.add_argument("--second-checkpoint", type=Path, help="stage 2 words, with the first 50 stage 1 pages checked in --work")
    parser.add_argument("--sparse-prefix", action="store_true", help="check the exact sparse prefix of four marked stages")
    parser.add_argument("--next-prefix", action="store_true", help="extend the exact prefix through six marked stages, with 101 stage 1 pages")
    parser.add_argument("--third-prefix", action="store_true", help="extend the exact prefix through seven marked stages, with the verified stage 1 aggregate")
    args = parser.parse_args()
    if args.third_prefix:
        required_pages, option = PAGE_COUNT, "--third-prefix"
    elif args.next_prefix:
        required_pages, option = 101, "--next-prefix"
    elif args.second_checkpoint is not None:
        required_pages, option = 50, "--second-checkpoint"
    else:
        required_pages = 0
    if required_pages and (
        args.work is None or not all((args.work / NAMESPACE / f"Page{i}.olean").is_file() for i in range(required_pages))
    ):
        parser.error(f"{option} requires --work with the first {required_pages} stage 1 pages checked")
    if args.third_prefix and not (args.work / NAMESPACE / "Verified.olean").is_file():
        parser.error("--third-prefix requires the stage 1 aggregate Verified.olean in --work")
    if args.work:
        replay(args.work.resolve(), args.memory, args.second_checkpoint, args.sparse_prefix,
               args.next_prefix or args.third_prefix, args.third_prefix)
    else:
        with TemporaryDirectory(prefix="oppermann-terminal-narrow-") as work:
            replay(Path(work).resolve(), args.memory, sparse_prefix=args.sparse_prefix)


if __name__ == "__main__":
    main()
