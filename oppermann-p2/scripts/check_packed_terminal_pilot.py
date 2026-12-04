#!/usr/bin/env python3
"""Kernel-check a packed terminal transition and its consecutive pilot quote."""

import argparse
import hashlib
import os
from pathlib import Path
import tarfile
from tempfile import TemporaryDirectory
from time import monotonic

from check_first_terminal_even_stage import PROJECT, checked_module, replay_env
from check_terminal_narrow_arithmetic import check_project_module


NAMESPACE = "TerminalPackedPilot"
ARCHIVE = PROJECT / "terminal-packed-pilot.tar.gz"
PACKED_MODULES = (
    "Geometry", "Hard", "Rounding", "Offer", "Program", "Readout", "Batch", "Stage",
    "StageProgram", "Run", "Observation",
)


def replay(work: Path, memory: int, full_third: bool, even_work: Path | None,
           cached_second: bool = False, suffix_second: bool = False):
    folder = work / NAMESPACE
    folder.mkdir(parents=True, exist_ok=True)
    env = replay_env(work)
    if extra := os.environ.get("LEAN_PATH"):
        env["LEAN_PATH"] = os.pathsep.join((env["LEAN_PATH"], extra))
    if even_work:
        env["LEAN_PATH"] = os.pathsep.join((env["LEAN_PATH"], str(even_work)))
    for module in PACKED_MODULES:
        check_project_module("HalfTerminalQuadraticPacked" + module, env, memory)
    check_project_module("HalfTerminalQuadraticEvenPilot", env, memory)
    if cached_second or suffix_second or (even_work and full_third):
        check_project_module("HalfTerminalQuadraticPackedCache", env, memory)
    if suffix_second:
        for module in ("Prune", "Suffix", "SuffixStep", "Window"):
            check_project_module("HalfTerminalQuadraticPacked" + module, env, memory)
        if even_work or full_third:
            for module in ("SuffixHard", "SuffixLocal", "SuffixWords", "SuffixSound", "SuffixPhysical"):
                check_project_module("HalfTerminalQuadraticPacked" + module, env, memory)
        if full_third:
            for module in ("Chain", "SuffixChain"):
                check_project_module("HalfTerminalQuadraticPacked" + module, env, memory)
            for module in ("NarrowBank", "GapSchedule", "PackedSuffixCaps"):
                check_project_module("HalfTerminalQuadratic" + module, env, memory)
        if even_work:
            for module in ("GapSharedStages", "OfferMonotone", "GapHead", "GapHeadWindow"):
                check_project_module("HalfTerminalQuadratic" + module, env, memory)
    if even_work and full_third:
        check_project_module("HalfTerminalQuadraticPackedChain", env, memory)

    with tarfile.open(ARCHIVE) as witness:
        data = witness.extractfile(f"{NAMESPACE}/input.bin").read()
        if len(data) != 13 * 17024 * 20:
            raise ValueError("incorrect pilot checkpoint size")
        fixture = folder / "input.bin"
        fixture.write_bytes(data)
        env["OPPERMANN_PACKED_PILOT_INPUT"] = str(fixture)
        digest = hashlib.sha256(data).hexdigest()
        modules = ("Base", "Second")
        if cached_second:
            modules += ("CachedSecond",)
        if (not cached_second and not suffix_second) or full_third:
            modules += ("Third",)
        if full_third:
            modules += ("ThirdFullData", "ThirdFull")
        for module in modules:
            source = witness.extractfile(f"{NAMESPACE}/{module}.lean").read().decode("utf-8")
            output = folder / (module + ".olean")
            previous = output.stat().st_mtime_ns if output.exists() else None
            started = monotonic()
            # Retained modules must be rechecked when the checkpoint changes.
            checked_module(work, module, f"/- Input SHA-256 {digest}. -/\n{source}",
                           env, memory, namespace=NAMESPACE)
            if cached_second and module in ("Second", "CachedSecond"):
                if output.stat().st_mtime_ns == previous:
                    print(f"{module} reused its checked artifact.", flush=True)
                else:
                    print(f"{module} checked in {monotonic() - started:.2f} seconds.", flush=True)
        if suffix_second:
            source_digest = hashlib.sha256()
            for module in ("Cache", "Prune", "Suffix", "SuffixStep", "Window"):
                source_digest.update((PROJECT / f"OppermannP2/HalfTerminalQuadraticPacked{module}.lean").read_bytes())
            seed = f"/- Input SHA-256 {digest}. Checker SHA-256 {source_digest.hexdigest()}. -/\n"
            for module, fixture_kind in (("SuffixSecond", "suffix"), ("PrunedSecond", "suffix_pruned"),
                                         ("WindowSecond", "window")):
                path = PROJECT / f"scripts/terminal_packed_{fixture_kind}_pilot.lean"
                source = path.read_text(encoding="utf-8")
                started = monotonic()
                checked_module(work, module, seed + source, env, memory, namespace=NAMESPACE)
                print(f"{module} elapsed time: {monotonic() - started:.2f} seconds.", flush=True)
            if full_third:
                source = (PROJECT / "scripts/terminal_packed_suffix_third_pilot.lean").read_text(encoding="utf-8")
                checked_module(work, "PrunedThird", seed + source, env, memory, namespace=NAMESPACE)
                suffix_inputs = PROJECT / "data/handoff-2026-12-03/quadratic"
                env["OPPERMANN_QUADRATIC_SUFFIX_WITNESS"] = str(suffix_inputs)
                dataset = hashlib.sha256()
                for stage in (3, 4, 5):
                    dataset.update((suffix_inputs / f"packed-suffix-{stage}.bin").read_bytes())
                source = (PROJECT / "scripts/terminal_packed_suffix_stages_pilot.lean").read_text(encoding="utf-8")
                stamp = f"/- Suffix snapshots SHA-256 {dataset.hexdigest()}. -/\n"
                checked_module(work, "FrozenSuffixStages", seed + stamp + source, env, memory, namespace=NAMESPACE)
        if even_work:
            even_namespace = even_work / "TerminalEvenReplay"
            checkpoint = hashlib.sha256((even_namespace / "Cache.olean").read_bytes()).hexdigest()
            modules = ("SeedPage", "SeedAll", "Physical")
            if full_third:
                modules += ("PhysicalThird", "Chain")
            for module in modules:
                source = witness.extractfile(f"{NAMESPACE}/{module}.lean").read().decode("utf-8")
                seed = f"/- Packed input {digest}. Verified-even input {checkpoint}. -/\n"
                checked_module(work, module, seed + source, env, memory, namespace=NAMESPACE)
            if suffix_second:
                source = (PROJECT / "scripts/terminal_packed_suffix_physical_pilot.lean").read_text(encoding="utf-8")
                checked_module(work, "SuffixPhysical", seed + source, env, memory, namespace=NAMESPACE)
                sample = PROJECT / "data/handoff-2026-12-03/quadratic/common-head-1604.bin"
                sample_hash = hashlib.sha256(sample.read_bytes()).hexdigest()
                source = (PROJECT / "scripts/terminal_packed_head_column_pilot.lean").read_text(encoding="utf-8")
                checked_module(work, "HeadColumn", seed + f"/- Head sample SHA-256 {sample_hash}. -/\n" + source,
                               env, memory, namespace=NAMESPACE)
                if full_third:
                    source = (PROJECT / "scripts/terminal_packed_suffix_chain_physical_pilot.lean").read_text(
                        encoding="utf-8")
                    checked_module(work, "SuffixPhysicalChain", seed + source, env, memory, namespace=NAMESPACE)
                    source = (PROJECT / "scripts/terminal_packed_suffix_native_physical_pilot.lean").read_text(
                        encoding="utf-8")
                    checked_module(work, "NativeSuffixPhysical", seed + stamp + source, env, memory, namespace=NAMESPACE)

    if cached_second:
        print("Lean checked one span across 17,024 lanes and proved equality of the original and cached stage 1604 outputs.")
    if suffix_second:
        print("Lean checked 10,389 retained lanes at stage 1604 and proved equality with the original output suffix.")
        print("The same retained words passed the replay with empty branches removed.")
        print("Lean also checked two three-lane quote windows at the actual stage 1604.")
        if full_third:
            print("Lean linked the independently checked pruned transitions from 1602 to 1606.")
    if not cached_second and not suffix_second:
        print("Lean checked one span across 17,024 lanes, a full transition, and the next stage's pilot quote.")
    if full_third:
        print("Lean also checked the complete second transition from that saved checkpoint.")
    if even_work:
        print("Lean connected the packed input and verified transitions to actual lattice-state bounds.")
        if suffix_second:
            print("Lean connected the retained suffix at stage 1604 directly to the physical checkpoint at 1602.")
            print("One checked stage-1604 window verified 327 row quotes.")
        if full_third:
            print("Lean linked both independently checked transitions by one physical soundness induction.")
            if suffix_second:
                print("The two pruned transitions also have a direct physical soundness proof.")
                print("Lean checked the native checkpoint bounds and continued the physical replay through score 1610.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, help="directory for retaining the checked modules and logs")
    parser.add_argument("--memory", type=int, default=11700, help="Lean memory limit in MiB")
    parser.add_argument("--full-third", action="store_true", help="also check every output word at stage 1606")
    parser.add_argument("--cached-second", action="store_true", help="compare the two checkers at stage 1604")
    parser.add_argument("--suffix-second", action="store_true", help="verify only the retained suffix at stage 1604")
    parser.add_argument("--even-work", type=Path, help="first even checkpoint replay directory with Verified.olean")
    args = parser.parse_args()
    even_work = args.even_work.resolve() if args.even_work else None
    if even_work and not (even_work / "TerminalEvenReplay/Verified.olean").is_file():
        parser.error("--even-work requires the verified first even checkpoint")
    if args.work:
        replay(args.work.resolve(), args.memory, args.full_third, even_work, args.cached_second, args.suffix_second)
    else:
        with TemporaryDirectory(prefix="oppermann-packed-pilot-") as work:
            replay(Path(work), args.memory, args.full_third, even_work, args.cached_second, args.suffix_second)


if __name__ == "__main__":
    main()
