#!/usr/bin/env python3
"""Assemble retained five-column replay proofs and the final checks for row 38."""

import argparse
from dataclasses import dataclass
import os
from pathlib import Path
import re
import struct
import subprocess
from tempfile import TemporaryDirectory

from check_five_packed import PROJECT


REPLAY = re.compile(
    r"checkFive% replay \(runPacked(?:From ([\w.]+))? observe (\d+) (\d+) initial\) against ending"
)
HEADER = """
open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000
"""
ROW38_FIRST = 1664
ROW38_COUNT = 24528
ROW38_OFFSET = 920208
ROW38_WITNESSES = PROJECT / "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin"


@dataclass(frozen=True)
class Segment:
    source: Path
    start: int
    end: int
    origin: str | None

    @property
    def module(self):
        return self.source.stem

    @property
    def declaration(self):
        return f"FivePackedReplay.{self.module}"


@dataclass(frozen=True)
class Part:
    start: int
    end: int
    limits: str
    proof: str


def load_segments(directories, through, check_artifacts):
    by_start = {}
    for folder in directories:
        for path in sorted(folder.glob("Through*.lean")):
            if check_artifacts and not path.with_suffix(".olean").is_file():
                continue
            match = REPLAY.search(path.read_text())
            if match:
                origin, start, length = match.groups()
                start, length = int(start), int(length)
                part = Segment(path, start, start + length, origin)
                if part.end <= through:
                    by_start.setdefault(start, []).append(part)
    position = 0
    ordered = []
    while position < through:
        available = by_start.get(position, [])
        if not available:
            raise ValueError(f"No packed replay segment from {position} while assembling through {through}")
        part = max(available, key=lambda item: item.end)
        ordered.append(part)
        position = part.end
    if "checkFive% seed startPacked against initial" not in ordered[0].source.read_text():
        raise ValueError("The initial segment must contain the checked seed")
    return ordered


def join(parts):
    if len(parts) == 1:
        return parts[0]
    center = len(parts) // 2
    left, right = join(parts[:center]), join(parts[center:])
    return Part(left.start, right.end,
                f"(splitLimits {right.start} {left.limits} {right.limits})",
                f"(ObservedSegment.join {left.proof} {right.proof})")


def replay_part(part, initial, bank_pilot):
    ns = part.declaration
    label = part.module
    if bank_pilot and part.start == 1454 and part.end == 1456:
        limits = "LimitArchive.limits"
        agreement = "BankObserved1456.agreement"
        definitions = ""
    else:
        limits = label + "Caps"
        agreement = label + "Agreement"
        indices = list(range(part.start, part.end))
        arms = "\n".join(f"  | {i} => {ns}.caps{i}" for i in indices)
        options = " ∨ ".join(f"i = {i}" for i in indices)
        cases = " | ".join("rfl" for _ in indices)
        definitions = f"""
private noncomputable def {limits} : ℕ → Limits
{arms}
  | _ => ⟨0, 0⟩

private theorem {agreement} (i : ℕ) (lower : {part.start} ≤ i) (upper : i < {part.end}) :
    {ns}.observe i = ({limits} i).check := by
  have whereAt : {options} := by omega
  rcases whereAt with {cases} <;> rfl
"""
    if part.origin is None:
        origin = "rfl"
    else:
        origin = (
            f"(show {ns}.{part.origin} = initialHard from "
            f"startPacked_base {initial.declaration}.seed)"
        )
    proof = label + "Segment"
    return Part(part.start, part.end, limits, proof), definitions + f"""
private theorem {proof} : ObservedSegment {limits} {part.start} {part.end} {ns}.initial {ns}.ending :=
  ObservedSegment.of_replay {origin} {ns}.replay {agreement}
"""


def write_module(output, name, text, memory):
    source = output / (name + ".lean")
    artifact = source.with_suffix(".olean")
    unchanged = source.is_file() and source.read_text() == text
    if not unchanged:
        source.write_text(text)
    checked = unchanged and artifact.is_file() and artifact.stat().st_mtime_ns >= source.stat().st_mtime_ns
    if memory is not None and not checked:
        env = os.environ.copy()
        env["LEAN_NUM_THREADS"] = "1"
        paths = (str(output), env.get("LEAN_PATH", ""))
        env["LEAN_PATH"] = os.pathsep.join(filter(None, paths))
        with TemporaryDirectory(prefix=".assembly-", dir=output) as pending:
            target = Path(pending) / artifact.name
            subprocess.run(["lean", "-j1", f"-M{memory}", "--root", str(output),
                            "-o", str(target), str(source)], cwd=PROJECT, env=env, check=True)
            for checked_file in sorted(target.parent.glob(f"{artifact.name}.*")):
                checked_file.replace(output / checked_file.name)
            target.replace(artifact)


def build_segments(output, segments, shard_size, memory, bank_pilot, chunks_only, reuse_through=None):
    initial, last = segments[0], segments[-1]
    start_index = 0
    if reuse_through is not None:
        start_index = next((i for i, segment in enumerate(segments) if segment.start == reuse_through), -1)
        if start_index <= 0:
            raise ValueError(f"no positive replay boundary at {reuse_through} within this trace")
        if memory is not None and not (output / f"FiveObservedThrough{reuse_through}.olean").is_file():
            raise ValueError(f"missing checked prefix through {reuse_through} in {output}")
    chunks = []
    for first in range(start_index, len(segments), shard_size):
        subset = segments[first:first + shard_size]
        pieces, sources = zip(*(replay_part(part, initial, bank_pilot) for part in subset))
        balanced = join(pieces)
        name = f"FiveObservedChunk{balanced.end}"
        modules = sorted({initial.module, *(part.module for part in subset)})
        if bank_pilot and any(part.start == 1454 and part.end == 1456 for part in subset):
            modules.append("BankObserved1456")
        imports = "\n".join("import " + module for module in modules)
        body = "".join(sources)
        write_module(output, name, f"""
import OppermannP2.HalfTerminalFiveObservedAssembly
{imports}
{HEADER}
namespace {name}
{body}
noncomputable def limits : ℕ → Limits := {balanced.limits}

theorem segment : ObservedSegment limits {balanced.start} {balanced.end}
    {subset[0].declaration}.initial {subset[-1].declaration}.ending := {balanced.proof}

end {name}
""".lstrip(), memory)
        chunks.append(Part(balanced.start, balanced.end, name + ".limits", name + ".segment"))
    if chunks_only:
        return None
    tree = join(chunks)
    imports = "\n".join("import FiveObservedChunk" + str(chunk.end) for chunk in chunks)
    prefix_eq = ""
    if reuse_through is not None:
        prior = f"FiveObservedThrough{reuse_through}"
        imports = f"import {prior}\n" + imports
        tree = join([Part(0, reuse_through, f"{prior}.limits", f"{prior}.segment"), tree])
        prefix_eq = f"""
theorem prefix_limits_eq (i : ℕ) (early : i < {reuse_through}) : limits i = {prior}.limits i := by
  simp only [limits, splitLimits, ite_eq_left early]
"""
    name = f"FiveObservedThrough{last.end}"
    write_module(output, name, f"""
{imports}
{HEADER}
namespace {name}

noncomputable def limits : ℕ → Limits := {tree.limits}

theorem segment : ObservedSegment limits 0 {last.end} {initial.declaration}.initial {last.declaration}.ending :=
  {tree.proof}
{prefix_eq}

end {name}
""".lstrip(), memory)
    return name


def receipt_split(count):
    if count > 1024:
        return 1024 * (((count + 1023) // 1024) // 2)
    return 128 * ((count + 255) // 256)


def checks(start, count, reused=None):
    if reused is not None and (module := reused.get((start, count))):
        name = f"checked{start}"
        return name, f"""private theorem {name} : Receipt38.checkLimits limits {start} {count} = true :=
  Receipt38.checkLimits_congr_stage {module}.bounded limits_eq {module}.checked

"""
    group_has_precheck = reused and any(start <= first < start + count for first, _ in reused)
    if count <= 128 or (count <= 1024 and not group_has_precheck):
        name = f"checked{start}"
        return name, f"""private theorem {name} : Receipt38.checkLimits limits {start} {count} = true :=
  fiveReceiptTrue%

"""
    left = receipt_split(count)
    right = count - left
    early, early_src = checks(start, left, reused)
    late, late_src = checks(start + left, right, reused)
    name = f"checked{start}Through{start + count}"
    return name, early_src + late_src + f"""private theorem {name} :
    Receipt38.checkLimits limits {start} {count} = true :=
  Receipt38.checkLimits_append (by decide) {early} {late}

"""


def row38_stages():
    with ROW38_WITNESSES.open("rb") as tape:
        tape.seek(2 * ROW38_OFFSET)
        return struct.unpack(f"<{ROW38_COUNT}H", tape.read(2 * ROW38_COUNT))


def eligible_receipt_chunks(stages, past, offset=0, count=ROW38_COUNT):
    if count <= 1024 and max(stages[offset:offset + count]) < past:
        yield ROW38_FIRST + offset, count
    elif count > 128:
        left = receipt_split(count)
        yield from eligible_receipt_chunks(stages, past, offset, left)
        yield from eligible_receipt_chunks(stages, past, offset + left, count - left)


def receipt_module_name(past, start, count):
    return f"FiveReceiptThrough{past}At{start}Count{count}"


def build_precheck(output, past, start, count, memory):
    name = receipt_module_name(past, start, count)
    prior = f"FiveObservedThrough{past}"
    write_module(output, name, f"""import {prior}
{HEADER}
namespace {name}

theorem bounded : Receipt38.checkStageBefore {start} {count} {past} = true := fiveReceiptTrue%

theorem checked : Receipt38.checkLimits {prior}.limits {start} {count} = true := fiveReceiptTrue%

end {name}
""", memory)


def build_row38(output, joined, initial, memory, reuse_through=None):
    reused = {}
    if reuse_through is not None:
        for start, count in eligible_receipt_chunks(row38_stages(), reuse_through):
            module = receipt_module_name(reuse_through, start, count)
            if (output / (module + ".olean")).is_file():
                reused[start, count] = module
    prefix_eq = ""
    if reused:
        prefix_eq = f"""
private theorem limits_eq (i : ℕ) (early : i < {reuse_through}) :
    FiveObservedThrough{reuse_through}.limits i = limits i := by
  have live : i < 2246 := by omega
  rw [limits, splitLimits, ite_eq_left live, {joined}.prefix_limits_eq i early]
"""
    imports = "\n".join(f"import {module}" for module in reused.values())
    checked, receipts = checks(ROW38_FIRST, ROW38_COUNT, reused)
    name = "FiveObservedRow38"
    write_module(output, name, f"""
import {joined}
import ObservedAt2246
{imports}
{HEADER}
namespace {name}

noncomputable def limits : ℕ → Limits :=
  splitLimits 2246 {joined}.limits (fun _ => FivePackedReplay.ObservedAt2246.caps)
{prefix_eq}

{receipts}
theorem holdsAt {{n : ℕ}} (band : InFiniteScore 26592 26608 n) : HoldsAt n := by
  apply row38_of_observed band (Receipt38.checked_of_checkLimits {checked})
  intro A _
  exact ObservedSegment.through_last_with_caps {joined}.segment {initial.declaration}.seed
    (row38_large band) (by decide) band FivePackedReplay.ObservedAt2246.checked

#print axioms holdsAt

end {name}
""".lstrip(), memory)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--replay", type=Path, action="append", required=True,
                        help="directory of retained Through*.lean and .olean modules, repeat for each source")
    parser.add_argument("--bank-pilot", type=Path, help="directory containing the checked BankObserved1456 module")
    parser.add_argument("--through", type=int, default=2246)
    parser.add_argument("--row38", action="store_true",
                        help="also emit row 38, requiring ObservedAt2246 in a replay directory")
    parser.add_argument("--reuse-through", type=int, help="reuse the checked prefix ending at this stage")
    parser.add_argument("--precheck-row38", action="store_true",
                        help="check eligible row-38 receipt groups against the existing --through prefix")
    parser.add_argument("--chunks-only", action="store_true",
                        help="prepare replay shards without importing them all into a joined module")
    parser.add_argument("--shard-size", type=int, default=24)
    parser.add_argument("--compile", action="store_true", help="kernel-check the emitted assembly")
    parser.add_argument("--memory", type=int, default=11200, help="Lean memory in MiB per worker")
    args = parser.parse_args()
    if args.through <= 0 or args.shard_size <= 0:
        parser.error("positive end and shard size are required")
    if args.row38 and (args.through != 2246 or args.chunks_only):
        parser.error("row 38 requires the joined replay ending at 2246")
    if args.precheck_row38 and (args.row38 or args.chunks_only or args.reuse_through is not None):
        parser.error("prechecking uses the existing prefix specified by --through")
    dirs = [directory.resolve() for directory in args.replay]
    if args.bank_pilot is not None:
        dirs.append(args.bank_pilot.resolve())
    if args.compile and args.row38 and not any((folder / "ObservedAt2246.olean").is_file() for folder in dirs):
        parser.error("row 38 compilation requires the checked ObservedAt2246 module")
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    paths = [os.environ.get("LEAN_PATH", ""), *(str(path) for path in dirs)]
    os.environ["LEAN_PATH"] = os.pathsep.join(filter(None, paths))
    memory = args.memory if args.compile else None
    if args.precheck_row38:
        if args.compile and not (output / f"FiveObservedThrough{args.through}.olean").is_file():
            parser.error("prechecking requires the checked prefix in the output directory")
        chunks = list(eligible_receipt_chunks(row38_stages(), args.through))
        for start, count in chunks:
            build_precheck(output, args.through, start, count, memory)
        print(f"{'Checked' if args.compile else 'Emitted'} {len(chunks)} receipt groups covering "
              f"{sum(count for _, count in chunks)} scores in row 38.")
        return
    segments = load_segments(dirs, args.through, args.compile)
    joined = build_segments(output, segments, args.shard_size, memory, args.bank_pilot is not None,
                            args.chunks_only, args.reuse_through)
    if args.row38:
        build_row38(output, joined, segments[0], memory, args.reuse_through)
    artifact = "assembly shards" if args.chunks_only else "assembly"
    print(f"{'Checked' if args.compile else 'Emitted'} {artifact} of {len(segments)} replay segments through {args.through}.")


if __name__ == "__main__":
    main()
