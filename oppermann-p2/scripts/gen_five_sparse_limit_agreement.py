#!/usr/bin/env python3
"""Connect the compact archive to the retained five-column observations."""

import argparse
from dataclasses import dataclass
from pathlib import Path
import re

from gen_five_observed_assembly import HEADER, write_module


CHILD = re.compile(r"^import (FiveObserved(?:Chunk|Through)\d+)\s*$", re.M)
SEGMENT = re.compile(r"^theorem segment : ObservedSegment limits (\d+) (\d+)\s+([\w.]+) ([\w.]+)", re.M)


@dataclass(frozen=True)
class Chunk:
    module: str
    first: int
    past: int
    start: str
    finish: str

    @property
    def archive(self):
        return f"FiveArchiveChunk{self.past}"


def read_chunks(assembly, through):
    chunks = []
    visited = set()

    def visit(module):
        if module in visited:
            return
        visited.add(module)
        source = assembly / f"{module}.lean"
        if not source.with_suffix(".olean").is_file():
            raise ValueError(f"Missing checked observation module {source.with_suffix('.olean')}")
        text = source.read_text()
        if module.startswith("FiveObservedChunk"):
            match = SEGMENT.search(text)
            if match is None:
                raise ValueError(f"No observation segment in {source}")
            first, past, start, finish = match.groups()
            chunks.append(Chunk(module, int(first), int(past), start, finish))
            return
        for child in CHILD.findall(text):
            visit(child)

    visit(f"FiveObservedThrough{through}")
    chunks.sort(key=lambda chunk: chunk.first)
    next_stage = 0
    for chunk in chunks:
        if chunk.first != next_stage or chunk.past <= chunk.first:
            raise ValueError(f"The observed chunks stop being contiguous at stage {next_stage}")
        next_stage = chunk.past
    if next_stage != through:
        raise ValueError(f"Expected the observations through {through}, found {next_stage}")
    return chunks


def combine(items, theorem):
    if len(items) == 1:
        return items[0]
    middle = len(items) // 2
    left = combine(items[:middle], theorem)
    right = combine(items[middle:], theorem)
    return f"({theorem} {left} {right})"


def chunk_source(chunk, block_size):
    proofs = []
    parts = []
    for first in range(chunk.first, chunk.past, block_size):
        width = min(block_size, chunk.past - first)
        name = f"accepted{first}"
        parts.append((first, width, name))
        proofs.append(f"""private theorem {name} :
    LimitArchive.bank.checkDenseRange {chunk.module}.limits {first} {width} = true :=
  fiveReceiptTrue%
""")
    def join_checks(parts):
        if len(parts) == 1:
            return parts[0]
        middle = len(parts) // 2
        first, left, early = join_checks(parts[:middle])
        mid, right, late = join_checks(parts[middle:])
        joined = (f"(CeilingBank.checkDenseRange_append (first := {first}) (mid := {mid}) "
                  f"(left := {left}) (right := {right}) (length := {left+right}) rfl rfl {early} {late})")
        return first, left + right, joined

    _, _, checked = join_checks(parts)
    proof_lines = "\n".join(proofs)
    return f"""import {chunk.module}
import OppermannP2.HalfTerminalFiveLimitArchive
import OppermannP2.HalfTerminalFiveSparseLimitAgreement

{HEADER}
namespace {chunk.archive}

{proof_lines}
attribute [local irreducible] CeilingBank.checkDenseRange

theorem checked :
    LimitArchive.bank.checkDenseRange {chunk.module}.limits {chunk.first} {chunk.past - chunk.first} = true :=
  {checked}

theorem segment : ObservedSegment LimitArchive.limits {chunk.first} {chunk.past} {chunk.start} {chunk.finish} :=
  {chunk.module}.segment.useCeilingBank (length := {chunk.past - chunk.first}) rfl checked

end {chunk.archive}
"""


def chunk_source_from_stage_equalities(chunk):
    equalities = []
    parts = []
    for stage in range(chunk.first, chunk.past):
        name = f"accepted{stage}"
        equalities.append(f"""private theorem {name} :
    LimitArchive.limits {stage} = {chunk.module}.limits {stage} :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get {stage}) (actual := {chunk.module}.limits {stage}) fiveReceiptTrue%
""")
        parts.append((stage, stage + 1, f"(agreementAt {stage} {stage + 1} rfl {name})"))

    def join_agreements(parts):
        if len(parts) == 1:
            return parts[0]
        middle = len(parts) // 2
        first, mid, earlier = join_agreements(parts[:middle])
        _, past, later = join_agreements(parts[middle:])
        return first, past, f"(agreementAppend {first} {mid} {past} {earlier} {later})"

    _, _, agreement = join_agreements(parts)
    proof_lines = "\n".join(equalities)
    return f"""import {chunk.module}
import OppermannP2.HalfTerminalFiveLimitArchive
import OppermannP2.HalfTerminalFiveSparseLimitAgreement

{HEADER}
namespace {chunk.archive}

{proof_lines}
attribute [local irreducible] LimitArchive.limits {chunk.module}.limits

private def Agrees (first past : ℕ) : Prop :=
  ∀ i, first ≤ i → i < past → LimitArchive.limits i = {chunk.module}.limits i

private theorem agreementAt (first past : ℕ) (next : first+1=past)
    (equal : LimitArchive.limits first = {chunk.module}.limits first) : Agrees first past := by
  intro i early late
  have same : i=first := by omega
  subst i
  exact equal

private theorem agreementAppend (first mid past : ℕ)
    (early : Agrees first mid) (late : Agrees mid past) : Agrees first past := by
  intro i left right
  by_cases before : i < mid
  · exact early i left before
  · exact late i (Nat.le_of_not_gt before) right

theorem agreement : Agrees {chunk.first} {chunk.past} :=
  {agreement}

theorem segment : ObservedSegment LimitArchive.limits {chunk.first} {chunk.past} {chunk.start} {chunk.finish} :=
  {chunk.module}.segment.change_limits fun i early late => (agreement i early late).symm

end {chunk.archive}
"""


def main_source(chunks, through):
    module = f"FiveArchiveThrough{through}"
    imports = "\n".join(f"import {chunk.archive}" for chunk in chunks)
    proof = combine([f"{chunk.archive}.segment" for chunk in chunks], "ObservedSegment.append")
    start, finish = chunks[0].start, chunks[-1].finish
    observation = f"FivePackedReplay.ObservedAt{through}"
    return f"""{imports}
import ObservedAt{through}

{HEADER}
namespace {module}

theorem segment : ObservedSegment LimitArchive.limits 0 {through} {start} {finish} :=
  {proof}

theorem last : LimitArchive.limits {through} = {observation}.caps :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get {through}) (actual := {observation}.caps) fiveReceiptTrue%

theorem observed {{n A lo hi : ℕ}} (large : 2^60≤n) (fit : lo≤33536) (band : InFiniteScore lo hi n) :
    ObservedBlock n A lo LimitArchive.limits 0 {through+1} :=
  segment.through_last FivePackedReplay.Through8.seed large fit band
    (Eq.mpr (congrArg (fun caps => caps.check {finish} = true) last) {observation}.checked)

#print axioms observed

end {module}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--assembly", type=Path, required=True)
    parser.add_argument("--through", type=int, default=2428)
    parser.add_argument("--block-size", type=int, default=8,
                        help="number of stages in each kernel reduction")
    parser.add_argument("--newest-first", action="store_true", help="check the latest observation chunks first")
    parser.add_argument("--stage-equalities", action="store_true",
                        help="check each stage separately before joining exact equalities")
    parser.add_argument("--reuse-checked", action="store_true",
                        help="reuse already checked chunk modules in this output directory")
    parser.add_argument("--lean-memory", type=int, help="check generated modules with Lean's -M cap")
    args = parser.parse_args()
    if args.block_size <= 0:
        parser.error("--block-size must be positive")
    chunks = read_chunks(args.assembly, args.through)
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    for chunk in reversed(chunks) if args.newest_first else chunks:
        print(f"{chunk.archive} [{chunk.first}, {chunk.past})", flush=True)
        source = output / f"{chunk.archive}.lean"
        artifact = source.with_suffix(".olean")
        if (args.reuse_checked and source.is_file() and artifact.is_file() and
                artifact.stat().st_mtime_ns >= source.stat().st_mtime_ns):
            continue
        if args.stage_equalities:
            text = chunk_source_from_stage_equalities(chunk)
        else:
            text = chunk_source(chunk, args.block_size)
        write_module(output, chunk.archive, text, args.lean_memory)
    module = f"FiveArchiveThrough{args.through}"
    print(f"{module} [0, {args.through + 1})", flush=True)
    write_module(output, module, main_source(chunks, args.through), args.lean_memory)


if __name__ == "__main__":
    main()
