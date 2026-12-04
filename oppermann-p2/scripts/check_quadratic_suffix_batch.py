#!/usr/bin/env python3
"""Kernel-check each packed suffix transition from its supplied predecessor."""

import argparse
import hashlib
import os
from pathlib import Path
from struct import iter_unpack
from time import monotonic

from check_first_terminal_even_stage import PROJECT, checked_module, replay_env


NAMESPACE = "QuadraticSuffixReplay"
LANES = 10_389
STAGE_SIZE = 10 * LANES * 8


def read_group(witness, stage, score):
    group_path = witness / f"packed-suffix-{stage}.group"
    group_lines = group_path.read_text(encoding="ascii").splitlines()
    label, size = map(int, group_lines[0].split())
    words = [tuple(map(int, line.split())) for line in group_lines[1:]]
    if label != score or len(words) != min(size, 34047 // score) + 1:
        raise ValueError(f"invalid group header for stage {stage}")
    low, high = (", ".join(str(word[column]) for word in words) for column in (0, 1))
    return f"freezeGroup {score} {size} #[{low}] #[{high}]"


def state_source(stage, witness, score):
    state_path = witness / f"packed-suffix-{stage}.bin"
    raw = state_path.read_bytes()
    if len(raw) != STAGE_SIZE:
        raise ValueError(f"invalid packed state size for stage {stage}")
    group = read_group(witness, stage, score)
    digest = hashlib.sha256(raw).hexdigest()
    return f"""/- State SHA-256 {digest}. -/
import TerminalPackedPilot.FrozenSuffixStages

namespace {NAMESPACE}
open OppermannP2.HalfTerminalQuadratic OppermannPackedStagePilot

def data{stage} : PackedStage := gapSuffixSample% {stage}
def group{stage} : LegendreP2.FiniteSieve.Group := {group}

end {NAMESPACE}
"""


def step_source(stage, previous, revision):
    before = "gapSample5" if stage == 6 else f"data{stage-1}"
    predecessor = "" if stage == 6 else f"import {NAMESPACE}.Data{stage-1}\n"
    return f"""/- Checker SHA-256 {revision}. -/
import {NAMESPACE}.Data{stage}
{predecessor}
namespace {NAMESPACE}
open OppermannP2.HalfTerminalQuadratic OppermannPackedStagePilot
open LegendreP2.FiniteSieve.SimdWords (mix)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

theorem group{stage}_checked : checkGroup terminalHigh (GapSchedule.group {stage-1}) group{stage}=true := by
  decide +kernel

theorem step{stage}_checked :
    PackedStage.stepSuffixPruned 6635 10388 (mix 10389 coordinate 0) (suffixPair 6635 base)
      {before} group{stage} false {previous} {previous-944}=some data{stage} := by
  rfl

#print axioms group{stage}_checked
#print axioms step{stage}_checked

end {NAMESPACE}
"""


def batch_source(first, last, previous):
    stages = range(first, last+1)
    imports = "\n".join(f"import {NAMESPACE}.Step{stage}" for stage in stages)
    groups = "\n".join(f"  | {stage-1} => group{stage}" for stage in stages)
    states = "\n".join(f"  | {stage} => data{stage}" for stage in stages)
    before = "gapSample5" if first == 6 else f"data{first-1}"
    comparisons = "\n".join(f"  · exact group{stage}_checked" for stage in stages)
    edges = ", ".join(f"step{stage}_checked" for stage in stages)
    return f"""{imports}
import OppermannP2.HalfTerminalQuadraticGapPhysicalBatch

namespace {NAMESPACE}.Batch{first}To{last}
open OppermannP2 OppermannP2.HalfTerminalQuadratic OppermannPackedStagePilot
open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.SimdWords (mix)
open LegendreP2.Joint.Packed (view)

set_option Elab.async false
set_option maxRecDepth 100000

def groups : ℕ → LegendreP2.FiniteSieve.Group
{groups}
  | _ => group{last}

def snapshots : ℕ → PackedStage
{states}
  | _ => {before}

def initial : PackedChain.Cursor := ⟨{before},{previous},{previous-944},false⟩

theorem groups_checked (j : ℕ) (first : {first-1} ≤ j) (last : j < {last}) :
    checkGroup terminalHigh (GapSchedule.group j) (groups j)=true := by
  interval_cases j
{comparisons}

theorem steps_checked :
    PackedChain.Suffix.Checked 6635 10388 (mix 10389 coordinate 0) (suffixPair 6635 base)
      initial (GapSchedule.frozenEntriesFrom groups snapshots {first-1} {last-first+1}) :=
  ⟨{edges},trivial⟩

theorem physical_endpoint {{n A lower : ℕ}} {{hard : Table}}
    (coordinates : ∀ i ≤ 10388, view (mix 10389 coordinate 0) i=i)
    (baseRead : Simd.Agrees Simd.words 10388 (evenColumns (tableSuffix 13270 hard)) (suffixPair 6635 base))
    (baseBound : ∀ {{d s}}, TerminalCell lower (GapSchedule.priorAt 0) d s →
      HalfJoint.hardMass Grid.Q n A d (GapSchedule.priorAt 0) ≤ hard.pos s)
    (physical : PackedChain.Suffix.SoundAt 6635
      (GapSchedule.modelAt n A lower (GapSchedule.priorAt 0) hard)
      (GapSchedule.cursorAt snapshots {first-1}) (GapSchedule.markedAt {first-1})) :
    PackedChain.Suffix.SoundAt 6635 (GapSchedule.modelAt n A lower (GapSchedule.priorAt 0) hard)
      (GapSchedule.cursorAt snapshots {last}) (GapSchedule.markedAt {last}) :=
  GapSchedule.physical_after_batch (start:={first-1}) (count:={last-first+1}) (by decide) (by decide)
    coordinates baseRead (@baseBound) (by decide) physical groups_checked steps_checked

#print axioms groups_checked
#print axioms steps_checked
#print axioms physical_endpoint

end {NAMESPACE}.Batch{first}To{last}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path, help="directory from --emit-gap-witness")
    parser.add_argument("work", type=Path, help="directory for checked Lean modules")
    parser.add_argument("--seed", type=Path, required=True, help="directory with TerminalPackedPilot/FrozenSuffixStages.olean")
    parser.add_argument("--first", type=int, default=6)
    parser.add_argument("--last", type=int, required=True)
    parser.add_argument("--memory", type=int, default=14000)
    parser.add_argument("--assemble-only", action="store_true", help="assemble previously checked transitions")
    args = parser.parse_args()
    witness, work, seed = (path.resolve() for path in (args.witness, args.work, args.seed))
    if not 6 <= args.first <= args.last <= 4303:
        parser.error("the replay must lie in stages 6 through 4303")
    if not (seed / "TerminalPackedPilot/FrozenSuffixStages.olean").is_file():
        parser.error("--seed must contain the checked stage 1606 to 1610 modules")
    folder = work / NAMESPACE
    folder.mkdir(parents=True, exist_ok=True)
    if args.first > 6 and not (folder / f"Step{args.first-1}.olean").is_file():
        parser.error("--first requires the previous checked stage in the work directory")
    env = replay_env(work)
    paths = [env["LEAN_PATH"], str(seed), os.environ.get("LEAN_PATH", "")]
    env["LEAN_PATH"] = os.pathsep.join(path for path in paths if path)
    env["OPPERMANN_QUADRATIC_SUFFIX_WITNESS"] = str(witness)
    scores = [word for word, in iter_unpack("<H", (witness / "common-tail-stage-levels.bin").read_bytes())]
    if len(scores) != 4304:
        raise ValueError("incomplete quadratic stage layout")
    revision = hashlib.sha256()
    for file in ("HalfTerminalQuadraticPackedCache", "HalfTerminalQuadraticPackedPrune",
                 "HalfTerminalQuadraticPackedSuffixStep", "HalfTerminalQuadraticGapSchedule"):
        revision.update((PROJECT / f"OppermannP2/{file}.lean").read_bytes())
    for stage in range(args.first, args.last+1):
        started = monotonic()
        data = state_source(stage, witness, scores[stage])
        if args.assemble_only:
            if not (folder / f"Step{stage}.olean").is_file() or not (folder / f"Data{stage}.olean").is_file():
                raise ValueError(f"missing checked transition for stage {stage}")
            if (folder / f"Data{stage}.lean").read_text(encoding="utf-8") != data:
                raise ValueError(f"snapshot for stage {stage} differs from the checked input")
            continue
        checked_module(work, f"Data{stage}", data, env, args.memory, namespace=NAMESPACE)
        inputs = hashlib.sha256()
        inputs.update(revision.digest())
        inputs.update(data.encode())
        if stage > 6:
            inputs.update((folder / f"Data{stage-1}.lean").read_bytes())
        step = step_source(stage, scores[stage-1], inputs.hexdigest())
        checked_module(work, f"Step{stage}", step, env, args.memory, namespace=NAMESPACE)
        print(f"Checked stage {stage}, score {scores[stage]}, in {monotonic()-started:.2f} seconds.", flush=True)
    name = f"Batch{args.first}To{args.last}"
    checked_module(work, name, batch_source(args.first, args.last, scores[args.first-1]),
                   env, args.memory, namespace=NAMESPACE)


if __name__ == "__main__":
    main()
