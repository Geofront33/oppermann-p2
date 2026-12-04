#!/usr/bin/env python3
"""Generate and kernel-check packed checkpoints with a moving first address."""

import argparse
import hashlib
import os
from pathlib import Path
from struct import iter_unpack
from time import monotonic

from check_quadratic_suffix_batch import read_group
from check_first_terminal_even_stage import PROJECT, checked_module, replay_env


NAMESPACE = "QuadraticMovingReplay"
SEED_MODULE = "TerminalPackedPilot.MovingNativeBatch"


def previous_state(stage):
    return "movingSample5" if stage == 6 else f"data{stage-1}"


def step_source(stage, previous, score, group, revision):
    imported = SEED_MODULE if stage == 6 else f"{NAMESPACE}.Step{stage-1}"
    before = previous_state(stage)
    offset = (2730 + score) // 2
    discard = offset - (2730 + previous) // 2
    return f"""/- Moving replay checker SHA-256 {revision}. -/
import {imported}

namespace {NAMESPACE}
open OppermannP2.HalfTerminalQuadratic OppermannPackedStagePilot LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.SimdWords (mix)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def group{stage} : Group := {group}

theorem group{stage}_checked : checkGroup terminalHigh (GapSchedule.group {stage-1}) group{stage}=true := by
  decide +kernel

private def cropped : PackedStage := gapSlice% {before} {discard}
private theorem crop_exact : {before}.suffix {discard}=cropped := by rfl

checkPackedPilot% data{stage} computed{stage}
  (cropped.stepSuffixPruned {offset} {17023-offset} (mix {17024-offset} coordinate 0)
    (suffixPair {offset} base) group{stage} false {previous} {previous-944})

theorem step{stage}_checked :
    ({before}.suffix {discard}).stepSuffixPruned {offset} {17023-offset}
      (mix {17024-offset} coordinate 0) (suffixPair {offset} base)
      group{stage} false {previous} {previous-944}=some data{stage} := by
  rw [crop_exact]
  exact computed{stage}

#print axioms group{stage}_checked
#print axioms step{stage}_checked

end {NAMESPACE}
"""


def batch_source(first, last):
    stages = range(first, last+1)
    continuation = "\n".join(f"  | {stage} => data{stage}" for stage in stages)
    factors = "\n".join(f"  | {stage-1} => group{stage}" for stage in stages)
    comparisons = "\n".join(f"  · exact group{stage}_checked" for stage in stages)
    steps = ", ".join(f"⟨by decide,step{stage}_checked⟩" for stage in stages)
    start, count = first-1, last-first+1
    return f"""import {NAMESPACE}.Step{last}

namespace {NAMESPACE}.Batch{first}To{last}
open OppermannP2 OppermannP2.HalfTerminalQuadratic OppermannPackedStagePilot
open LegendreP2 LegendreP2.FiniteSieve

set_option Elab.async false
set_option maxRecDepth 100000

def groups : ℕ → Group
{factors}
  | _ => group{last}

noncomputable def snapshots : ℕ → PackedStage
{continuation}
  | _ => {previous_state(first)}

theorem groups_checked (j : ℕ) (first : {start} ≤ j) (last : j < {last}) :
    checkGroup terminalHigh (GapSchedule.group j) (groups j)=true := by
  interval_cases j
{comparisons}

theorem steps_checked :
    PackedChain.Moving.Checked phaseFloor coordinate base (GapSchedule.cursorAt snapshots {start})
      (GapSchedule.frozenEntriesFrom groups snapshots {start} {count}) :=
  ⟨{steps},trivial⟩

theorem physical_endpoint {{n A lower : ℕ}} (hard : Table)
    (agrees : Simd.Agrees Simd.words 17023 (evenColumns hard) base)
    (baseBound : ∀ {{d s}}, TerminalCell lower (GapSchedule.priorAt 0) d s →
      HalfJoint.hardMass Grid.Q n A d (GapSchedule.priorAt 0) ≤ hard.pos s)
    (physical : PackedChain.Suffix.SoundAt (phaseFloor (BridgeTail.layoutScore {start}))
      (GapSchedule.modelAt n A lower (GapSchedule.priorAt 0) hard)
      (GapSchedule.cursorAt snapshots {start}) (GapSchedule.markedAt {start})) :
    PackedChain.Suffix.SoundAt (phaseFloor (BridgeTail.layoutScore {last}))
      (GapSchedule.modelAt n A lower (GapSchedule.priorAt 0) hard)
      (GapSchedule.cursorAt snapshots {last}) (GapSchedule.markedAt {last}) :=
  GapSchedule.physical_after_moving_batch (start:={start}) (count:={count}) coordinates agrees
    (@baseBound) (by decide) physical groups_checked steps_checked

#print axioms physical_endpoint

end {NAMESPACE}.Batch{first}To{last}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path, help="directory with the candidate factor coefficients")
    parser.add_argument("work", type=Path, help="directory for the checked Lean modules")
    parser.add_argument("--seed", type=Path, required=True, help="directory with the checked moving seed modules")
    parser.add_argument("--first", type=int, default=6)
    parser.add_argument("--last", type=int, required=True)
    parser.add_argument("--memory", type=int, default=17500)
    args = parser.parse_args()
    witness, work, seed = (path.resolve() for path in (args.witness, args.work, args.seed))
    if not 6 <= args.first <= args.last <= 4303:
        parser.error("the batch must lie in stages 6 through 4303")
    if not (seed / "TerminalPackedPilot/MovingNativeBatch.olean").is_file():
        parser.error("--seed must contain the checked moving batch through stage 5")
    folder = work / NAMESPACE
    if args.first > 6 and not (folder / f"Step{args.first-1}.olean").is_file():
        parser.error("--first requires the previous checked moving stage")
    folder.mkdir(parents=True, exist_ok=True)
    env = replay_env(work)
    paths = [env["LEAN_PATH"], str(seed), os.environ.get("LEAN_PATH", "")]
    env["LEAN_PATH"] = os.pathsep.join(path for path in paths if path)
    scores = [score for score, in iter_unpack("<H", (witness / "common-tail-stage-levels.bin").read_bytes())]
    if len(scores) != 4304:
        raise ValueError("incomplete quadratic stage layout")

    revision = hashlib.sha256()
    for name in ("PackedProduct", "PackedCache", "PackedPrune", "PackedSuffixStep", "GapSchedule", "GapMovingReplay"):
        revision.update((PROJECT / f"OppermannP2/HalfTerminalQuadratic{name}.lean").read_bytes())
    predecessor = seed / "TerminalPackedPilot/MovingNativeBatch.olean"
    if args.first > 6:
        predecessor = folder / f"Step{args.first-1}.olean"
    for stage in range(args.first, args.last+1):
        started = monotonic()
        stage_inputs = revision.copy()
        stage_inputs.update(predecessor.read_bytes())
        group = read_group(witness, stage, scores[stage])
        source = step_source(stage, scores[stage-1], scores[stage], group, stage_inputs.hexdigest())
        checked_module(work, f"Step{stage}", source, env, args.memory, namespace=NAMESPACE)
        predecessor = folder / f"Step{stage}.olean"
        print(f"Checked moving stage {stage}, score {scores[stage]}, in {monotonic()-started:.2f} seconds.", flush=True)
    name = f"Batch{args.first}To{args.last}"
    checked_module(work, name, batch_source(args.first, args.last), env, args.memory, namespace=NAMESPACE)


if __name__ == "__main__":
    main()
