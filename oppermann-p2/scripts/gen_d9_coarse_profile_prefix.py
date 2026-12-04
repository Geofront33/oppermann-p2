#!/usr/bin/env python3
"""Select an exact cutoff from previously checked Rosser profile stages."""

import argparse
from pathlib import Path


def source(output, width, cutoff, through, start, compact=False, checked_terminal=False):
    profile_name = "CompactWidth" if compact else "Width"
    profile_parameters = "compactParameters" if compact else "parameters"
    sound = "ordinary_support_of_compact_run" if compact else "ordinary_support_of_run rh theta"
    name = f"{profile_name}{width}Cutoff{cutoff}"

    def channel(score, index):
        return f"CoarseProfileReplay.{profile_name}{width}Score{score}Channel{index}"

    modules = ["OppermannP2.Analytic.D9CoarseProfileRead", "OppermannP2.Analytic.TailPrimeInputsRH"]
    if compact:
        modules.append("OppermannP2.Analytic.D9CoarseCompactProfile")
    modules.extend(channel(through,i) for i in range(1,14))
    if start:
        modules.extend(channel(start,i) for i in range(1,14))
    imports = "\n".join(f"import {mod}" for mod in modules)
    header = f"""{imports}

/-! Certified ordinary support profiles at quarter score {cutoff}. -/

namespace CoarseProfileReplay.{name}

open LegendreP2 LegendreP2.Rosser.Groups
open ModelBank VectorWords OppermannP2.D9CoarseProfile
open DyadicBlockMachine.PriceWords
open LegendreP2.DyadicPrimeMass (Theta4)
open OppermannP2.TailPrimeInputsRH (rh)

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false
"""
    columns = []
    for i in range(1,14):
        last = channel(through,i)
        at = f"{last}.at{cutoff}"
        proof = f"quoteCoarsePrefix% checked{i} {at}"
        if start:
            prev = channel(start,i)
            proof = f"""private theorem checked{i} :
    segment ({profile_parameters} {width} (fun _ _ => 2^53)) {i} 0 (initial {width} {i}) {cutoff} = some column{i} :=
  @append_checked {last}.spec {i} {start} {cutoff-start} (initial {width} {i})
    {prev}.terminal column{i} {prev}.checked {at}"""
        elif checked_terminal:
            proof = f"""private theorem checked{i} :
    segment ({profile_parameters} {width} (fun _ _ => 2^53)) {i} 0 (initial {width} {i}) {cutoff} = some column{i} :=
  {last}.checked"""
        path = str(output/f"{name}Channel{i}.txt").replace("\\","\\\\").replace('"','\\"')
        columns.append(f"""
private def column{i} : Words := coarseProfileWords% {at}
{proof}
private def upper{i} : ℕ := coarseUpperLane% {at}
private theorem upper_eq{i} : column{i}.upper = upper{i} := rfl

exportCoarseProfile% {at} {width} "{path}"
""")
    profile = "\n".join(f"  | {i+2} => (⟨0,upper{i}⟩ : Words).cell {width} true j" for i in range(1,14))
    cases = "\n".join(f"""  · change _ ≤ val ((⟨0,upper{i}⟩ : Words).cell {width} true j)
    rw [← upper_eq{i},upper_only]
    exact {sound} (levels:={width}) (z:={cutoff})
      (j:=j) (s:={i+2}) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked{i} fit"""
      for i in range(1,14))
    footer = f"""
def profile (s j : ℕ) : ℕ :=
  match s with
{profile}
  | _ => 0

private theorem upper_only (column : Words) (j : ℕ) :
    (⟨0,column.upper⟩ : Words).cell {width} true j = column.cell {width} true j := rfl

theorem bound (theta : Theta4) {{s j : ℕ}} (low : 3 ≤ s) (high : s ≤ 15) (fit : j < {width}) :
    support CompletePrimes.score (profileSeed s) (DyadicRosserSchedule.schedule ScoredSieve.noClip {cutoff}) true j ≤
      val (profile s j) := by
  interval_cases s
{cases}

#print axioms bound

end CoarseProfileReplay.{name}
"""
    return name, header+"".join(columns)+footer


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    parser.add_argument("--width",type=int,required=True)
    parser.add_argument("--cutoff",type=int,required=True)
    parser.add_argument("--through",type=int,required=True)
    parser.add_argument("--start",type=int,default=0)
    parser.add_argument("--compact", action="store_true",
                        help="select a cutoff from the compact reciprocal profiles")
    parser.add_argument("--checked-terminal", action="store_true",
                        help="reuse the channel module's already joined prefix proof")
    args = parser.parse_args()
    if not 0 <= args.start < args.cutoff <= args.through:
        parser.error("require 0 ≤ start < cutoff ≤ through")
    if args.checked_terminal and (args.start != 0 or args.cutoff != args.through):
        parser.error("--checked-terminal requires --cutoff equal to --through and --start 0")
    output = args.output.resolve()/"CoarseProfileReplay"
    output.mkdir(parents=True,exist_ok=True)
    name,text = source(output,args.width,args.cutoff,args.through,args.start,args.compact,args.checked_terminal)
    (output/f"{name}.lean").write_text(text)


if __name__ == "__main__":
    main()
