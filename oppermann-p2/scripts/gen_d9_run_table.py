#!/usr/bin/env python3
"""Generate Lean checks that share endpoint and square-root certificates over runs."""

import argparse
from collections import defaultdict
from pathlib import Path
import re

from gen_d9_power_registry import ANALYTIC, ROOT
from gen_terminal_1837_spatial import fraction, product


def load_words(height):
    levels = (ANALYTIC/f"D9CoarseLevels{height}.lean").read_text()
    anchor, cutoff, mark = map(int,re.search(r"def anchor : Anchor := ⟨(\d+),(\d+),(\d+)⟩",levels).groups())
    name = f"data/d9-coarse-{height}.runs.tsv"
    first = cutoff//4
    stop = (mark+3)//4-21
    totals = defaultdict(int)
    last = defaultdict(int)
    for line in (ROOT/name).read_text().splitlines():
        i,start,count,_,_,_,debit,*roots = map(int,line.split())
        if not first<=i<stop or start!=last[i] or count<=0 or len(roots)!=5:
            raise ValueError(f"invalid run on marked bit {i}")
        totals[i] += debit
        last[i] = start+count
    if set(totals)!=set(range(first,stop)):
        raise ValueError("marked bits missing in grouped receipts")
    norm = fraction(248*cutoff,400)
    words = [product(fraction(mark-max(cutoff,4*i),mark),product(norm,totals[i])) for i in range(first,stop)]
    return anchor,cutoff,first,stop,name,words


def emit_base(height, registry, anchor, first, stop, name, block):
    starts = list(range(first,stop,block))
    tables = "\n".join(f'private def raw{k} : Array (Array (Array ℕ)) := runRows% "{name}" {low} {min(block,stop-low)}'
                       for k,low in enumerate(starts))
    cases = "\n".join(f"  | {k} => raw{k}" for k in range(len(starts)))
    return f"""import OppermannP2.Analytic.D9RunRows
import OppermannP2.Analytic.D9CoarseProfiles{height}
import OppermannP2.Analytic.BrunPowerRegistry{registry}

namespace OppermannP2.D9Terminal.H{height}

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

{tables}

private def dataBlock : ℕ → Array (Array (Array ℕ))
{cases}
  | _ => #[]

def runReceipts (i : ℕ) : List RunReceipt :=
  let k := i-{first}
  (((dataBlock (k/{block}))[k%{block}]?.getD #[]).map RunReceipt.decode).toList

def runSpatial (i : ℕ) : ℕ := RunReceipt.spatialWord anchor i (runReceipts i)

def runChecked (i : ℕ) : Prop := 9 ≤ level i ∧
  RunReceipt.checkedRow Registry{registry}.entries Registry{registry}.lookup physicalProfile i {4*anchor} (level i) (runReceipts i) 0

noncomputable instance (i : ℕ) : Decidable (runChecked i) := by unfold runChecked; infer_instance

noncomputable def checkRuns (start count : ℕ) : Bool := (List.range' start count).all fun i => decide (runChecked i)

theorem join_run_checks {{start left right : ℕ}} (first : checkRuns start left=true)
    (second : checkRuns (start+left) right=true) : checkRuns start (left+right)=true := by
  unfold checkRuns at *
  rw [←List.range'_append_1,List.all_append,first,second]
  rfl

def runSpatialGroup (start count : ℕ) : ℕ := ((List.range' start count).map runSpatial).sum

theorem join_run_cost {{start mid stop x y : ℕ}} (left : start ≤ mid) (right : mid ≤ stop)
    (a : (∑ i∈Ico start mid,runSpatial i)=x) (b : (∑ i∈Ico mid stop,runSpatial i)=y) :
    (∑ i∈Ico start stop,runSpatial i)=x+y := by
  rw [←sum_Ico_consecutive runSpatial left right,a,b]

theorem append_run_cost {{start mid count x y : ℕ}} (left : start ≤ mid)
    (a : (∑ i∈Ico start mid,runSpatial i)=x) (b : runSpatialGroup mid count=y) :
    (∑ i∈Ico start (mid+count),runSpatial i)=x+y := by
  apply join_run_cost left (Nat.le_add_right _ _) a
  rw [←List.toFinset_range'_1, List.sum_toFinset _ List.nodup_range',←runSpatialGroup,b]

end OppermannP2.D9Terminal.H{height}
"""


def emit_fast(height, registry, anchor):
    return f"""import OppermannP2.Analytic.D9RunTableBase{height}
import OppermannP2.Analytic.D9RunBoolean
import OppermannP2.Analytic.D9PackedPowerBank{registry}

namespace OppermannP2.D9Terminal.H{height}

open BrunBudget D9CoarseProfile

noncomputable def fastRuns (start count : ℕ) : Bool := (List.range' start count).all fun i =>
  decide (9 ≤ level i) && RunReceipt.checkPriceRow Registry{registry}.packedPrice
    physicalProfile i {4*anchor} (level i) (runReceipts i) 0

theorem checkRuns_of_fast {{start count : ℕ}} (checked : fastRuns start count=true) :
    checkRuns start count=true := by
  apply List.all_eq_true.mpr
  intro i member
  have valid := List.all_eq_true.mp checked i member
  simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
  exact decide_eq_true ⟨valid.1,(RunReceipt.checkPriceRow_sound Registry{registry}.packedPrice_eq
    _ _ _ _ _ 0).mp valid.2⟩

end OppermannP2.D9Terminal.H{height}
"""


def emit_part(height, index, start, words, fast):
    table = "Fast" if fast else "Base"
    lines = [f"import OppermannP2.Analytic.D9RunTable{table}{height}",
             f"namespace OppermannP2.D9Terminal.H{height}","open Finset",
             "set_option maxRecDepth 50000", "set_option maxHeartbeats 0", "set_option Elab.async false"]
    total = 0
    for offset in range(0,len(words),4):
        low = start+offset
        count = min(4,len(words)-offset)
        word = sum(words[offset:offset+count])
        current = offset+count
        if fast:
            lines += [f"private theorem fast{offset} : fastRuns {low} {count}=true := by decide +kernel",
                      f"private theorem checked{offset} : checkRuns {low} {count}=true := checkRuns_of_fast fast{offset}"]
        else:
            lines.append(f"private theorem checked{offset} : checkRuns {low} {count}=true := by decide +kernel")
        lines.append(f"private theorem word{offset} : runSpatialGroup {low} {count}={word} := by decide +kernel")
        join_check = f"join_run_checks valid{offset-4} checked{offset}" if offset else "checked0"
        prior = f"paid{offset-4}" if offset else "(by simp only [Ico_self,sum_empty])"
        lines += [f"private theorem valid{offset} : checkRuns {start} {current}=true := {join_check}",
                  f"""private theorem paid{offset} : (∑ i∈Ico {start} {start+current},runSpatial i)={total+word} :=
  @append_run_cost {start} {low} {count} {total} {word} (by decide) {prior} word{offset}"""]
        total += word
    lines += [f"theorem checked_run_part{index} : checkRuns {start} {len(words)}=true := valid{offset}",
              f"theorem paid_run_part{index} : (∑ i∈Ico {start} {start+len(words)},runSpatial i)={total} := paid{offset}",
              f"#print axioms checked_run_part{index}\n#print axioms paid_run_part{index}",
              f"end OppermannP2.D9Terminal.H{height}"]
    return "\n\n".join(lines)+"\n"


def emit_table(height, anchor, cutoff, registry, first, stop, cost, parts):
    lines = [*(f"import OppermannP2.Analytic.D9RunTable{height}P{k}" for k in range(len(parts))),
             f"namespace OppermannP2.D9Terminal.H{height}", "open Finset Real BrunBudget D9CoarseProfile",
             "open BrunMarkedAdapter (sieveSign)", "open HighMarkedRosser (upperModuli weight)",
             "open HalfTable (halfTableVolume)", "open LegendreP2.DyadicPrimeMass (Theta4)",
             "set_option maxRecDepth 50000", "set_option maxHeartbeats 0", "set_option Elab.async false"]
    total = 0
    for k, (left, right) in enumerate(parts):
        subtotal = sum(cost[left-first:right-first])
        check = f"join_run_checks checkedThrough{k-1} checked_run_part{k}" if k else "checked_run_part0"
        paid = (f"@join_run_cost {first} {left} {right} {total} {subtotal} (by decide) (by decide) "
                f"paidThrough{k-1} paid_run_part{k}") if k else "paid_run_part0"
        total += subtotal
        lines += [f"private theorem checkedThrough{k} : checkRuns {first} {right-first}=true := {check}",
                  f"private theorem paidThrough{k} : (∑ i∈Ico {first} {right},runSpatial i)={total} := {paid}"]
    lines += [f"theorem runSpatial_total : (∑ i∈Ico {first} {stop},runSpatial i)={total} := paidThrough{k}",
              f"""theorem runChecked_of_mem {{i : ℕ}} (hi : i∈Ico {first} {stop}) : runChecked i := by
  have inside : i∈List.range' {first} {stop-first} := List.mem_range'_1.mpr (mem_Ico.mp hi)
  exact of_decide_eq_true (List.all_eq_true.mp checkedThrough{k} i inside)""",
              f"""theorem runSpatial_sound {{n A i : ℕ}} (theta : Theta4) (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^{4*anchor}≤(n^2+2*n)^4) (hi : i∈Ico {first} {stop}) :
    |halfTentRectangle n A (upperModuli {cutoff} (level i)) (primesInBit anchor i) sieveSign (weight anchor.mark)| ≤
      value (runSpatial i)*halfTableVolume n {cutoff} := by
  have checked_i := runChecked_of_mem hi
  apply RunReceipt.spatialWord_sound Registry{registry}.checked Registry{registry}.lookup physicalProfile checked_i.2
    theta (by decide) (show i∈anchor.bits from hi) checked_i.1 hn side height
  intro r hr
  have levelLarge : 9 ≤ level i := checked_i.1
  have live : r < (level i+3)/4-2 := by unfold lastBit at hr; omega
  have supported := modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))
  exact supported""",
              "#print axioms runSpatial_total\n#print axioms runSpatial_sound",
              f"end OppermannP2.D9Terminal.H{height}"]
    return "\n\n".join(lines)+"\n"


def write_source(module, source):
    path = ANALYTIC/f"{module}.lean"
    if not path.exists() or path.read_text() != source:
        path.write_text(source)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("height",type=int)
    parser.add_argument("--registry",required=True)
    parser.add_argument("--batch-marks",type=int,default=12)
    parser.add_argument("--fast-from-part",type=int,
                        help="use the proved packed Boolean check starting with this partition")
    args=parser.parse_args()
    if (args.batch_marks<=0 or re.fullmatch(r"[0-9][A-Za-z0-9_]*",args.registry) is None
            or (args.fast_from_part is not None and args.fast_from_part<0)):
        parser.error("expected a positive batch length and a Lean registry suffix")
    height=args.height
    anchor,cutoff,first,stop,name,words=load_words(height)
    write_source(f"D9RunTableBase{height}",emit_base(height,args.registry,anchor,first,stop,name,8))
    if args.fast_from_part is not None:
        write_source(f"D9RunTableFast{height}",emit_fast(height,args.registry,anchor))
    parts=[]
    for k, at in enumerate(range(first,stop,args.batch_marks)):
        end=min(stop,at+args.batch_marks)
        fast = args.fast_from_part is not None and args.fast_from_part<=k
        write_source(f"D9RunTable{height}P{k}",emit_part(height,k,at,words[at-first:end-first],fast))
        parts.append((at,end))
    write_source(f"D9RunTable{height}",emit_table(height,anchor,cutoff,args.registry,first,stop,words,parts))
    print(f"{height}: {len(parts)} Lean batches, spatial total {sum(words)}")


if __name__=="__main__":
    main()
