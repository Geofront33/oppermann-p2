import OppermannP2.Analytic.D9RunRows
import OppermannP2.Analytic.D9CoarseProfiles1067Wide
import OppermannP2.Analytic.BrunPowerRegistry1067Wide

namespace OppermannP2.D9Terminal.H1067Wide

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

private def raw0 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 93 8
private def raw1 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 101 8
private def raw2 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 109 8
private def raw3 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 117 8
private def raw4 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 125 8
private def raw5 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 133 8
private def raw6 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 141 8
private def raw7 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 149 8
private def raw8 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 157 8
private def raw9 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 165 8
private def raw10 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 173 8
private def raw11 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 181 8
private def raw12 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 189 8
private def raw13 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 197 8
private def raw14 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 205 8
private def raw15 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 213 8
private def raw16 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 221 8
private def raw17 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 229 8
private def raw18 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 237 8
private def raw19 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 245 8
private def raw20 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 253 8
private def raw21 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 261 8
private def raw22 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 269 8
private def raw23 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 277 8
private def raw24 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 285 8
private def raw25 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 293 8
private def raw26 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 301 8
private def raw27 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 309 8
private def raw28 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 317 8
private def raw29 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 325 8
private def raw30 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 333 8
private def raw31 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 341 8
private def raw32 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 349 8
private def raw33 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 357 8
private def raw34 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 365 8
private def raw35 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 373 8
private def raw36 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 381 8
private def raw37 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 389 8
private def raw38 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 397 8
private def raw39 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 405 8
private def raw40 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 413 8
private def raw41 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 421 8
private def raw42 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 429 8
private def raw43 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 437 8
private def raw44 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 445 8
private def raw45 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 453 8
private def raw46 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 461 8
private def raw47 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 469 8
private def raw48 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 477 8
private def raw49 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 485 8
private def raw50 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 493 8
private def raw51 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1067Wide.runs.tsv" 501 5

private def dataBlock : ℕ → Array (Array (Array ℕ))
  | 0 => raw0
  | 1 => raw1
  | 2 => raw2
  | 3 => raw3
  | 4 => raw4
  | 5 => raw5
  | 6 => raw6
  | 7 => raw7
  | 8 => raw8
  | 9 => raw9
  | 10 => raw10
  | 11 => raw11
  | 12 => raw12
  | 13 => raw13
  | 14 => raw14
  | 15 => raw15
  | 16 => raw16
  | 17 => raw17
  | 18 => raw18
  | 19 => raw19
  | 20 => raw20
  | 21 => raw21
  | 22 => raw22
  | 23 => raw23
  | 24 => raw24
  | 25 => raw25
  | 26 => raw26
  | 27 => raw27
  | 28 => raw28
  | 29 => raw29
  | 30 => raw30
  | 31 => raw31
  | 32 => raw32
  | 33 => raw33
  | 34 => raw34
  | 35 => raw35
  | 36 => raw36
  | 37 => raw37
  | 38 => raw38
  | 39 => raw39
  | 40 => raw40
  | 41 => raw41
  | 42 => raw42
  | 43 => raw43
  | 44 => raw44
  | 45 => raw45
  | 46 => raw46
  | 47 => raw47
  | 48 => raw48
  | 49 => raw49
  | 50 => raw50
  | 51 => raw51
  | _ => #[]

def runReceipts (i : ℕ) : List RunReceipt :=
  let k := i-93
  (((dataBlock (k/8))[k%8]?.getD #[]).map RunReceipt.decode).toList

def runSpatial (i : ℕ) : ℕ := RunReceipt.spatialWord anchor i (runReceipts i)

def runChecked (i : ℕ) : Prop := 9 ≤ level i ∧
  RunReceipt.checkedRow Registry1067Wide.entries Registry1067Wide.lookup physicalProfile i 4268 (level i) (runReceipts i) 0

noncomputable instance (i : ℕ) : Decidable (runChecked i) := by unfold runChecked; infer_instance

noncomputable def checkRuns (start count : ℕ) : Bool := (List.range' start count).all fun i => decide (runChecked i)

theorem join_run_checks {start left right : ℕ} (first : checkRuns start left=true)
    (second : checkRuns (start+left) right=true) : checkRuns start (left+right)=true := by
  unfold checkRuns at *
  rw [←List.range'_append_1,List.all_append,first,second]
  rfl

def runSpatialGroup (start count : ℕ) : ℕ := ((List.range' start count).map runSpatial).sum

theorem join_run_cost {start mid stop x y : ℕ} (left : start ≤ mid) (right : mid ≤ stop)
    (a : (∑ i∈Ico start mid,runSpatial i)=x) (b : (∑ i∈Ico mid stop,runSpatial i)=y) :
    (∑ i∈Ico start stop,runSpatial i)=x+y := by
  rw [←sum_Ico_consecutive runSpatial left right,a,b]

theorem append_run_cost {start mid count x y : ℕ} (left : start ≤ mid)
    (a : (∑ i∈Ico start mid,runSpatial i)=x) (b : runSpatialGroup mid count=y) :
    (∑ i∈Ico start (mid+count),runSpatial i)=x+y := by
  apply join_run_cost left (Nat.le_add_right _ _) a
  rw [←List.toFinset_range'_1, List.sum_toFinset _ List.nodup_range',←runSpatialGroup,b]

end OppermannP2.D9Terminal.H1067Wide
