import OppermannP2.Analytic.D9RunRows
import OppermannP2.Analytic.D9CoarseProfiles1144
import OppermannP2.Analytic.BrunPowerRegistry1119Through1156

namespace OppermannP2.D9Terminal.H1144

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

private def raw0 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 115 8
private def raw1 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 123 8
private def raw2 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 131 8
private def raw3 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 139 8
private def raw4 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 147 8
private def raw5 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 155 8
private def raw6 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 163 8
private def raw7 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 171 8
private def raw8 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 179 8
private def raw9 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 187 8
private def raw10 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 195 8
private def raw11 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 203 8
private def raw12 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 211 8
private def raw13 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 219 8
private def raw14 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 227 8
private def raw15 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 235 8
private def raw16 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 243 8
private def raw17 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 251 8
private def raw18 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 259 8
private def raw19 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 267 8
private def raw20 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 275 8
private def raw21 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 283 8
private def raw22 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 291 8
private def raw23 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 299 8
private def raw24 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 307 8
private def raw25 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 315 8
private def raw26 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 323 8
private def raw27 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 331 8
private def raw28 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 339 8
private def raw29 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 347 8
private def raw30 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 355 8
private def raw31 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 363 8
private def raw32 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 371 8
private def raw33 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 379 8
private def raw34 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 387 8
private def raw35 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 395 8
private def raw36 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 403 8
private def raw37 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 411 8
private def raw38 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 419 8
private def raw39 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 427 8
private def raw40 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 435 8
private def raw41 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 443 8
private def raw42 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 451 8
private def raw43 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 459 8
private def raw44 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 467 8
private def raw45 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 475 8
private def raw46 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 483 8
private def raw47 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 491 8
private def raw48 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 499 8
private def raw49 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 507 8
private def raw50 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 515 8
private def raw51 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 523 8
private def raw52 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 531 8
private def raw53 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.runs.tsv" 539 4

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
  | 52 => raw52
  | 53 => raw53
  | _ => #[]

def runReceipts (i : ℕ) : List RunReceipt :=
  let k := i-115
  (((dataBlock (k/8))[k%8]?.getD #[]).map RunReceipt.decode).toList

def runSpatial (i : ℕ) : ℕ := RunReceipt.spatialWord anchor i (runReceipts i)

def runChecked (i : ℕ) : Prop := 9 ≤ level i ∧
  RunReceipt.checkedRow Registry1119Through1156.entries Registry1119Through1156.lookup physicalProfile i 4572 (level i) (runReceipts i) 0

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

end OppermannP2.D9Terminal.H1144
