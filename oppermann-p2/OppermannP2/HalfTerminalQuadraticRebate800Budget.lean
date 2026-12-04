import OppermannP2.HalfTerminalQuadraticRebate800Schedule
import OppermannP2.HalfTerminalQuadraticConclusion
import OppermannP2.HalfTerminalQuadraticCenteredCost
import OppermannP2.HalfTerminalQuadraticHardPagesData

/-! The same row ledger serves width four and width one at trim 400. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Budget

open Lean Elab Term
open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open Cutpoints (edge)
open Rebate800Schedule (count State level recordedStage)
open private physical_bucket score_members from OppermannP2.HalfTerminalQuadraticRowCost

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 45000

def rowLo (i : Fin 544) : ℕ := if i.val < 416 then 29504+4*i.val else 31168+(i.val-416)
def rowHi (i : Fin 544) : ℕ := if i.val < 416 then rowLo i+4 else rowLo i+1
def trimAt (i : Fin 544) : ℕ := rowHi i-400

theorem row_bounds (i : Fin 544) :
    29504 ≤ rowLo i ∧ rowLo i ≤ rowHi i ∧ rowHi i ≤ 31296 ∧ rowHi i ≤ rowLo i+4 := by
  have index := i.isLt
  unfold rowHi rowLo
  split_ifs <;> omega

theorem row_cover {n : ℕ} (band : InFiniteScore 29504 31296 n) :
    ∃ i : Fin 544,InFiniteScore (rowLo i) (rowHi i) n := by
  by_cases wide : (n+1)^128 ≤ (2:ℕ)^31168
  · obtain ⟨i,lo,hi⟩ := finite_score_grid_cover (rowSize:=4) (rows:=416) (by decide) ⟨band.1,wide⟩
    refine ⟨⟨i.val,i.isLt.trans (by decide)⟩,?_⟩
    simpa only [InFiniteScore,rowLo,rowHi,ite_eq_left i.isLt,Nat.mul_add,Nat.mul_one,Nat.add_assoc] using And.intro lo hi
  · obtain ⟨i,lo,hi⟩ := finite_score_grid_cover (rowSize:=1) (rows:=128) (by decide)
      ⟨(not_le.mp wide).le,band.2⟩
    let j : Fin 544 := ⟨416+i.val,Nat.add_lt_add_left i.isLt 416⟩
    have lower : rowLo j=31168+i.val := by
      unfold rowLo j
      simp [Nat.not_lt_of_ge (Nat.le_add_right 416 i.val)]
    have upper : rowHi j=rowLo j+1 := by
      unfold rowHi
      have found : ¬j.val < 416 := Nat.not_lt_of_ge (Nat.le_add_right 416 i.val)
      rw [ite_eq_right found]
    refine ⟨j,?_⟩
    simpa only [InFiniteScore,lower,upper,Nat.one_mul,Nat.add_assoc] using And.intro lo hi

elab "rebate800DebitWords%" : term => do
  let some source := (System.FilePath.mk (←getFileName)).parent
    | throwError "missing source directory"
  let path := source / ".." / "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/margins.tsv"
  let rows ← IO.FS.lines path
  unless rows.size=544 do throwError "incorrect number of rebate-800 rows"
  let mut debit : Array Expr := #[]
  for item in rows do
    let fields := item.splitOn "\t"
    let some word := fields[4]?.bind String.toNat? | throwError "missing marked debit"
    debit := debit.push (mkNatLit word)
  return mkApp2 (mkConst ``List.toArray [Level.zero]) (mkConst ``Nat) (← Meta.mkListLit (mkConst ``Nat) debit.toList)

private def words : Array ℕ := rebate800DebitWords%

def debit (i : Fin 544) : ℕ := words[i.val]!
def square (i : Fin 544) : ℕ := if rowLo i < 30812 then 20700001 else 19810001

private noncomputable def cachedBase (lo : ℕ) : ℕ := (-HardReplay.cachedPages.table.neg (33536-lo)).toNat

private theorem cachedBase_eq (lo : ℕ) : cachedBase lo=baseWord lo := by
  unfold cachedBase
  rw [(HardReplay.page_read HardReplay.pages_checked ((Nat.sub_le _ _).trans (by decide))).2]
  simp [Simd.wordTable,Simd.words,baseWord]

private def CheckMargin (i : Fin 544) : Prop :=
  debit i+square i+5428115 ≤ grossWord (cachedBase (rowLo i)) (rowHi i) (trimAt i)

private noncomputable instance (i : Fin 544) : Decidable (CheckMargin i) := Nat.decLe _ _

private def MarginBlock (group : Fin 17) : Prop :=
  ∀ slot : Fin 32, CheckMargin ⟨32*group.val+slot.val,by omega⟩

private theorem marginBlock0 : MarginBlock (0:Fin 17) := by
  unfold MarginBlock
  decide +kernel
private theorem marginBlock1 : MarginBlock (1:Fin 17) := by
  unfold MarginBlock
  decide +kernel
private theorem marginBlock2 : MarginBlock (2:Fin 17) := by
  unfold MarginBlock
  decide +kernel
private theorem marginBlock3 : MarginBlock (3:Fin 17) := by
  unfold MarginBlock
  decide +kernel
private theorem marginBlock4 : MarginBlock (4:Fin 17) := by
  unfold MarginBlock
  decide +kernel
private theorem marginBlock5 : MarginBlock (5:Fin 17) := by
  unfold MarginBlock
  decide +kernel
private theorem marginBlock6 : MarginBlock (6:Fin 17) := by
  unfold MarginBlock
  decide +kernel
private theorem marginBlock7 : MarginBlock (7:Fin 17) := by
  unfold MarginBlock
  decide +kernel
private theorem marginBlock8 : MarginBlock (8:Fin 17) := by
  unfold MarginBlock
  decide +kernel
private theorem marginBlock9 : MarginBlock (9:Fin 17) := by
  unfold MarginBlock
  decide +kernel
private theorem marginBlock10 : MarginBlock (10:Fin 17) := by
  unfold MarginBlock
  decide +kernel
private theorem marginBlock11 : MarginBlock (11:Fin 17) := by
  unfold MarginBlock
  decide +kernel
private theorem marginBlock12 : MarginBlock (12:Fin 17) := by
  unfold MarginBlock
  decide +kernel
private theorem marginBlock13 : MarginBlock (13:Fin 17) := by
  unfold MarginBlock
  decide +kernel
private theorem marginBlock14 : MarginBlock (14:Fin 17) := by
  unfold MarginBlock
  decide +kernel
private theorem marginBlock15 : MarginBlock (15:Fin 17) := by
  unfold MarginBlock
  decide +kernel
private theorem marginBlock16 : MarginBlock (16:Fin 17) := by
  unfold MarginBlock
  decide +kernel

private theorem marginBlock (g : Fin 17) : MarginBlock g := by
  have possible : g.val=0 ∨ g.val=1 ∨ g.val=2 ∨ g.val=3 ∨ g.val=4 ∨ g.val=5 ∨ g.val=6 ∨ g.val=7 ∨ g.val=8 ∨ g.val=9 ∨ g.val=10 ∨ g.val=11 ∨ g.val=12 ∨ g.val=13 ∨ g.val=14 ∨ g.val=15 ∨ g.val=16 := by omega
  rcases possible with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [Fin.ext (show g.val=(0:Fin 17).val from h)]
    exact marginBlock0
  · rw [Fin.ext (show g.val=(1:Fin 17).val from h)]
    exact marginBlock1
  · rw [Fin.ext (show g.val=(2:Fin 17).val from h)]
    exact marginBlock2
  · rw [Fin.ext (show g.val=(3:Fin 17).val from h)]
    exact marginBlock3
  · rw [Fin.ext (show g.val=(4:Fin 17).val from h)]
    exact marginBlock4
  · rw [Fin.ext (show g.val=(5:Fin 17).val from h)]
    exact marginBlock5
  · rw [Fin.ext (show g.val=(6:Fin 17).val from h)]
    exact marginBlock6
  · rw [Fin.ext (show g.val=(7:Fin 17).val from h)]
    exact marginBlock7
  · rw [Fin.ext (show g.val=(8:Fin 17).val from h)]
    exact marginBlock8
  · rw [Fin.ext (show g.val=(9:Fin 17).val from h)]
    exact marginBlock9
  · rw [Fin.ext (show g.val=(10:Fin 17).val from h)]
    exact marginBlock10
  · rw [Fin.ext (show g.val=(11:Fin 17).val from h)]
    exact marginBlock11
  · rw [Fin.ext (show g.val=(12:Fin 17).val from h)]
    exact marginBlock12
  · rw [Fin.ext (show g.val=(13:Fin 17).val from h)]
    exact marginBlock13
  · rw [Fin.ext (show g.val=(14:Fin 17).val from h)]
    exact marginBlock14
  · rw [Fin.ext (show g.val=(15:Fin 17).val from h)]
    exact marginBlock15
  · rw [Fin.ext (show g.val=(16:Fin 17).val from h)]
    exact marginBlock16


private theorem cached_margin (i : Fin 544) : CheckMargin i := by
  let g : Fin 17 := ⟨i.val/32,by omega⟩
  let slot : Fin 32 := ⟨i.val%32,by omega⟩
  have same : (⟨32*g.val+slot.val,by omega⟩ : Fin 544)=i := Fin.ext (Nat.div_add_mod i.val 32)
  have checked := marginBlock g slot
  rwa [same] at checked

theorem margin : ∀ i : Fin 544,
    debit i+square i+5428115 ≤ grossWord (baseWord (rowLo i)) (rowHi i) (trimAt i) := by
  intro i
  rw [←cachedBase_eq]
  exact cached_margin i

theorem square_bound {n : ℕ} (i : Fin 544) (large : 511 ≤ n)
    (band : InFiniteScore (rowLo i) (rowHi i) n) :
    let T := (2:ℕ)^HalfGreaves.cubeExponent (rowHi i)
    let H := 2*halfRadius n
    let Y := trimAt i
    n^2+2*n < (T+1)^3 ∧
      (Grid.Q:ℝ)/H*(2*H*squareSum 5793 (2*rowHi i:ℕ) Y T+4*(3*(Y:ℝ)-(2*rowHi i:ℕ))*T)/Y ≤ square i := by
  obtain ⟨lower,order,upper,_⟩ := row_bounds i
  unfold square trimAt
  split_ifs with early
  · simpa only [Nat.cast_ofNat,show (20700000:ℝ)+1=20700001 by norm_num] using
      square_loss_of_floor_trim (trim:=400) (denominator:=29104) (budget:=20700000)
        large lower order upper band (by decide) (by decide) (by omega) (by norm_num [Grid.Q])
  · simpa only [Nat.cast_ofNat,show (19810000:ℝ)+1=19810001 by norm_num] using
      square_loss_of_floor_trim (trim:=400) (denominator:=30412) (budget:=19810000)
        large lower order upper band (by decide) (by decide) (by omega) (by norm_num [Grid.Q])

/-- The budget is a fully directed integer inequality. The remaining per-score
inputs are centered marking costs and raw reads of the actual physical states. -/
theorem holdsAt_of_checked_routes {n : ℕ} (band : InFiniteScore 29504 31296 n)
    (fees : Fin 544 → ℕ → ℕ) (budget : ∀ i, centeredMarkingWord (trimAt i) (fees i) ≤ debit i)
    (read : ∀ i, InFiniteScore (rowLo i) (rowHi i) n → ∀ A, A=n^2 ∨ A=n*(n+1) →
      ∀ k, 1600 ≤ k → k < trimAt i →
        ∃ slot offset words,slot ≤ count ∧ level (recordedStage slot) ≤ k ∧ offset ≤ 512 ∧
          State n A (rowLo i) slot words ∧
          rawOffer words (feeAddress (rowLo i) k offset) (rowHi i-rowLo i+offset) ≤ (trimAt i*fees i k:ℕ)) :
    HoldsAt n := by
  obtain ⟨i,inRow⟩ := row_cover band
  obtain ⟨lower,order,upper,span⟩ := row_bounds i
  have positive : debit i+square i<grossWord (baseWord (rowLo i)) (rowHi i) (trimAt i) :=
    (show debit i+square i<debit i+square i+5428115 by omega).trans_le (margin i)
  apply holdsAt_of_terminal_mark_with_square_trim (trim:=400) lower order (by omega) (by decide) inRow
    (fun large => square_bound i large inRow) _ positive
  intro A side
  have live : 3200≤trimAt i := by unfold trimAt; omega
  apply marked_readout_of_fee_total (fees i)
    ((centered_bank_fee_total live (fees i)).trans (by exact_mod_cast budget i))
    (fun m hm => (Nat.zero_le A).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1)
  intro p prime rough last
  have bucket : p∈MarkBuckets.bucket 1600 (trimAt i) := by
    rw [←physical_bucket]
    exact mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr last,prime⟩,rough⟩
  obtain ⟨slot,offset,words,cycle,before,off,physical,offer⟩ := read i inRow A side (smallScore p)
    (score_members.mp bucket).2.1 ((BuchstabTwoCut.score_lt_edge prime).mpr last)
  exact Rebate800Schedule.quote lower order upper span prime rough last cycle before off physical offer

#print axioms margin
#print axioms square_bound
#print axioms holdsAt_of_checked_routes

end OppermannP2.HalfTerminalQuadratic.Rebate800Budget
