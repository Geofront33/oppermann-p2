import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.Transfer
import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.PhysicalGross
import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.PhysicalTail
import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.PhysicalPair
import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.PairIndex
import OppermannP2.Analytic.AdaptiveD9ExactPower

/-! The four-height certificate with the fixed analytic endpoint condition.
The physical ledger and the final numerical margin are checked separately. -/

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

open Finset HalfTable AdaptiveD9CompactPhysical
open SievePointwise (dyadicSquareDebit)
open AdaptiveD9CompactPairBanks (bandPrice)
open BrunBudget (PowerWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

def analyticMarkedFor (power : ℤ→ℕ) (k : Fin 4) : ℕ := ∑ i∈Icc 48 220, markedFor power k i


def analyticCredit (k : Fin 4) : ℕ :=
  ∑ b∈offDiagonal, bandPrice 193 (localHeight k) (localHeight k+1) (trim k) choices b

/-- Cleared analytic net costs for the two parity chords. The first endpoint
includes the full cost of using the last endpoint's fixed signed slices. -/
def analyticChord (k : Fin 4) : ℝ :=
  let r := (((trim k):ℝ)-970)/1
  if k.val%2=0 then (1-r)*7912201978942740+r*7916642387422907
  else (1-r)*7904515333171260+r*7909973964056085

private theorem mark_split (power : ℤ→ℕ) (k : Fin 4) :
    (∑ i∈Icc 48 ((trim k-1)/4), min (markedFor power k i) (FineD9.markedBitWords (tables k 193) 0 193 (trim k) i)) ≤
      analyticMarkedFor power k+∑ i∈Icc 221 ((trim k-1)/4), FineD9.markedBitWords (tables k 193) 0 193 (trim k) i := by
  have fit := k.isLt
  have lo : 220 ≤ (trim k-1)/4 := by unfold trim; omega
  have part : Icc 48 ((trim k-1)/4)=Icc 48 220 ∪ Icc 221 ((trim k-1)/4) := by
    ext i
    simp only [mem_union,mem_Icc]
    omega
  have sep : Disjoint (Icc 48 220) (Icc 221 ((trim k-1)/4)) := by
    apply disjoint_left.mpr
    intro i h₁ h₂
    have a := (mem_Icc.mp h₁).2
    have b := (mem_Icc.mp h₂).1
    omega
  rw [part,sum_union sep,analyticMarkedFor]
  exact add_le_add (sum_le_sum (fun _ _ => min_le_left ..)) (sum_le_sum (fun _ _ => min_le_right ..))

private def diagonalEmbedding : Fin 15 ↪ (ℕ×ℕ) where
  toFun := initialPair
  inj' x y h := by
    have coordinate := congrArg Prod.fst h
    unfold initialPair at coordinate
    apply Fin.ext
    simpa only [Nat.add_left_cancel_iff] using coordinate

private def diagonal : Finset (ℕ×ℕ) := Finset.univ.map diagonalEmbedding

private theorem initial_pair_mem (p : Fin 15) : initialPair p ∈ boxKeys.toFinset := by
  have checked : ∀ v : Fin 15, initialPair v ∈ boxKeys := by decide +kernel
  exact List.mem_toFinset.mpr (checked p)

private theorem credit_split (k : Fin 4) :
    (∑ p : Fin 15, boxWord (tables k) (K k) 193 (localHeight k+1) (trim k) (initialPair p))+
      analyticCredit k ≤ credit k := by
  let price := bandPrice 193 (localHeight k) (localHeight k+1) (trim k) choices
  let physical := boxWord (tables k) (K k) 193 (localHeight k+1) (trim k)
  have present : diagonal ⊆ boxKeys.toFinset := by
    intro b member
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp member
    exact initial_pair_mem p
  have sep : Disjoint diagonal offDiagonal := by
    apply disjoint_left.mpr
    intro b member used
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp member
    exact (mem_filter.mp used).2 rfl
  have room : diagonal ∪ offDiagonal ⊆ boxKeys.toFinset := union_subset present (filter_subset _ _)
  have total : (∑ b∈diagonal ∪ offDiagonal, max (physical b) (price b)) ≤ credit k :=
    sum_le_sum_of_subset_of_nonneg room (fun _ _ _ => Nat.zero_le _)
  rw [sum_union sep] at total
  have physical_sum : (∑ p : Fin 15, physical (initialPair p)) ≤
      ∑ b∈diagonal, max (physical b) (price b) := by
    unfold diagonal
    rw [sum_map]
    apply sum_le_sum
    intro p _
    exact le_max_left ..
  exact (add_le_add physical_sum (sum_le_sum (fun b _ => le_max_right (physical b) (price b)))).trans total

private theorem square_eq : ∀ k : Fin 4, dyadicSquareDebit (localHeight k) 193 scale=4 := by decide +kernel

theorem endpoint_margin_floor (k : Fin 4) :
    (1700000000:ℝ)*trim k ≤ physicalGrossLower k-physicalMarkUpper k+physicalPairLower k-(trim k:ℝ)*4-analyticChord k := by
  fin_cases k <;> norm_num [physicalGrossLower,growingGrossLower,grossReceipts,physicalMarkUpper,
    physicalPairLower,frozenPairLower_formula,paidInitialPair,initialPairPay,Fin.sum_univ_succ,analyticChord,localHeight,trim]

theorem endpoint_margin_positive (k : Fin 4) :
    0 < physicalGrossLower k-physicalMarkUpper k+physicalPairLower k-(trim k:ℝ)*4-analyticChord k := by
  have y : (0:ℝ)<trim k := by exact_mod_cast (show 0<trim k by unfold trim; omega)
  exact (mul_pos (by norm_num) y).trans_le (endpoint_margin_floor k)

/-- All physical ingredients and the strict numerical inequality are checked.
Only the bound from the analytic pricing functions to the parity chords is
left as an explicit hypothesis. -/
theorem of_analytic_chord_with_slack (power : ℤ→ℕ) (certified : ∀ m, PowerWord m 32 (power m))
    (slack : ℕ) (fit : slack ≤ 1699999999)
    (analytic : ∀ k : Fin 4, (trim k:ℝ)*((analyticMarkedFor power k:ℝ)-analyticCredit k) ≤
      analyticChord k+(slack:ℝ)*trim k)
    {n : ℕ} (lo : 2^1980 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^1984) : HoldsAt n := by
  refine of_margin_with power certified (fun k => ?_) lo hi
  have gross := physical_gross k
  have physical_mark := physical_mark_tail k
  have physical_pair := physical_pair_sum k
  have yp : (0:ℝ)<trim k := by exact_mod_cast (show 0<trim k by unfold trim; omega)
  have marks := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mark_split power k) : (_:ℝ) ≤ _) yp.le
  have refunds := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (credit_split k) : (_:ℝ) ≤ _) yp.le
  have research := analytic k
  have floor := endpoint_margin_floor k
  have enough : (slack:ℝ) ≤ 1699999999 := by exact_mod_cast fit
  have room := mul_le_mul_of_nonneg_right enough yp.le
  have goal : (0:ℝ) < (trim k:ℝ)*(marginFor power k:ℝ) := by
    unfold marginFor
    rw [square_eq k]
    simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast,Nat.cast_add,mul_add,mul_sub,Nat.cast_ofNat] at marks refunds research ⊢
    rw [Nat.cast_sum] at refunds
    linarith only [gross,physical_mark,physical_pair,marks,refunds,research,floor,room,yp]
  have realPos : (0:ℝ)<(marginFor power k:ℝ) := (mul_pos_iff_of_pos_left yp).mp goal
  exact_mod_cast realPos

#print axioms endpoint_margin_floor
#print axioms of_analytic_chord_with_slack

end
end OppermannP2.AdaptiveD9CompactBand1980Through1984
