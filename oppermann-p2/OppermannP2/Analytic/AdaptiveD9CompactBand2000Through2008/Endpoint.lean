import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.Transfer
import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.PhysicalGross
import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.PhysicalMark
import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.PhysicalPair
import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.TightPowers
import OppermannP2.Analytic.AdaptiveD9ExactPower

/-! The eight-height certificate with the fixed analytic endpoint condition.
The physical ledger and the final numerical margin are checked separately. -/

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

open Finset HalfTable AdaptiveD9CompactPhysical
open SievePointwise (dyadicSquareDebit)
open AdaptiveD9CompactPairBanks (bandPrice)
open BrunBudget (PowerWord preciseRegistryWord preciseRegistryWord_sound registryWord registryWord_sound)
open BrunBudget.RegistryCompact2000Through2008 (entries lookup checked checked_tight)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

def analyticMarkedFor (power : ℤ→ℕ) (k : Fin 8) : ℕ := ∑ i∈Icc 48 222, markedFor power k i

def analyticMarked : Fin 8 → ℕ := analyticMarkedFor (registryWord entries lookup)

def offDiagonal : Finset (ℕ×ℕ) := boxKeys.toFinset.filter (fun b => b.1 ≠ b.2)

def analyticCredit (k : Fin 8) : ℕ :=
  ∑ b∈offDiagonal, bandPrice 194 (localHeight k) (localHeight k+1) (trim k) choices b

/-- Cleared analytic net costs for the two parity chords. The first endpoint
includes the full cost of using the last endpoint's fixed signed slices. -/
def analyticChord (k : Fin 8) : ℝ :=
  let r := (((trim k):ℝ)-979)/3
  if localHeight k%2=0 then (1-r)*7968257952220533+r*7987181659104782
  else (1-r)*7960635088951523+r*7982160925990010

private theorem mark_split (power : ℤ→ℕ) (k : Fin 8) :
    (∑ i∈Icc 48 ((trim k-1)/4), min (markedFor power k i) (FineD9.markedBitWords (tables k 194) 0 194 (trim k) i)) ≤
      analyticMarkedFor power k+∑ i∈Icc 223 ((trim k-1)/4), FineD9.markedBitWords (tables k 194) 0 194 (trim k) i := by
  have fit := k.isLt
  have lo : 222 ≤ (trim k-1)/4 := by unfold trim; omega
  have part : Icc 48 ((trim k-1)/4)=Icc 48 222 ∪ Icc 223 ((trim k-1)/4) := by
    ext i
    simp only [mem_union,mem_Icc]
    omega
  have sep : Disjoint (Icc 48 222) (Icc 223 ((trim k-1)/4)) := by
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

private theorem credit_split (k : Fin 8) :
    (∑ p : Fin 15, boxWord (tables k) (K k) 194 (localHeight k+1) (trim k) (initialPair p))+
      analyticCredit k ≤ credit k := by
  let price := bandPrice 194 (localHeight k) (localHeight k+1) (trim k) choices
  let physical := boxWord (tables k) (K k) 194 (localHeight k+1) (trim k)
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

private theorem square_eq : ∀ k : Fin 8, dyadicSquareDebit (localHeight k) 194 scale=4 := by decide +kernel

theorem endpoint_margin_floor (k : Fin 8) :
    (59769161:ℝ)*trim k ≤ physicalGrossLower k-physicalMarkUpper k+physicalPairLower k-(trim k:ℝ)*4-analyticChord k := by
  rw [physicalPairLower_formula]
  fin_cases k <;> norm_num [physicalGrossLower,frozenRough,physicalMarkUpper,analyticChord,localHeight,trim]

theorem endpoint_margin_positive (k : Fin 8) :
    0 < physicalGrossLower k-physicalMarkUpper k+physicalPairLower k-(trim k:ℝ)*4-analyticChord k := by
  have y : (0:ℝ)<trim k := by exact_mod_cast (show 0<trim k by unfold trim; omega)
  exact (mul_pos (by norm_num) y).trans_le (endpoint_margin_floor k)

/-- All physical ingredients and the strict numerical inequality are checked.
Only the bound from the analytic pricing functions to the parity chords is
left as an explicit hypothesis. -/
theorem of_analytic_chord_with_slack (power : ℤ→ℕ) (certified : ∀ m, PowerWord m 32 (power m))
    (slack : ℕ) (fit : slack ≤ 59769160)
    (analytic : ∀ k : Fin 8, (trim k:ℝ)*((analyticMarkedFor power k:ℝ)-analyticCredit k) ≤
      analyticChord k+(slack:ℝ)*trim k)
    {n : ℕ} (lo : 2^2000 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^2008) : HoldsAt n := by
  refine of_margin_with power certified (fun k => ?_) lo hi
  have gross := physical_gross k
  have physical_mark := physical_mark_tail k
  have physical_pair := physical_pair_sum k
  have yp : (0:ℝ)<trim k := by exact_mod_cast (show 0<trim k by unfold trim; omega)
  have marks := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mark_split power k) : (_:ℝ) ≤ _) yp.le
  have refunds := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (credit_split k) : (_:ℝ) ≤ _) yp.le
  have research := analytic k
  have floor := endpoint_margin_floor k
  have enough : (slack:ℝ) ≤ 59769160 := by exact_mod_cast fit
  have room := mul_le_mul_of_nonneg_right enough yp.le
  have goal : (0:ℝ) < (trim k:ℝ)*(marginFor power k:ℝ) := by
    unfold marginFor
    rw [square_eq k]
    simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast,Nat.cast_add,mul_add,mul_sub,Nat.cast_ofNat] at marks refunds research ⊢
    rw [Nat.cast_sum] at refunds
    linarith only [gross,physical_mark,physical_pair,marks,refunds,research,floor,room,yp]
  have realPos : (0:ℝ)<(marginFor power k:ℝ) := (mul_pos_iff_of_pos_left yp).mp goal
  exact_mod_cast realPos

theorem of_analytic_chord_with (power : ℤ→ℕ) (certified : ∀ m, PowerWord m 32 (power m))
    (analytic : ∀ k : Fin 8, (trim k:ℝ)*((analyticMarkedFor power k:ℝ)-analyticCredit k) ≤ analyticChord k)
    {n : ℕ} (lo : 2^2000 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^2008) : HoldsAt n :=
  of_analytic_chord_with_slack power certified 0 (by decide)
    (fun k => by simpa only [Nat.cast_zero,zero_mul,add_zero] using analytic k) lo hi

theorem of_analytic_chord
    (analytic : ∀ k : Fin 8, (trim k:ℝ)*((analyticMarked k:ℝ)-analyticCredit k) ≤ analyticChord k)
    {n : ℕ} (lo : 2^2000 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^2008) : HoldsAt n :=
  of_analytic_chord_with _ (registryWord_sound checked lookup) analytic lo hi

def precisePower : ℤ→ℕ := preciseRegistryWord entries lookup

theorem of_precise_chord
    (analytic : ∀ k : Fin 8, (trim k:ℝ)*((analyticMarkedFor precisePower k:ℝ)-analyticCredit k) ≤ analyticChord k)
    {n : ℕ} (lo : 2^2000 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^2008) : HoldsAt n :=
  of_analytic_chord_with precisePower (preciseRegistryWord_sound checked_tight lookup) analytic lo hi

#print axioms endpoint_margin_floor
#print axioms endpoint_margin_positive
#print axioms of_analytic_chord
#print axioms of_analytic_chord_with_slack
#print axioms of_precise_chord

end
end OppermannP2.AdaptiveD9CompactBand2000Through2008
