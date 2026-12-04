import OppermannP2.HalfTerminalQuadraticHeadBlockDebit
import OppermannP2.HalfTerminalQuadraticStock64HeadChords

/-! Compute a grouped principal charge by integer arithmetic, with one directed division. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open Finset
open HeadAffineBounds (principal grouped_principal_le variationDebit variation_of_step centered_split)
open LegendreP2.Elementary (up)

set_option Elab.async false

def groupedMassNumerator (start last count : ℕ) (anchor step : ℤ) : ℤ :=
  let a : ℤ := start
  let b : ℤ := last
  let n : ℤ := count
  let U := 6*a^2*b^2-3*a^3+2*b^2
  let V := 6*a^2*b
  6*anchor*U*n+3*(step*U-anchor*V)*n*(n-1)-step*V*n*(n-1)*(2*n-1)

def groupedMassDenominator (start last : ℕ) : ℕ := 36*start^3*last^2

def groupedPrincipalCap (start last count : ℕ) (anchor step : ℤ) : ℕ :=
  (ceilDivInt (groupedMassNumerator start last count anchor step) (groupedMassDenominator start last)).toNat+
    (count-1)

private theorem mass_polynomial {start last count : ℕ} {anchor step : ℤ}
    (startPos : 0 < start) (lastPos : 0 < last) :
    let a : ℝ := start
    let b : ℝ := last
    let n : ℝ := count
    let U := 1/a-1/(2*b^2)+1/(3*a^3)
    let V := 1/(a*b)
    ((groupedMassNumerator start last count anchor step:ℤ):ℝ)/groupedMassDenominator start last =
      (anchor:ℝ)*U*n+((step:ℝ)*U-(anchor:ℝ)*V)*(n*(n-1)/2)-
        (step:ℝ)*V*(n*(n-1)*(2*n-1)/6) := by
  have a : (start:ℝ) ≠ 0 := by exact_mod_cast startPos.ne'
  have b : (last:ℝ) ≠ 0 := by exact_mod_cast lastPos.ne'
  dsimp [groupedMassNumerator,groupedMassDenominator]
  push_cast
  field_simp [a,b]
  ring

theorem grouped_principal_checked {start last count : ℕ} (price : ℕ → ℕ) {anchor step : ℤ}
    (startPos : 0 < start) (lastPos : 0 < last)
    (room : ∀ i ∈ range count, start+i ≤ last)
    (progression : ∀ i ∈ range count, (price i:ℤ)=anchor+step*(i:ℤ)) :
    (∑ i ∈ range count, principal (start+i) (price i)) ≤ groupedPrincipalCap start last count anchor step := by
  have bound := grouped_principal_le (start:=start) (last:=last) (count:=count) price startPos room
    (A:=(anchor:ℝ)) (d:=(step:ℝ)) (fun i hi => by exact_mod_cast progression i hi)
  dsimp only at bound
  rw [← mass_polynomial startPos lastPos] at bound
  let n := groupedMassNumerator start last count anchor step
  let d := groupedMassDenominator start last
  have pos : 0 < d := by unfold d groupedMassDenominator; positivity
  have quotient : Int.ceil ((n:ℝ)/d) ≤ ceilDivInt n d := by
    apply Int.ceil_le.mpr
    have positive : (0:ℝ)<d := by exact_mod_cast pos
    apply (div_le_iff₀ positive).mpr
    exact_mod_cast le_ceilDivInt_mul n pos
  have natural : ceilDivInt n d ≤ ((ceilDivInt n d).toNat:ℤ) := by omega
  have result := bound.trans (add_le_add_left (quotient.trans natural) ((count-1:ℕ):ℤ))
  unfold groupedPrincipalCap
  exact_mod_cast result

def groupedTicks (start count : ℕ) : ℕ :=
  min 66000000 (21100000+
    up (4*69315*(start+count-1)*centeredPrecision) (100*100000*128*2^((start+1)/256)))

private theorem grouped_ticks_bound {start count i : ℕ} (early : 5120 ≤ start) (live : i < count-1) :
    centeredUpperTicks (start+i+1) ≤ groupedTicks start count := by
  let a := start+1
  let b := start+count-1
  let k := start+i+1
  let den (s : ℕ) := 100*100000*128*2^(s/256)
  let num (s : ℕ) := 4*69315*s*centeredPrecision
  have earlier : a ≤ k := by dsimp only [a,k]; omega
  have later : k ≤ b := by dsimp only [b,k]; omega
  have denPos (s : ℕ) : 0 < den s := by unfold den; positivity
  have denOrder : den a ≤ den k :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right earlier))
  have quotient : up (num k) (den k) ≤ up (num b) (den a) := by
    apply (ceilDiv_le_iff_le_mul (denPos k)).mpr
    calc
      num k ≤ num b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ later)
      _ ≤ den a*up (num b) (den a) := (ceilDiv_le_iff_le_mul (denPos a)).mp le_rfl
      _ ≤ den k*up (num b) (den a) := Nat.mul_le_mul_right _ denOrder
  unfold centeredUpperTicks groupedTicks
  rw [ite_eq_right (by omega : ¬start+i+1<3584)]
  exact min_le_min le_rfl (Nat.add_le_add_left quotient _)

def groupedBlockCap (start count : ℕ) (anchor step : ℤ) (nextFee : ℕ) : ℕ :=
  let last := start+count-1
  let inner := up ((-step).toNat*groupedTicks start count) centeredPrecision+up step.toNat 44000
  let lastFee := (anchor+step*((count-1:ℕ):ℤ)).toNat
  groupedPrincipalCap start last count anchor step+(count-1)*inner+variationDebit last lastFee nextFee

theorem grouped_block_checked {start count : ℕ} (price : ℕ → ℕ) {anchor step : ℤ}
    (early : 5120 ≤ start) (nonempty : 0 < count)
    (progression : ∀ i ∈ range count, (price i:ℤ)=anchor+step*(i:ℤ)) :
    (∑ i ∈ range count, centeredFeeSharperLower (start+i) (price i) (price (i+1))) ≤
      groupedBlockCap start count anchor step (price count) := by
  simp only [centered_split,sum_add_distrib]
  have mass := grouped_principal_checked (start:=start) (last:=start+count-1) (count:=count) price (by omega) (by omega)
    (fun i hi => by have := mem_range.mp hi; omega) progression
  let inner := up ((-step).toNat*groupedTicks start count) centeredPrecision+up step.toNat 44000
  have values (i : ℕ) (hi : i ∈ range (count-1)) :
      variationDebit (start+i) (price i) (price (i+1)) ≤ inner := by
    have lt := mem_range.mp hi
    have difference : (price (i+1):ℤ)-(price i:ℤ)=step := by
      rw [progression _ (mem_range.mpr (by omega)),progression i (mem_range.mpr (by omega)),Nat.cast_add]
      ring
    have bound := variation_of_step difference (grouped_ticks_bound early lt)
    unfold centeredLowerDivisor at bound
    simpa only [inner,ite_eq_left (show 5120 ≤ start+i+1 by omega)] using bound
  have middle := sum_le_sum values
  simp only [sum_const,card_range,nsmul_eq_mul] at middle
  have tail : (anchor+step*((count-1:ℕ):ℤ)).toNat = price (count-1) := by
    rw [← progression _ (mem_range.mpr (by omega)),Int.toNat_natCast]
  have changes : (∑ i ∈ range count, variationDebit (start+i) (price i) (price (i+1))) ≤
      (count-1)*inner+variationDebit (start+count-1) (price (count-1)) (price count) := by
    have split : (∑ i ∈ range count, variationDebit (start+i) (price i) (price (i+1))) =
        (∑ i ∈ range (count-1), variationDebit (start+i) (price i) (price (i+1)))+
          variationDebit (start+(count-1)) (price (count-1)) (price ((count-1)+1)) := by
      let term := fun i => variationDebit (start+i) (price i) (price (i+1))
      exact (congrArg (fun n => ∑ i ∈ range n, term i)
        (show count=(count-1)+1 by omega)).trans (Finset.sum_range_succ term (count-1))
    rw [split,show start+(count-1)=start+count-1 by omega,show (count-1)+1=count by omega]
    exact Nat.add_le_add_right middle _
  unfold groupedBlockCap
  rw [tail]
  simpa only [inner,Nat.add_assoc] using Nat.add_le_add mass changes

#print axioms grouped_principal_checked
#print axioms grouped_block_checked

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
