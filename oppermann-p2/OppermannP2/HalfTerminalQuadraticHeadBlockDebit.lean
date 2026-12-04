import OppermannP2.HalfTerminalQuadraticHeadAffineBounds
import OppermannP2.HalfTerminalQuadraticCenteredLower

/-! Connect the grouped affine bound to the integer principal and variation used by the Abel ledger. -/

namespace OppermannP2.HalfTerminalQuadratic.HeadAffineBounds

open Finset
open LegendreP2.Elementary (up)
open LegendreP2.FiniteTriangle (up_real)

set_option Elab.async false

private theorem up_eq_ceil (a : ℕ) {b : ℕ} (pos : 0 < b) :
    (up a b:ℤ) = Int.ceil ((a:ℝ)/b) := by
  have eq : up a b = Nat.ceil ((a:ℝ)/b) := by
    apply le_antisymm
    · apply (ceilDiv_le_iff_le_mul pos).mpr
      rw [Nat.mul_comm]
      exact_mod_cast (div_le_iff₀ (show (0:ℝ) < b by exact_mod_cast pos)).mp (Nat.le_ceil ((a:ℝ)/b))
    · exact Nat.ceil_le.mpr (up_real a b pos)
  rw [eq,Int.natCast_ceil_eq_ceil (by positivity)]

def principal (k price : ℕ) : ℕ := up (price*incNumerator k) (incDenominator k)

theorem principal_eq_ceil {k : ℕ} (positive : 0 < k) (price : ℕ) :
    (principal k price:ℤ) = Int.ceil ((price:ℝ)*kernel k) := by
  have fits : 3*k ≤ 6*k*k := calc
    _ ≤ (6*k)*1 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ positive
  unfold principal
  rw [up_eq_ceil _ (by unfold incDenominator; positivity),kernel_eq _ (by exact_mod_cast positive)]
  unfold incNumerator incDenominator
  push_cast [Nat.cast_sub fits]
  simp only [mul_div_assoc,pow_two,mul_assoc]

theorem grouped_principal_le {start last count : ℕ} (price : ℕ → ℕ) {A d : ℝ}
    (positive : 0 < start) (room : ∀ i ∈ range count, start+i ≤ last)
    (progression : ∀ i ∈ range count, (price i:ℝ)=A+d*(i:ℝ)) :
    let a : ℝ := start
    let b : ℝ := last
    let U : ℝ := 1/a-1/(2*b^2)+1/(3*a^3)
    let V : ℝ := 1/(a*b)
    ((∑ i ∈ range count, principal (start+i) (price i):ℕ):ℤ) ≤
      Int.ceil (A*U*count+(d*U-A*V)*((count:ℝ)*((count:ℝ)-1)/2)-
        d*V*((count:ℝ)*((count:ℝ)-1)*(2*(count:ℝ)-1)/6))+((count-1:ℕ):ℤ) := by
  dsimp only
  rw [Nat.cast_sum]
  have terms : (∑ i ∈ range count, (principal (start+i) (price i):ℤ)) =
      ∑ i ∈ range count, Int.ceil ((A+d*(i:ℝ))*kernel ((start:ℝ)+(i:ℝ))) := by
    apply sum_congr rfl
    intro i hi
    rw [principal_eq_ceil (by omega),progression i hi,Nat.cast_add]
  rw [terms]
  exact rounded_block_mass_le count (by exact_mod_cast positive)
    (fun i hi => by exact_mod_cast room i hi) (fun i hi => by rw [←progression i hi]; positivity)

def variationDebit (k current following : ℕ) : ℕ :=
  up ((current-following)*centeredUpperTicks (k+1)) centeredPrecision+
  up (following-current) (centeredLowerDivisor (k+1))

theorem centered_split (k current following : ℕ) :
    centeredFeeSharperLower k current following = principal k current+variationDebit k current following := by
  unfold centeredFeeSharperLower centeredFeeWithLower principal variationDebit
  omega

theorem variation_of_step {k current following ticks : ℕ} {step : ℤ}
    (difference : (following:ℤ)-(current:ℤ)=step) (cap : centeredUpperTicks (k+1) ≤ ticks) :
    variationDebit k current following ≤
      up ((-step).toNat*ticks) centeredPrecision+up step.toNat (centeredLowerDivisor (k+1)) := by
  have rise : following-current = step.toNat := by omega
  have fall : current-following = (-step).toNat := by omega
  rw [variationDebit,rise,fall]
  apply Nat.add_le_add_right
  unfold up
  apply Nat.div_le_div_right
  have h := Nat.mul_le_mul_left (-step).toNat cap
  omega

private theorem up_zero (d : ℕ) : up 0 d = 0 := by
  unfold up
  cases d with
  | zero => decide
  | succ d => apply Nat.div_eq_of_lt; omega

theorem sum_falling_deltas (fee : ℕ → ℕ) (decreasing : Antitone fee) (first count : ℕ) :
    (∑ j ∈ range count, (fee (first+j)-fee (first+j+1))) = fee first-fee (first+count) := by
  induction count with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    have left := decreasing (show first ≤ first+n by omega)
    have right := decreasing (show first+n ≤ first+n+1 by omega)
    rw [show first+(n+1)=first+n+1 by omega]
    omega

theorem antitone_variation_le (fee : ℕ → ℕ) (decreasing : Antitone fee) (first count cap : ℕ)
    (ticks : ∀ j ∈ range count, centeredUpperTicks (first+j+1) ≤ cap) :
    (∑ j ∈ range count, variationDebit (first+j) (fee (first+j)) (fee (first+j+1))) ≤
      up ((fee first-fee (first+count))*cap) centeredPrecision+(count-1) := by
  let delta := fun j => fee (first+j)-fee (first+j+1)
  have point (j : ℕ) (hj : j ∈ range count) :
      variationDebit (first+j) (fee (first+j)) (fee (first+j+1)) ≤
        up (delta j*cap) centeredPrecision := by
    unfold variationDebit
    rw [Nat.sub_eq_zero_of_le (decreasing (show first+j≤first+j+1 by omega)),up_zero,Nat.add_zero]
    unfold up delta
    apply Nat.div_le_div_right
    have mul := Nat.mul_le_mul_left (fee (first+j)-fee (first+j+1)) (ticks j hj)
    omega
  apply (Finset.sum_le_sum point).trans
  let r := fun j => ((delta j*cap:ℕ):ℝ)/centeredPrecision
  have total : (∑ j ∈ range count, r j) =
      (((fee first-fee (first+count))*cap:ℕ):ℝ)/centeredPrecision := by
    simp only [r,Nat.cast_mul,mul_div_assoc,←Finset.sum_mul,←Nat.cast_sum]
    rw [sum_falling_deltas fee decreasing]
  have bound := sum_ceil_le count r
  simp only [r,← up_eq_ceil _ (show 0 < centeredPrecision by decide),←Nat.cast_sum] at bound
  rw [total] at bound
  rw [←up_eq_ceil _ (show 0 < centeredPrecision by decide)] at bound
  exact_mod_cast (by exact bound :
    ((∑ j ∈ range count, up (delta j*cap) centeredPrecision:ℕ):ℤ) ≤
      (up ((fee first-fee (first+count))*cap) centeredPrecision:ℤ)+(count-1:ℕ))

#print axioms grouped_principal_le
#print axioms variation_of_step
#print axioms antitone_variation_le

end OppermannP2.HalfTerminalQuadratic.HeadAffineBounds
