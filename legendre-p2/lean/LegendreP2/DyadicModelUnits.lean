module

public import LegendreP2.RosserPacket
public import LegendreP2.DyadicProfileReadout
public import LegendreP2.Grid

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.PriceWords
open Rosser Rosser.Groups Finset Real TentFourier
noncomputable section

def seedWord (s j : ℕ) :=
  if 4*s<j then 0 else if j+4≤4*s then 2*S else Grid.upper (128*(s:ℤ)-32*j)

theorem seedWord_sound (s j : ℕ) : profileSeed s j/32≤frac (seedWord s j) := by
  have major : profileSeed s j≤val (seedWord s j) := by
    unfold profileSeed seedWord
    by_cases h : 4*s<j
    · simp [h,not_le.mpr h,val]
    rw [if_pos (le_of_not_gt h),if_neg h]
    split_ifs with small
    · exact (min_le_left ..).trans_eq (by norm_num [val,S])
    · have eq : (((128*(s:ℤ)-32*j:ℤ):ℝ)/128)=(s:ℝ)-j/4 := by push_cast;ring
      exact (min_le_right ..).trans ((congrArg pow2 eq).symm.le.trans (val_power _))
  unfold frac val S Q at *;linarith only [major]

theorem support_scalar (t : ℝ) (score : ℕ→ℕ) (f : ℕ→ℝ) (ss : List SieveStep) (b : Bool) (j : ℕ) :
    support score (fun k=>t*f k) ss b j=t*support score f ss b j := by
  unfold support
  induction monomials ss b j with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,mul_add,monomialMass]
    ring

theorem profile_to_word (s j m : ℕ) (ss : List SieveStep)
    (h : support CompletePrimes.score (fun k=>profileSeed s k/32) ss true j≤frac m) :
    support CompletePrimes.score (profileSeed s) ss true j≤val m := by
  have eq := support_scalar (1/32) CompletePrimes.score (profileSeed s) ss true j
  simp_rw [one_div,inv_mul_eq_div] at eq
  rw [eq] at h
  unfold frac Q val S at *;linarith only [h]

theorem error_to_word (u : ℕ) : frac u≤val (Elementary.up u 32) := by
  have h:=coeff_up u 32 (by decide)
  norm_num [frac,val,Q,S] at h ⊢
  linarith only [h]

end
end LegendreP2.DyadicBlockMachine.PriceWords
