module

public import LegendreP2.DyadicModelUnits
public import LegendreP2.RosserModelBankInputs

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.PriceWords
open Rosser Rosser.Groups Real TentFourier

/-- Interprets the packed initial density profile at every physical sieve level. -/
theorem seedValue_sound (s j : ℕ) : profileSeed s j/32≤frac (ModelBank.seedValue s j) := by
  have major : profileSeed s j≤val (ModelBank.seedValue s j) := by
    unfold ModelBank.seedValue profileSeed
    by_cases z : 4*s<j
    · simp [z,not_le.mpr z,val]
    have le : j≤4*s:=le_of_not_gt z
    rw [if_neg z,if_pos le]
    have offset : (((32*((4*s-j:ℕ):ℤ):ℤ):ℝ)/128)=(s:ℝ)-j/4 := by
      push_cast [Nat.cast_sub le]
      ring
    have p:=val_power (32*((4*s-j:ℕ):ℤ))
    rw [offset] at p
    have two : (2:ℝ)≤val (2*Grid.Q) := by norm_num [Grid.Q,val,S]
    rcases le_total (2*Grid.Q) (Grid.upper (32*((4*s-j:ℕ):ℤ))) with h|h
    · rw [min_eq_left h];exact (min_le_left ..).trans two
    · rw [min_eq_right h];exact (min_le_right ..).trans p
  unfold frac val S Q at *;linarith only [major]

theorem packedSeed_sound {s j : ℕ} (lo : 3≤s) (hj : j<ModelBank.length) (b : Bool) :
    profileSeed s j/32≤frac ((ModelBank.seed (s-2)).cell ModelBank.length b j) := by
  rw [ModelBank.seed_profile (by omega : 0<s-2) hj,show s-2+2=s by omega]
  exact seedValue_sound s j

end LegendreP2.DyadicBlockMachine.PriceWords
