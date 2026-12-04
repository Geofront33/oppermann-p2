module

public import LegendreP2.DyadicProfileDensity
public import LegendreP2.RosserGroupError

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.PriceWords
open Finset Real Rosser Rosser.Groups BlockSieve
noncomputable section

def squarefreeWord (r : ℕ) := rational (DyadicAxisDensity.squarefreePPM r) 1000000

def supportWord (profile : ℕ→ℕ→ℕ) (q j r : ℕ) :=
  if q-r≤15 then min (squarefreeWord r) (profile (q-r) j) else squarefreeWord r

private theorem free_density (mask : ℕ→ℕ→Bool) (z j r : ℕ) :
    ∑d∈modulusBox (DyadicRosserSchedule.schedule mask z) j r,|modulusSign d|≤val (squarefreeWord r)*(2:ℝ)^r := by
  apply (squarefree_box_abs (DyadicRosserSchedule.ord mask z) (DyadicRosserSchedule.nd mask z)
    (fun _ h=>DyadicRosserSchedule.pr h) (fun _ h=>DyadicRosserSchedule.below h)
    (fun _ h=>DyadicRosserSchedule.scored h) j r).trans
  exact mul_le_mul_of_nonneg_right (val_rational _ (by decide : 0<1000000)) (by positivity)

theorem supportWord_sound (mask : ℕ→ℕ→Bool) (z j r q : ℕ) (live : r<q-2) (top : j≤4*q)
    (profile : ℕ→ℕ→ℕ)
    (row : ∀s,3≤s→s≤15→support CompletePrimes.score (profileSeed s) (DyadicRosserSchedule.schedule mask z) true j≤
      val (profile s j)) :
    ∑d∈modulusBox (DyadicRosserSchedule.schedule mask z) j r,|modulusSign d|≤
      val (supportWord profile q j r)*(2:ℝ)^r := by
  have b:=free_density mask z j r
  unfold supportWord
  split_ifs with h
  · have l:=density_from_profile mask z j r (q-r) (by omega) (by simpa only [Nat.sub_add_cancel (by omega : r≤q)] using top)
      (row (q-r) (by omega) h)
    by_cases pick : squarefreeWord r≤profile (q-r) j
    · rwa [min_eq_left pick]
    · rwa [min_eq_right (le_of_not_ge pick)]
  · exact b

theorem modelWord_sound (mask : ℕ→ℕ→Bool) {z j err : ℕ} (hz : 4<z)
    (row : error (density (fun s=>(s.prime:ℝ)⁻¹) (DyadicRosserSchedule.schedule mask z))
      (read (model (DyadicRosserSchedule.schedule mask z))) true j≤val err) :
    (evaluate (fun s=>(s.prime:ℝ)⁻¹) (DyadicRosserSchedule.schedule mask z)).upper j≤
      V (prefixPrimes z)*val (S+err) := by
  rw [DyadicRosserSchedule.true_density mask hz] at row
  have positive:=V_pos (B:=prefixPrimes z) (fun p hp=>(mem_prefix.mp hp).1)
  change (1*((evaluate _ _).upper j-V (prefixPrimes z)))/V (prefixPrimes z)≤val err at row
  have b:=(div_le_iff₀ positive).mp row
  rw [val_add,show val S=1 by unfold val;exact div_self (by norm_num [S])]
  linarith only [b]

end
end LegendreP2.DyadicBlockMachine.PriceWords
