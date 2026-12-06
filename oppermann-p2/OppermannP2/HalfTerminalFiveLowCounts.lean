import OppermannP2.HalfTerminalFiveEarlyCounts

/-! The narrow wheel count and the lower-cutoff cube cofactors. -/

namespace OppermannP2.HalfTerminalFive

open Finset LegendreP2 LegendreP2.PrimeSquareDensity
open SievePointwise (halfSupport mem_halfSupport)
open private cell Bound bounded prefix_sum cell_prime from LegendreP2.PrimeSquareDensity.Wheel

def lowWheelCount (z T : ℕ) : ℕ := 192*(T-z)+9*1001

theorem low_wheel_prime_count {z : ℕ} (large : 13 < z) (T : ℕ) :
    ((smallPrimes z T).card:ℝ) ≤ (lowWheelCount z T:ℝ)/1001 := by
  let S := smallPrimes (z:ℝ) T
  have look (p : ℕ) (hp : p ∈ S) : z≤p ∧ p≤T ∧ p.Prime := by
    obtain ⟨bounds,pp,above⟩ := mem_filter.mp hp
    exact ⟨by exact_mod_cast above, (mem_Icc.mp bounds).2, pp⟩
  by_cases order : z ≤ T
  · have room : z ≤ T+1 := by omega
    have subset : S ⊆ Ico z (T+1) := fun p pm =>
      mem_Ico.mpr ⟨(look p pm).1, Nat.lt_succ_of_le (look p pm).2.1⟩
    have unit : ∀ p ∈ S, cell p=1 := fun p pm =>
      cell_prime (look p pm).2.2 (large.trans_le (look p pm).1)
    have count : S.card ≤ ∑ p ∈ Ico z (T+1),cell p := calc
      _ = ∑ p ∈ S,cell p := by simp [sum_congr rfl unit]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => Nat.zero_le _)
    have total := sum_range_add_sum_Ico cell room
    rw [prefix_sum,prefix_sum] at total
    have left := (show Bound z _ from bounded z).2
    have right := (show Bound (T+1) _ from bounded (T+1)).1
    have integers : S.card*1001 ≤ lowWheelCount z T := by unfold lowWheelCount; omega
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<1001)).mpr
    exact_mod_cast integers
  · have empty : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun p pm =>
      order ((look p pm).1.trans (look p pm).2.1))
    change (S.card:ℝ) ≤ _
    rw [empty,card_empty,Nat.cast_zero]
    positivity

noncomputable def lowCubeCofactors (z T : ℕ) : Finset ℕ := insert 1 (smallPrimes z T)

theorem low_cube_cofactor_count {z : ℕ} (large : 13 < z) (T : ℕ) :
    ((lowCubeCofactors z T).card:ℝ) ≤ ((lowWheelCount z T+1001):ℕ)/1001 := by
  have bounded := low_wheel_prime_count large T
  have one := (show ((lowCubeCofactors z T).card:ℝ) ≤ (smallPrimes z T).card+1 by
    exact_mod_cast (card_insert_le 1 (smallPrimes (z:ℝ) T)))
  push_cast
  linarith only [bounded,one]

theorem low_cube_cofactor_mem {n A z T m q : ℕ} (fit : T < z^2)
    (support : m ∈ halfSupport n A z) (pos : 0 < q) (leT : q ≤ T) (divides : q∣m) :
    q ∈ lowCubeCofactors z T := by
  classical
  unfold lowCubeCofactors
  by_cases one : q = 1
  · exact mem_insert.mpr (Or.inl one)
  · have qp : q.Prime := by
      by_contra comp
      have factor := Nat.minFac_prime one
      have geZ : z ≤ q.minFac := by
        exact_mod_cast (mem_halfSupport.mp support).2 _ factor ((Nat.minFac_dvd q).trans divides)
      have lower := Nat.pow_le_pow_left geZ 2
      have upper := Nat.minFac_sq_le_self pos comp
      exact (not_le_of_gt (leT.trans_lt fit)) (lower.trans upper)
    have rough : (z:ℝ) ≤ q := (mem_halfSupport.mp support).2 _ qp divides
    exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,leT⟩,qp,rough⟩))

#print axioms low_wheel_prime_count
#print axioms low_cube_cofactor_count
#print axioms low_cube_cofactor_mem

end OppermannP2.HalfTerminalFive
