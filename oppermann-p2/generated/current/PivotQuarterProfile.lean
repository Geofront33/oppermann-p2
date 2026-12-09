import PivotSmoothCount
import SmoothPrimeTail
import OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
import Batteries.Tactic.OpenPrivate

/-! A single 13-entry envelope for `log M / log T`. For the upper positive
ray, the terminal smoothness scale always exceeds `2^19`. -/

namespace OppermannP2.PivotQuarterProfile

open Finset Real SmoothReciprocalEnergy PivotSmoothCount
open PrefixCrossedMomentsAudit (dyad)
open private dyad_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open scoped Classical

private def words : Array ℕ := #[10000000,5380000,5014440,5000549,5000021,
  4199945,3296430,2579859,1954783,1389233,959083,652085,431242]

def profile (k : ℕ) : ℚ := (words[min k 12]! : ℚ)/10000000

private def step (k : ℕ) : ℚ :=
  ((∑ i∈range 4,profile (k-4+i))/4+0.0281*profile (k-4))/((k:ℚ)/4)

private def rowValid (k : ℕ) : Bool :=
  decide (profile (k+1) ≤ profile k ∧
    (k ≤ 4 → min 1 (1/2+(0.038:ℚ)^k) ≤ profile k) ∧
    (4 < k → min (profile (k-1)) (step k) ≤ profile k))

private theorem table : (List.range 13).all rowValid = true := by decide +kernel

private theorem verified_row {k : ℕ} (small : k < 13) : profile (k+1) ≤ profile k ∧
    (k ≤ 4 → min 1 (1/2+(0.038:ℚ)^k) ≤ profile k) ∧
    (4 < k → min (profile (k-1)) (step k) ≤ profile k) :=
  of_decide_eq_true (List.all_eq_true.mp table k (List.mem_range.mpr small))

private theorem flat {k : ℕ} (large : 12 ≤ k) : profile k = profile 12 := by
  simp only [profile,min_eq_right large,min_self]

private theorem min_cast (a b : ℚ) : ((min a b:ℚ):ℝ) = min (a:ℝ) (b:ℝ) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (Rat.cast_le.mpr h)]
  · rw [min_eq_right h,min_eq_right (Rat.cast_le.mpr h)]

theorem profile_antitone : Antitone profile := by
  apply antitone_nat_of_succ_le
  intro k
  by_cases small : k < 13
  · exact (verified_row small).1
  · rw [flat (by omega : 12 ≤ k+1),flat (by omega : 12 ≤ k)]

private theorem base {T : ℝ} (lo : (2:ℝ)^19 ≤ T) (k : ℕ) :
    exp (-((k:ℝ)/4*log T)) ≤ (0.038:ℝ)^k := by
  have logT : (19:ℝ)*log 2 ≤ log T := by
    simpa only [log_pow,Nat.cast_ofNat] using log_le_log (by positivity) lo
  have wedge := mul_le_mul_of_nonneg_left logT (by positivity : 0 ≤ (k:ℝ)/4)
  have anchored : exp (-((k:ℝ)/4*log T)) ≤ exp ((k:ℝ)*(-4.75*log 2)) := by
    apply exp_le_exp.mpr
    nlinarith only [wedge]
  rw [exp_nat_mul] at anchored
  have q : exp (-4.75*log 2) ≤ 0.038 := by
    have d := dyad_bound (x := -4.75) (-4.75) 0.038 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa only [dyad,rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_comm,
      show ((0.038:ℚ):ℝ) = 0.038 by norm_num] using d
  exact anchored.trans (pow_le_pow_left₀ (exp_pos _).le q k)

theorem box_count {P : Finset ℕ} {T : ℝ} (lo : (2:ℝ)^19 ≤ T)
    (primes : ∀ p ∈ P,p.Prime ∧ Odd p ∧ (p:ℝ) ≤ T) (k : ℕ) :
    BoxCount P T 4 k (profile k:ℝ) := by
  have tp : 1 < T := (by norm_num : (1:ℝ)<2^19).trans_le lo
  have large : 19*log (2:ℝ) ≤ log T := by
    simpa only [log_pow,Nat.cast_ofNat] using log_le_log (by positivity) lo
  have eps : (0.37:ℝ)/log T ≤ 0.0281 := by
    apply (div_le_iff₀ (log_pos tp)).mpr
    linarith only [large,Real.log_two_gt_d9]
  have tail : PrimeTailBound P T 0.0281 := fun u hu =>
    (SmoothPrimeTail.prime_tail_bound tp P primes u hu).trans (add_le_add_right eps _)
  intro M A mp lower support
  refine box_count_profile (bins := 4) tp (by decide) (fun p hp => ⟨(primes p hp).1,(primes p hp).2.2⟩)
    tail (fun j => (profile j:ℝ)) (fun j => by unfold profile; positivity)
    (fun _ _ h => Rat.cast_le.mpr (profile_antitone h)) ?_ ?_ k (M := M) (A := A) mp lower support
  · intro j small
    have r := (verified_row (show j < 13 by omega)).2.1 small
    have cast := (Rat.cast_le (K := ℝ)).mpr r
    rw [min_cast] at cast
    push_cast at cast
    have cap : min 1 (1/2+(0.038:ℝ)^j) ≤ (profile j:ℝ) := by simpa using cast
    exact (min_le_min le_rfl (add_le_add_right (base lo j) _)).trans cap
  · intro j big
    by_cases small : j < 13
    · have r := (verified_row small).2.2 big
      unfold step at r
      have cast := (Rat.cast_le (K := ℝ)).mpr r
      rw [min_cast] at cast
      push_cast at cast
      simpa using cast
    · rw [flat (by omega : 12 ≤ j),flat (by omega : 12 ≤ j-1)]
      exact min_le_left _ _

#print axioms box_count

end OppermannP2.PivotQuarterProfile
