import PivotQuarterProfile

/-! Uniform 32-point smooth-suffix profile for the 1000 ray. All
97 words satisfy the same checked recurrence. -/

namespace OppermannP2.PivotMesh321000

open Finset Real SmoothReciprocalEnergy PivotSmoothCount
open PrefixCrossedMomentsAudit (dyad)
open private dyad_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open scoped Classical

private def words : Array ℕ := #[
  10000000000,10000000000,9665299809,8186539729,7176502231,6486616319,6015403545,5693551083,
  5473716197,5323562374,5221002808,5150951548,5103104436,5070423423,5048101311,5032854639,
  5022440704,5015327674,5010469261,5007150820,5004884225,5003336072,5002278637,5001556378,
  5001063053,5000726097,5000495946,5000338746,5000231374,5000158036,5000107943,5000073729,
  5000050359,5000050359,5000050359,5000050359,4828662669,4616606509,4433870809,4271620023,
  4123947172,3986887429,3857765938,3734766130,3616643629,3502536444,3391838871,3284117613,
  3179055905,3076416225,2976015364,2877707717,2781374050,2686913921,2594240544,2503277278,
  2413955221,2326211535,2239988269,2155231514,2071890798,1989918625,1909270131,1829902811,
  1751776305,1674852453,1599094114,1524466497,1448490138,1375526719,1307041541,1242374711,
  1181056025,1122741342,1067170969,1014142374,963492228,915084546,868802814,824544728,
  782218649,741741194,703035569,666030402,630658910,596858283,564569225,533735595,
  504304121,476224169,449447543,423928314,399622676,376488808,354486757,333578327,
  313726980]

def profile (j : ℕ) : ℚ := (words[min j 96]! : ℚ)/10000000000

private def step (j : ℕ) : ℚ :=
  ((∑ i∈range 32,profile (j-32+i))/32+0.03033*profile (j-32))/((j:ℚ)/32)

private def rowValid (j : ℕ) : Bool :=
  decide (profile (j+1) ≤ profile j ∧
    (j ≤ 32 → min 1 (1/2+(0.68303:ℚ)^j) ≤ profile j) ∧
    (32 < j → min (profile (j-1)) (step j) ≤ profile j))

set_option maxHeartbeats 600000 in
private theorem table : (List.range 97).all rowValid = true := by decide +kernel

private theorem verified_row {j : ℕ} (small : j < 97) : profile (j+1) ≤ profile j ∧
    (j ≤ 32 → min 1 (1/2+(0.68303:ℚ)^j) ≤ profile j) ∧
    (32 < j → min (profile (j-1)) (step j) ≤ profile j) :=
  of_decide_eq_true (List.all_eq_true.mp table j (List.mem_range.mpr small))

private theorem flat {j : ℕ} (large : 96 ≤ j) : profile j = profile 96 := by
  simp only [profile,min_eq_right large,min_self]

private theorem min_cast (a b : ℚ) : ((min a b:ℚ):ℝ) = min (a:ℝ) (b:ℝ) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (Rat.cast_le.mpr h)]
  · rw [min_eq_right h,min_eq_right (Rat.cast_le.mpr h)]

theorem antitone_profile : Antitone profile := by
  apply antitone_nat_of_succ_le
  intro j
  by_cases small : j < 97
  · exact (verified_row small).1
  · rw [flat (by omega : 96 ≤ j+1),flat (by omega : 96 ≤ j)]

theorem profile_nonneg (j : ℕ) : 0 ≤ (profile j:ℝ) := by unfold profile; positivity

private theorem exponential_base {T : ℝ} (lo : 17.6*log 2 ≤ log T) (j : ℕ) :
    exp (-((j:ℝ)/32*log T)) ≤ (0.68303:ℝ)^j := by
  have wedge := mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ (j:ℝ)/32)
  have anchored : exp (-((j:ℝ)/32*log T)) ≤ exp ((j:ℝ)*(-(17.6/32)*log 2)) := by
    apply exp_le_exp.mpr
    nlinarith only [wedge]
  rw [exp_nat_mul] at anchored
  have q : exp (-(17.6/32)*log 2) ≤ 0.68303 := by
    have d := dyad_bound (x := -(17.6/32)) (-(17.6/32)) 0.68303 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa only [dyad,rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_comm,
      show ((0.68303:ℚ):ℝ) = 0.68303 by norm_num] using d
  exact anchored.trans (pow_le_pow_left₀ (exp_pos _).le q j)

theorem box_count {P : Finset ℕ} {T : ℝ} (tp : 0 < T) (lo : 17.6*log 2 ≤ log T)
    (primes : ∀ p ∈ P,p.Prime ∧ Odd p ∧ (p:ℝ) ≤ T) (j : ℕ) :
    BoxCount P T 32 j (profile j:ℝ) := by
  have logp : 0 < log T := (by positivity : 0 < (17.6:ℝ)*log 2).trans_le lo
  have Tp : 1 < T := by
    by_contra! h
    have near := log_nonpos tp.le h
    exact (not_le_of_gt logp) near
  have eps : (0.37:ℝ)/log T ≤ 0.03033 := by
    apply (div_le_iff₀ logp).mpr
    linarith only [lo,Real.log_two_gt_d9]
  have tail : PrimeTailBound P T 0.03033 := fun u hu =>
    (SmoothPrimeTail.prime_tail_bound Tp P primes u hu).trans (add_le_add_right eps _)
  intro M A mp lower support
  refine box_count_profile (bins := 32) Tp (by decide) (fun p hp => ⟨(primes p hp).1,(primes p hp).2.2⟩)
    tail (fun j => (profile j:ℝ)) profile_nonneg
    (fun _ _ h => Rat.cast_le.mpr (antitone_profile h)) ?_ ?_ j (M := M) (A := A) mp lower support
  · intro i small
    have r := (verified_row (show i < 97 by omega)).2.1 small
    have cast := (Rat.cast_le (K:=ℝ)).mpr r
    rw [min_cast] at cast
    push_cast at cast
    have cap : min 1 (1/2+(0.68303:ℝ)^i) ≤ (profile i:ℝ) := by simpa using cast
    exact (min_le_min le_rfl (add_le_add_right (exponential_base lo i) _)).trans cap
  · intro i big
    by_cases small : i < 97
    · have r := (verified_row small).2.2 big
      unfold step at r
      have cast := (Rat.cast_le (K:=ℝ)).mpr r
      rw [min_cast] at cast
      push_cast at cast
      simpa using cast
    · rw [flat (by omega : 96 ≤ i-1),flat (by omega : 96 ≤ i)]
      exact min_le_left _ _

#print axioms box_count

end OppermannP2.PivotMesh321000
