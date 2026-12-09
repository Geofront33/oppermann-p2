import PivotQuarterProfile
import PivotSmoothHarmonic

/-! One dyadic reciprocal profile for every smooth cutoff at least
$2^{17.248}$. All values use the same checked prime-removal recurrence. -/

namespace OppermannP2.PivotHarmonicMesh32

open Finset Real SmoothReciprocalEnergy PivotSmoothHarmonic
open PrefixCrossedMomentsAudit (dyad)
open private dyad_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open scoped Classical

private def words : Array ℕ := #[
  10000000000,10000000000,8202620625,6725898091,5709543806,5010037970,4528603078,4197255513,
  3969205552,3812250167,3704225622,3629877730,3578707793,3543490083,3519251495,3502569287,
  3491087757,3483185594,3477746930,3474003770,3471427540,3469654449,3468434120,3467594228,
  3467016173,3466618326,3466344508,3466156053,3466026349,3465937080,3465875640,3465833354,
  3465804251,3465804251,3465804251,3465804251,3437664144,3264628079,3120237261,2995704705,
  2885126800,2784525479,2691210296,2603353092,2519704082,2439402140,2361847879,2286618655,
  2213411559,2142005150,2072233709,2003969902,1937113070,1871581303,1807306061,1744228499,
  1682296950,1621465192,1561691235,1502936470,1445165061,1388343508,1332440315,1277425751,
  1223271655,1169951590,1117439404,1065710982,1014333420,962028506,913348039,867663893,
  824535823,783648668,744771035,707728047,672383323,638627022,606367896,575527960,
  546038923,517839757,490875040,465093809,440448750,416895624,394392839,372901137,
  352383347,332804193,314130134,296329233,279371046,263226517,247867900,233268671,
  219403463]

def profile (j : ℕ) : ℚ := (words[min j 96]! : ℚ)/10000000000

private def step (j : ℕ) : ℚ :=
  ((∑ i∈range 32,profile (j-32+i))/32+0.03095*profile (j-32))/((j:ℚ)/32)

private def rowValid (j : ℕ) : Bool :=
  decide (profile (j+1) ≤ profile j ∧
    (j ≤ 32 → min 1 (0.346574+(0.68825:ℚ)^j) ≤ profile j) ∧
    (32 < j → min (profile (j-1)) (step j) ≤ profile j))

set_option maxHeartbeats 600000 in
private theorem table : (List.range 97).all rowValid = true := by decide +kernel

private theorem verified_row {j : ℕ} (small : j < 97) : profile (j+1) ≤ profile j ∧
    (j ≤ 32 → min 1 (0.346574+(0.68825:ℚ)^j) ≤ profile j) ∧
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

private theorem exponential_base {T : ℝ} (lo : 17.248*log 2 ≤ log T) (j : ℕ) :
    exp (-((j:ℝ)/32*log T)) ≤ (0.68825:ℝ)^j := by
  have wedge := mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ (j:ℝ)/32)
  have anchored : exp (-((j:ℝ)/32*log T)) ≤ exp ((j:ℝ)*(-(17.248/32)*log 2)) := by
    apply exp_le_exp.mpr
    nlinarith only [wedge]
  rw [exp_nat_mul] at anchored
  have q : exp (-(17.248/32)*log 2) ≤ 0.68825 := by
    have d := dyad_bound (x := -(17.248/32)) (-(17.248/32)) 0.68825 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa only [dyad,rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_comm,
      show ((0.68825:ℚ):ℝ) = 0.68825 by norm_num] using d
  exact anchored.trans (pow_le_pow_left₀ (exp_pos _).le q j)

theorem harmonic_box {P : Finset ℕ} {T : ℝ} (tp : 0 < T) (lo : 17.248*log 2 ≤ log T)
    (primes : ∀ p ∈ P,p.Prime ∧ Odd p ∧ (p:ℝ) ≤ T) (j : ℕ) :
    Box P T 32 j (profile j:ℝ) := by
  have logp : 0 < log T := (by positivity : 0 < (17.248:ℝ)*log 2).trans_le lo
  have Tp : 1 < T := by
    by_contra! h
    have near := log_nonpos tp.le h
    exact (not_le_of_gt logp) near
  have eps : (0.37:ℝ)/log T ≤ 0.03095 := by
    apply (div_le_iff₀ logp).mpr
    linarith only [lo,Real.log_two_gt_d9]
  have tail : PrimeTailBound P T 0.03095 := fun u hu =>
    (SmoothPrimeTail.prime_tail_bound Tp P primes u hu).trans (add_le_add_right eps _)
  intro M A mp lower support
  refine box_profile (bins := 32) Tp (by decide) (fun p hp => ⟨(primes p hp).1,(primes p hp).2.2⟩)
    tail (fun j => (profile j:ℝ)) profile_nonneg
    (fun _ _ h => Rat.cast_le.mpr (antitone_profile h)) ?_ ?_ j (M := M) (A := A) mp lower support
  · intro i small
    have r := (verified_row (show i < 97 by omega)).2.1 small
    have cast := (Rat.cast_le (K:=ℝ)).mpr r
    rw [min_cast] at cast
    push_cast at cast
    have cap : min 1 (0.346574+(0.68825:ℝ)^i) ≤ (profile i:ℝ) := by simpa using cast
    have loghalf : log (2 : ℝ)/2 ≤ 0.346574 := by linarith only [Real.log_two_lt_d9]
    exact (min_le_min le_rfl (add_le_add loghalf (exponential_base lo i))).trans cap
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

#print axioms harmonic_box

end OppermannP2.PivotHarmonicMesh32
