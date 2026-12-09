import SquarefreeHarmonicDensity
import SmoothHarmonicProfile
import Batteries.Tactic.OpenPrivate

/-! The sharper interval density survives prime removal because the
logarithmic width of the interval is unchanged. -/

namespace OppermannP2.SquarefreeHarmonicProfile

open Finset Real
open ScoreSieveCoprime (dividedAxis)
open SmoothReciprocalEnergy (primeMass PrimeTailBound)
open SmoothHarmonicProfile (Supported normalizedWidth)
open private support_div removal_bound width_pos width_div from SmoothHarmonicProfile
open scoped Classical

noncomputable section

def firstBound (T₀ Δ : ℝ) (bins j : ℕ) : ℝ :=
  let q := T₀^(-((j:ℝ)/bins))
  min (Δ/2+q) ((512/1225:ℝ)*Δ+8*q)

private theorem harmonic_removal {P A : Finset ℕ} {a b s T : ℝ}
    (ha : 0<a) (hab : a≤b) (sp : 0<s) (tp : 1<T)
    (lower : s*log T ≤ log a) (support : Supported P A a b)
    (primes : ∀ p∈P, p.Prime) :
    (∑ m∈A,1/(m:ℝ)) ≤ (∑ p∈P,primeMass T p*
      (∑ m∈dividedAxis A p,1/(m:ℝ)))/s := by
  have w := width_pos ha hab
  have split := removal_bound ha hab sp tp lower support primes
  have eq : (∑ p∈P,primeMass T p*SmoothHarmonicProfile.mass (dividedAxis A p) (a/p) (b/p)) =
      (∑ p∈P,primeMass T p*(∑ m∈dividedAxis A p,1/(m:ℝ)))/normalizedWidth a b := by
    rw [sum_div]
    refine sum_congr rfl fun p hp => ?_
    unfold SmoothHarmonicProfile.mass
    rw [width_div ha hab (Nat.cast_pos.mpr (primes p hp).pos),mul_div_assoc]
  rw [eq] at split
  apply (div_le_div_iff_of_pos_right w).mp
  exact split.trans_eq (by ring)

/-- One profile for a fixed width bound. Both seed bounds are used in
the same recurrence, so the minimum accounts for the bulk and the
endpoint together. -/
theorem interval_bound_profile {P : Finset ℕ} {T₀ T ε Δ : ℝ} {bins : ℕ}
    (t0 : 1 ≤ T₀) (t0T : T₀ ≤ T) (tp : 1<T) (np : 0<bins)
    (primes : ∀ p∈P, p.Prime ∧ (p:ℝ)≤T)
    (tail : PrimeTailBound P T ε) (profile : ℕ → ℝ)
    (nn : 0≤profile) (decreases : Antitone profile)
    (initial : ∀ j≤bins, firstBound T₀ Δ bins j ≤ profile j)
    (next : ∀ j, bins<j → min (profile (j-1))
      (((∑ i∈range bins,profile (j-bins+i))/bins+ε*profile (j-bins))/((j:ℝ)/bins)) ≤ profile j)
    (j : ℕ) {A : Finset ℕ} {a b : ℝ} (ha : 0<a) (hab : a≤b)
    (wide : log b-log a≤Δ) (lower : (j:ℝ)/bins*log T≤log a)
    (supported : Supported P A a b) :
    (∑ m∈A,1/(m:ℝ)) ≤ profile j := by
  have lp := log_pos tp
  have bp : 0 < (bins:ℝ) := Nat.cast_pos.mpr np
  induction j using Nat.strong_induction_on generalizing A a b with
  | h j ih =>
    by_cases small : j ≤ bins
    · have h0 := (by norm_num : (0:ℝ)<1).trans_le t0
      have jf : 0 ≤ (j:ℝ)/bins := by positivity
      have base : T₀^((j:ℝ)/bins) ≤ a := by
        rw [rpow_def_of_pos h0,mul_comm]
        apply (le_log_iff_exp_le ha).mp
        exact (mul_le_mul_of_nonneg_left (log_le_log h0 t0T) jf).trans lower
      have E : 1/a ≤ T₀^(-((j:ℝ)/bins)) := by
        rw [rpow_neg h0.le]
        simpa only [one_div] using inv_anti₀ (rpow_pos_of_pos h0 _) base
      have odd := SmoothOddHarmonic.reciprocal_sum_le_min A ha hab
        (fun m hm => ⟨(supported m hm).1,(supported m hm).2.1,(supported m hm).2.2.1⟩)
      have sqf := SquarefreeHarmonicDensity.reciprocal_sum_le A ha hab
        (fun m hm => ⟨(supported m hm).1,(supported m hm).2.1,(supported m hm).2.2.1,
          (supported m hm).2.2.2.1⟩)
      refine (le_min (odd.trans ?_) (sqf.trans ?_)).trans (initial j small)
      · linarith only [E,wide,min_le_right (1:ℝ) (1/a)]
      · rw [←mul_one_div]
        exact add_le_add (mul_le_mul_of_nonneg_left wide (by norm_num))
          (mul_le_mul_of_nonneg_left (by simpa only [one_div] using E) (by norm_num))
    · have big : bins<j := Nat.lt_of_not_ge small
      have jp : 0 < (j:ℝ) := Nat.cast_pos.mpr (np.trans big)
      refine (le_min ?_ ?_).trans (next j big)
      · apply ih (j-1) (by omega) ha hab wide _ supported
        exact (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le j 1) bp.le) lp.le).trans lower
      · refine (harmonic_removal ha hab (div_pos jp bp) tp lower supported
          (fun p hp => (primes p hp).1)).trans (div_le_div_of_nonneg_right ?_ (div_pos jp bp).le)
        apply SmoothReciprocalEnergy.quotient_profile_bound tp np primes tail profile nn decreases
        intro p hp i hi position
        have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr (primes p hp).1.pos
        have qb := div_le_div_of_nonneg_right hab pp.le
        have qw : log (b/p)-log (a/p) ≤ Δ := by
          rw [log_div (ha.trans_le hab).ne' pp.ne',log_div ha.ne' pp.ne']
          linarith only [wide]
        apply ih (j-bins+i) (by omega) (div_pos ha pp) qb qw _
          (support_div (primes p hp).1 supported)
        rw [log_div ha.ne' pp.ne',Nat.cast_add,Nat.cast_sub big.le]
        have bound := mul_le_mul_of_nonneg_right position lp.le
        rw [sub_mul,one_mul,div_mul_cancel₀ _ lp.ne'] at bound
        have mesh : ((j:ℝ)-bins+i)/bins*log T =
            (j:ℝ)/bins*log T-log T+(i:ℝ)/bins*log T := by
          field_simp [bp.ne']
        rw [mesh]
        linarith only [lower,bound]

#print axioms interval_bound_profile

end
end OppermannP2.SquarefreeHarmonicProfile
