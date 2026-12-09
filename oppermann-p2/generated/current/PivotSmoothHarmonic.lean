import PivotSmoothCount
import SmoothOddHarmonic

/-! Smooth harmonic mass in a real dyadic interval. Dividing by a prime
preserves the dyadic interval and pays its reciprocal exactly. -/

namespace OppermannP2.PivotSmoothHarmonic

open Finset Real SmoothReciprocalEnergy
open ScoreSieveCoprime (dividedAxis)
open private supported_quotient from SmoothReciprocalEnergy
open scoped Classical

noncomputable section

def harmonic (A : Finset ℕ) : ℝ := ∑ m ∈ A,1/(m : ℝ)

def Box (P : Finset ℕ) (T : ℝ) (bins j : ℕ) (upper : ℝ) : Prop :=
  ∀ {M : ℝ} {A : Finset ℕ}, 0 < M → (j : ℝ)/bins*log T ≤ log M →
    Supported P A M → harmonic A ≤ upper

theorem initial {P : Finset ℕ} {T : ℝ} (tp : 1 < T) (bins j : ℕ) :
    Box P T bins j (min 1 (log 2/2+exp (-((j : ℝ)/bins*log T)))) := by
  intro M A mp lower support
  have First (a : ℕ) (ha : a ∈ A) : M ≤ (a : ℝ) ∧ (a : ℝ) < 2*M ∧ Odd a :=
    ⟨(support a ha).1,(support a ha).2.1,(support a ha).2.2.1⟩
  have M1 : 1 ≤ M := by
    have a := (mul_nonneg (by positivity : 0 ≤ (j : ℝ)/bins) (log_pos tp).le).trans lower
    have h := exp_le_exp.mpr a
    simpa only [exp_zero,exp_log mp] using h
  have cap := PivotSmoothCount.odd_card_bound mp First
  have reciprocal := SmoothOddHarmonic.reciprocal_sum_le_min A mp (by linarith only [mp])
    (fun a ha => ⟨(First a ha).1,(First a ha).2.1.le,(First a ha).2.2⟩)
  rw [log_mul (by norm_num) mp.ne'] at reciprocal
  have e := exp_le_exp.mpr (neg_le_neg lower)
  rw [exp_neg,exp_log mp,←one_div] at e
  apply le_min
  · have a : harmonic A ≤ (A.card : ℝ)/M := calc
      _ ≤ ∑ _ ∈ A,1/M := sum_le_sum (fun m hm => one_div_le_one_div_of_le mp (First m hm).1)
      _ = _ := by simp [div_eq_mul_inv]
    exact a.trans ((div_le_one mp).mpr (cap.2 M1))
  · unfold harmonic
    have p := min_le_right (1 : ℝ) (1/M)
    linarith only [reciprocal,e,p]

theorem removal {A P : Finset ℕ} {M T s : ℝ}
    (mp : 0 < M) (sp : 0 < s) (tp : 1 < T) (lower : s*log T ≤ log M)
    (support : Supported P A M) (primes : ∀ p ∈ P, p.Prime) :
    harmonic A ≤ (∑ p ∈ P,primeMass T p*harmonic (dividedAxis A p))/s := by
  have lp := log_pos tp
  have weighted : (s*log T)*harmonic A ≤ ∑ m ∈ A,log m*(1/(m : ℝ)) := by
    unfold harmonic
    rw [mul_sum]
    exact sum_le_sum (fun m hm => mul_le_mul_of_nonneg_right
      (lower.trans (log_le_log mp (support m hm).1)) (by positivity))
  rw [logarithm_split (fun m => 1/(m : ℝ))
    (fun m hm => (support m hm).2.2.2.1) (fun m hm => (support m hm).2.2.2.2) primes]
    at weighted
  have factor :
      (∑ p ∈ P,primeMass T p*harmonic (dividedAxis A p))*log T =
        ∑ p ∈ P,∑ m ∈ dividedAxis A p,log p*(1/((p*m : ℕ) : ℝ)) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro p hp
    have pp : (0 : ℝ) < p := Nat.cast_pos.mpr (primes p hp).pos
    unfold primeMass harmonic
    rw [mul_sum,sum_mul]
    apply sum_congr rfl
    intro m hm
    have mm : (0 : ℝ) < m := (div_pos mp pp).trans_le
      ((supported_quotient (primes p hp) support) m hm).1
    push_cast
    field_simp [pp.ne',mm.ne',lp.ne']
  apply (le_div_iff₀ sp).mpr
  apply le_of_mul_le_mul_right _ lp
  rw [mul_assoc,factor]
  exact (mul_comm _ _).le.trans weighted

/-- The recurrence is the same as for normalized counts. Its base is
the true odd harmonic density, with the first occupied point retained. -/
theorem box_profile {P : Finset ℕ} {T epsilon : ℝ} {bins : ℕ}
    (tp : 1 < T) (np : 0 < bins) (primes : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ T)
    (tail : PrimeTailBound P T epsilon) (profile : ℕ → ℝ)
    (nn : 0 ≤ profile) (decreases : Antitone profile)
    (start : ∀ k ≤ bins, min 1 (log 2/2+exp (-((k : ℝ)/bins*log T))) ≤ profile k)
    (next : ∀ j, bins < j → min (profile (j-1))
      (((∑ i ∈ range bins,profile (j-bins+i))/bins+
        epsilon*profile (j-bins))/((j : ℝ)/bins)) ≤ profile j) (j : ℕ) :
    Box P T bins j (profile j) := by
  have lp := log_pos tp
  have bp : 0 < (bins : ℝ) := by exact_mod_cast np
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro M A mp lower support
    by_cases small : j ≤ bins
    · exact (initial tp bins j mp lower support).trans (start j small)
    have big := lt_of_not_ge small
    have jp : 0 < (j : ℝ) := by exact_mod_cast np.trans big
    refine (le_min ?_ ?_).trans (next j big)
    · apply ih (j-1) (by omega) mp _ support
      refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ bp.le) lp.le).trans lower
      exact_mod_cast Nat.sub_le j 1
    · refine (removal mp (div_pos jp bp) tp lower support (fun p hp => (primes p hp).1)).trans
        (div_le_div_of_nonneg_right ?_ (div_pos jp bp).le)
      apply quotient_profile_bound tp np primes tail profile nn decreases
      intro p hp i hi position
      have pp : (0 : ℝ) < p := Nat.cast_pos.mpr (primes p hp).1.pos
      apply ih (j-bins+i) (by omega) (div_pos mp pp) _
        (supported_quotient (primes p hp).1 support)
      rw [log_div mp.ne' pp.ne',Nat.cast_add,Nat.cast_sub big.le]
      have bound := mul_le_mul_of_nonneg_right position lp.le
      rw [sub_mul,one_mul,div_mul_cancel₀ _ lp.ne'] at bound
      have mesh : ((j : ℝ)-bins+i)/bins*log T =
          (j : ℝ)/bins*log T-log T+(i : ℝ)/bins*log T := by field_simp [bp.ne']
      rw [mesh]
      linarith only [lower,bound]

#print axioms initial
#print axioms removal
#print axioms box_profile

end
end OppermannP2.PivotSmoothHarmonic
