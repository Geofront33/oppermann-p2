import OppermannP2.Analytic.HeadTail.MonotoneGateBlockFourierAudit
import OppermannP2.Analytic.HeadTail.MonotoneGateOscillationAudit
import OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyBoxExperiment
import Batteries.Tactic.OpenPrivate

namespace OppermannP2.MonotoneGateBlockTestAudit

open Finset Real LegendreP2.Bilinear
open MonotoneGateBlockFourierAudit
open ScoreSieveFrequencyRectangleExperiment (signed signed_pos signed_neg frequencyPrice)
open ScoreSieveFrequencyKernelExperiment (matched correlationBudget)
open ScoreSieveFrequencyBoxExperiment
open scoped ComplexConjugate
open private positive_phase phase_neg from OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyBlockAdapterExperiment
open private price_eq sqrt_add_upper from OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyBoxExperiment

noncomputable section

/-- One-sign block tests use the same cutoff per short divisor, for every frequency. -/
def BlockTest (I J : Finset ℕ) (stop : ℕ → ℕ) (tlo thi : ℝ) (P : Finset ℝ) (A : ℝ → ℝ) : Prop :=
  ∀ (R : ℕ), 0 < R → ∀ U : Finset ℕ, (∀ k ∈ U, 0 < k ∧ k < 2*R) → U.card ≤ R →
    ∀ (neg : Bool) (a b : ℕ → ℂ) (w : ℤ → ℂ),
      (∀ m ∈ I, ‖a m‖ ≤ 1) → (∀ n ∈ J, ‖b n‖ ≤ 1) →
      (∀ k ∈ U.map (signed neg), ‖w k‖ ≤ 1) → ∀ t ∈ Set.Icc tlo thi,
        ‖blockPhase I J (U.map (signed neg)) a b stop w t‖ ≤ frequencyPrice P A R

/-- The two signs share the same arithmetic bound. The negative block
uses the conjugated coefficients, so its diagonal count is unchanged. -/
theorem block_norm_eq_oscillation (I J U : Finset ℕ) (a b : ℕ→ℂ) (stop : ℕ → ℕ) (w : ℤ→ℂ) (t : ℝ)
    (neg : Bool) :
    ‖blockPhase I J (U.map (signed neg)) a b stop w t‖ =
      ‖MonotoneGateOscillationAudit.oscillation I (J×ˢU) (fun m=>if neg then conj (a m) else a m)
        (fun q=>if neg then conj (b q.1/(q.1:ℂ)*w (signed neg q.2)) else b q.1/(q.1:ℂ)*w (signed neg q.2)) (fun q => stop q.1) t‖ := by
  cases neg
  · unfold blockPhase MonotoneGateOscillationAudit.oscillation
    simp only [Bool.false_eq_true,ite_false,signed_pos]
    apply congrArg norm
    apply sum_congr rfl
    intro m hm
    rw [sum_product,mul_sum]
    simp only [sum_map]
    apply sum_congr rfl
    intro n hn
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    by_cases passed : m < stop n
    · simp only [gatedCoeff, ite_eq_left passed, signed_pos, Int.cast_natCast, positive_phase]
      ring
    · simp [gatedCoeff, passed]
  · apply Eq.trans _ (Complex.norm_conj _)
    apply congrArg norm
    unfold blockPhase MonotoneGateOscillationAudit.oscillation
    simp only [ite_true,map_sum,map_mul,Complex.conj_conj]
    apply sum_congr rfl
    intro m hm
    rw [sum_product,mul_sum]
    simp only [sum_map]
    apply sum_congr rfl
    intro n hn
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    by_cases passed : m < stop n
    · simp only [gatedCoeff, ite_eq_left passed, signed_neg, Int.cast_neg, Int.cast_natCast,
        neg_mul, phase_neg, positive_phase]
      simp only [div_eq_mul_inv, map_mul, map_inv₀, Complex.conj_natCast, Complex.conj_conj]
      ring
    · simp [gatedCoeff, passed]

/-- Explicit coefficients on powers .5, 1, 1.25. The inverse term uses
only the integer gap between distinct rational frequencies. -/
theorem block_test {M N : ℕ} {X E rho : ℝ} (mp : 0 < M) (np : 0 < N) (xp : 0<X)
    (I J : Finset ℕ) (stop : ℕ → ℕ) (long : I⊆Ico M (2*M)) (recip : (∑ m∈I,1/(m:ℝ)^2)≤E)
    (short : ∀ n∈J,N≤n ∧ n<2*N ∧ Odd n) (card : (J.card:ℝ)≤rho*N) (rho0 : 0≤rho) :
    BlockTest I J stop (X/2) X powers (coeff M N X E rho) := by
  intro K kp U supp count neg a b w au bu wu t ht
  rw [block_norm_eq_oscillation,price_eq]
  have nP : (0:ℝ)<N := by exact_mod_cast np
  have kP : (0:ℝ)<K := by exact_mod_cast kp
  have E0 := (sum_nonneg (fun (m:ℕ) _ => by positivity : ∀ m∈I,0≤1/(m:ℝ)^2)).trans recip
  have C0 : 0≤4+log (N:ℝ)/2 := by
    have nn : 1 ≤ (N:ℝ) := by exact_mod_cast np
    linarith only [log_nonneg nn]
  let D := (2:ℝ)*K*N*(4+log (N:ℝ)/2)
  have dCap : (matched (J×ˢU):ℝ) ≤ D := by
    unfold D matched
    simpa [Nat.cast_mul] using PrefixFrequencyDiagonal.box_matches J U np short
      (fun k hk=>(supp k hk).1) (fun k hk=>(supp k hk).2.le)
  have cardCap : ((J×ˢU).card:ℝ) ≤ rho*N*K := by
    rw [card_product,Nat.cast_mul]
    exact mul_le_mul card (by exact_mod_cast count) (Nat.cast_nonneg _) (by positivity)
  let aa (m : ℕ) := if neg then conj (a m) else a m
  let bb (q : ℕ×ℕ) := if neg then conj (b q.1/(q.1:ℂ)*w (signed neg q.2)) else b q.1/(q.1:ℂ)*w (signed neg q.2)
  have aa' (m : ℕ) : ‖aa m‖=‖a m‖ := by by_cases h:neg <;> simp [aa,h]
  have bb' (q : ℕ×ℕ) : ‖bb q‖=‖b q.1/(q.1:ℂ)*w (signed neg q.2)‖ := by by_cases h:neg <;> simp [bb,h]
  have rc : (∑ m∈I,‖aa m/(m:ℂ)‖^2) ≤ E := by
    refine (sum_le_sum fun m hm => ?_).trans recip
    rw [norm_div,aa',Complex.norm_natCast,div_pow]
    exact div_le_div_of_nonneg_right (by simpa using pow_le_pow_left₀ (norm_nonneg _) (au m hm) 2) (by positivity)
  have bcap : ∀ q∈J×ˢU, ‖bb q‖≤1/(N:ℝ) := by
    intro q hq
    obtain ⟨qj,qu⟩ := mem_product.mp hq
    have q0 : (0:ℝ)<q.1 := by exact_mod_cast np.trans_le (short _ qj).1
    have wmem : signed neg q.2∈U.map (signed neg) := mem_map.mpr ⟨_,qu,rfl⟩
    rw [bb',norm_mul,norm_div,Complex.norm_natCast]
    calc
      _ ≤ ‖b q.1‖/(q.1:ℝ) := mul_le_of_le_one_right (by positivity) (wu _ wmem)
      _ ≤ 1/(q.1:ℝ) := div_le_div_of_nonneg_right (bu _ qj) q0.le
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) nP (by exact_mod_cast (short _ qj).1)
  have cap := MonotoneGateOscillationAudit.oscillation_bound mp np xp ht.1 ht.2 I (J×ˢU) aa bb (fun q => stop q.1) long rc
    (fun q hq => ⟨(short _ (mem_product.mp hq).1).1,(short _ (mem_product.mp hq).1).2.1,(supp _ (mem_product.mp hq).2).2⟩)
    bcap dCap cardCap rho0
  refine cap.trans ?_
  have diag : sqrt (E*M*D/(N:ℝ)^2) = diagonal M N E*(K:ℝ)^(1/2:ℝ) := by
    rw [diagonal,←sqrt_eq_rpow,←sqrt_mul (by positivity [C0,E0] : 0≤E*M*2*(4+log (N:ℝ)/2)/N)]
    congr 1
    unfold D
    field_simp [nP.ne']
  rw [diag,add_assoc]
  apply add_le_add le_rfl
  unfold correlationBudget
  rw [mul_add]
  refine (mul_le_mul_of_nonneg_left (sqrt_add_upper (by positivity) (by positivity)) (by positivity)).trans_eq ?_
  have grow : sqrt (E*(32*sqrt (2*K*X/((M:ℝ)*N)))) =
      sqrt (E*32*sqrt (2*X/(M*N)))*((K:ℝ)^(1/4:ℝ)) := by
    have fact : (2:ℝ)*K*X/(M*N) = (2*X/(M*N))*K := by ring
    rw [fact,sqrt_mul (by positivity : 0≤(2:ℝ)*X/(M*N)),
      show E*(32*(sqrt (2*X/(M*N))*sqrt K))=(E*32*sqrt (2*X/(M*N)))*sqrt K by ring,
      sqrt_mul (by positivity : 0≤E*32*sqrt (2*X/(M*N)))]
    congr 1
    rw [sqrt_eq_rpow,sqrt_eq_rpow,←rpow_mul (by positivity : 0≤(K:ℝ))]
    norm_num
  rw [grow]
  unfold inverse positive
  have Kpow : (K:ℝ)*((K:ℝ)^(1/4:ℝ)) = (K:ℝ)^(5/4:ℝ) := by
    rw [mul_comm,←rpow_add_one kP.ne']
    norm_num
  rw [←Kpow]
  rw [show E*(16*M*sqrt (8*M*(N:ℝ)^2/X))=E*16*M*sqrt (8*M*(N:ℝ)^2/X) by ring]
  ring

#print axioms block_norm_eq_oscillation
#print axioms block_test

end
end OppermannP2.MonotoneGateBlockTestAudit
