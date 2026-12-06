import OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyBlockAdapterExperiment
import OppermannP2.Analytic.HeadTail.PrefixFrequencyDiagonal

/-! Complete arithmetic block test for odd dyadic boxes. The same
block test covers true boxes and physical quotients after a fold. -/

namespace OppermannP2.ScoreSieveFrequencyBoxExperiment

open Finset Real LegendreP2.Bilinear
open ScoreSieveFrequencyRectangleExperiment ScoreSieveFrequencyBlockAdapterExperiment
open ScoreSieveFrequencyKernelExperiment
open scoped ComplexConjugate

noncomputable section

def powers : Finset ℝ := {1/2,1,5/4}

def diagonal (M N : ℕ) (E : ℝ) : ℝ := sqrt (E*M*2*(4+log N/2)/N)

def positive (M N : ℕ) (X E rho : ℝ) : ℝ := rho*sqrt (E*32*sqrt (2*X/(M*N)))

def inverse (M N : ℕ) (X E rho : ℝ) : ℝ := rho*sqrt (E*16*M*sqrt (8*M*(N:ℝ)^2/X))

def coeff (M N : ℕ) (X E rho s : ℝ) : ℝ :=
  if s=1/2 then diagonal M N E else if s=1 then inverse M N X E rho else positive M N X E rho

private theorem sqrt_add_upper {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sqrt (a+b) ≤ sqrt a+sqrt b := by
  have non := mul_nonneg (sqrt_nonneg a) (sqrt_nonneg b)
  have powa := sq_sqrt ha
  have powb := sq_sqrt hb
  have pow := sq_sqrt (add_nonneg ha hb)
  nlinarith only [non,powa,powb,pow,sqrt_nonneg (a+b),sqrt_nonneg a,sqrt_nonneg b]

private theorem price_eq (M N : ℕ) (E X rho k : ℝ) :
    frequencyPrice powers (coeff M N X E rho) k =
      diagonal M N E*k^(1/2:ℝ)+inverse M N X E rho*k+positive M N X E rho*k^(5/4:ℝ) := by
  unfold frequencyPrice powers coeff
  rw [sum_insert (by norm_num),sum_insert (by norm_num),sum_singleton]
  norm_num
  ring

/-- Explicit coefficients on powers .5, 1, 1.25. The inverse term uses
only the integer gap between distinct rational frequencies. -/
theorem block_test {M N : ℕ} {X E rho : ℝ} (mp : 0 < M) (np : 0 < N) (xp : 0<X)
    (I J : Finset ℕ) (long : I⊆Ico M (2*M)) (recip : (∑ m∈I,1/(m:ℝ)^2)≤E)
    (short : ∀ n∈J,N≤n ∧ n<2*N ∧ Odd n) (card : (J.card:ℝ)≤rho*N) (rho0 : 0≤rho) :
    BlockTest I J (X/2) X powers (coeff M N X E rho) := by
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
  have cap := oscillation_bound mp np xp ht.1 ht.2 I (J×ˢU) aa bb long rc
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

#print axioms block_test

end
end OppermannP2.ScoreSieveFrequencyBoxExperiment
