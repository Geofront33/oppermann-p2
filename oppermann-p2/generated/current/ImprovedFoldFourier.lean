import ImprovedFrequencyOscillation
import OppermannP2.Analytic.HeadTail.MonotoneGateTentPriceAudit
import OppermannP2.Analytic.HeadTail.HeadTailClippedPriceAudit
import Batteries.Tactic.OpenPrivate

/-! The equal-frequency gain also applies on the odd quotient boxes.
Keep the existing two unequal-frequency prices when desired. -/
namespace OppermannP2.ImprovedFoldFourier

open Finset Real LegendreP2
open MonotoneGateBlockTestAudit (BlockTest block_norm_eq_oscillation)
open MonotoneGateBlockFourierAudit (rectangle)
open ScoreSieveFrequencyRectangleExperiment (signed frequencyPrice)
open ScoreSieveFrequencyKernelExperiment (correlationBudget)
open ScoreSieveFrequencyCutoffExperiment (cutoff_fee fee emptyLowFee empty_low_fee)
open ScoreSievePrefixFrequencyFeesExperiment
open ScoreSieveFrequencyBoxExperiment (powers diagonal inverse positive)
open scoped ComplexConjugate
open private sqrt_add_upper from OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyBoxExperiment
open private doubleQ from OppermannP2.Analytic.HeadTail.ScoreSievePrefixFourierKernelExperiment

noncomputable section

def coeff (M N : ℕ) (X E rho s : ℝ) : ℝ :=
  if s=1/2 then diagonal M N E/2 else if s=1 then inverse M N X E rho else positive M N X E rho

private theorem price_eq (M N : ℕ) (X E rho q : ℝ) :
    frequencyPrice powers (coeff M N X E rho) q =
      diagonal M N E/2*q^(1/2:ℝ)+inverse M N X E rho*q+positive M N X E rho*q^(5/4:ℝ) := by
  unfold frequencyPrice powers coeff
  rw [sum_insert (by norm_num),sum_insert (by norm_num),sum_singleton]
  norm_num
  ring

private theorem rates (s : ℝ) (hs : s∈powers) : 0<s ∧ s<2 := by
  norm_num [powers] at hs
  rcases hs with rfl|rfl|rfl <;> norm_num

private theorem positivity_coeff (M N : ℕ) (X E rho : ℝ) (r0 : 0≤rho) (s : ℝ) :
    0≤coeff M N X E rho s := by
  unfold coeff diagonal inverse positive
  split_ifs <;> positivity

/-- A high-cutoff Fourier expenditure, uniform in the box. The exponent
3/2 improvement of the diagonal at small Q is supplied separately. -/
def uniformPrice (M N : ℕ) (X E rho Q : ℝ) : ℝ :=
  (6.27:ℝ)*(diagonal M N E/2)*Q^(1/2:ℝ) +
    15.2*inverse M N X E rho*Q + 24.6*positive M N X E rho*Q^(5/4:ℝ)

def smallPrice (M N : ℕ) (X E rho Q : ℝ) : ℝ :=
  Q^2*(20.1*(diagonal M N E/2)+26*inverse M N X E rho+34*positive M N X E rho)

private theorem fee_normalize (M N : ℕ) (X E rho Q : ℝ) (Q0 : 0≤Q) (r0 : 0≤rho) :
    (∑ s∈powers, coeff M N X E rho s*Q^s*fee s) ≤ uniformPrice M N X E rho Q := by
  unfold powers coeff uniformPrice
  rw [sum_insert (by norm_num),sum_insert (by norm_num),sum_singleton]
  have b1 := mul_le_mul_of_nonneg_left high_half (by unfold diagonal; positivity : 0 ≤ (diagonal M N E/2)*Q^(1/2:ℝ))
  have b2 := mul_le_mul_of_nonneg_left high_one (by unfold inverse; positivity : 0 ≤ inverse M N X E rho*Q)
  have b3 := mul_le_mul_of_nonneg_left high_fiveQuarters (by unfold positive; positivity : 0 ≤ positive M N X E rho*Q^(5/4:ℝ))
  norm_num [fee,diagonal] at b1 b2 b3 ⊢
  linarith only [b1,b2,b3]

private theorem low_fee_normalize (M N : ℕ) (X E rho Q : ℝ) (r0 : 0≤rho) :
    (∑ s∈powers, coeff M N X E rho s*Q^2*emptyLowFee s) ≤ smallPrice M N X E rho Q := by
  unfold powers coeff smallPrice
  rw [sum_insert (by norm_num),sum_insert (by norm_num),sum_singleton]
  have b1 := mul_le_mul_of_nonneg_left low_half (by unfold diagonal; positivity : 0 ≤ (diagonal M N E/2)*Q^2)
  have b2 := mul_le_mul_of_nonneg_left low_one (by unfold inverse; positivity : 0 ≤ inverse M N X E rho*Q^2)
  have b3 := mul_le_mul_of_nonneg_left low_fiveQuarters (by unfold positive; positivity : 0 ≤ positive M N X E rho*Q^2)
  norm_num [emptyLowFee,diagonal] at b1 b2 b3 ⊢
  linarith only [b1,b2,b3]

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
  have cap := ImprovedFrequencyOscillation.oscillation_box_half_diagonal mp np xp ht.1 ht.2
    I J U aa bb (fun q => stop q.1) long rc short supp count bcap card rho0
  refine cap.trans ?_
  rw [sqrt_eq_rpow (x:=(K:ℝ)),add_assoc]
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

theorem prices {width center fold M N : ℕ} {X E rho : ℝ}
    (widthTwo : 2 ≤ width) (fp : 0 < fold) (mp : 0 < M) (np : 0 < N) (xp : 0 < X)
    (I J : Finset ℕ) (a b : ℕ → ℂ) (stop : ℕ → ℕ)
    (long : I ⊆ Ico M (2*M)) (short : ∀ n ∈ J,N ≤ n ∧ n < 2*N ∧ Odd n)
    (recip : (∑ m ∈ I,1/(m:ℝ)^2) ≤ E) (density : (J.card:ℝ) ≤ rho*N) (rho0 : 0 ≤ rho)
    (au : ∀ m ∈ I, ‖a m‖ ≤ 1) (bu : ∀ n ∈ J, ‖b n‖ ≤ 1)
    (fits : ∀ m ∈ I,∀ n ∈ J,0 < fold*(m*n) ∧ Odd (fold*(m*n)) ∧ fold*(m*n) ≤ center)
    (tl : X/2 ≤ (center:ℝ)/(2*fold)) (tu : ((center:ℝ)+2*halfRadius width)/(2*fold) ≤ X) :
    let r := (halfRadius width:ℝ)/((2*fold:ℕ):ℝ)
    let Q := (M:ℝ)*N/(2*r)
    ‖rectangle width center fold I J a b stop‖ ≤
      r*min (uniformPrice M N X E rho Q) (smallPrice M N X E rho Q) := by
  intro r Q
  have rp : 0 < r := by
    have wd : 0 < halfRadius width := by unfold halfRadius; omega
    dsimp [r]
    positivity
  have qp : 0 < Q := by dsimp [Q]; positivity
  let A := coeff M N X E rho
  have A0 : ∀ s ∈ powers, 0 ≤ A s := fun s _ => positivity_coeff M N X E rho rho0 s
  let H := ⌈5*Q⌉₊
  have hp : 0 < H := Nat.ceil_pos.mpr (by positivity)
  have raw (K : ℕ) (kp : 0 < K) :=
    MonotoneGateTentPriceAudit.rectangle_bound_at_cutoff (M:=(M:ℝ)) (N:=(N:ℝ))
      widthTwo fp kp powers A A0 rates
      I J a b stop (fun m hm => mp.trans_le (mem_Ico.mp (long hm)).1)
      (fun n hn => np.trans_le (short n hn).1) au bu fits (by exact_mod_cast mp) (by exact_mod_cast np)
      (fun m hm => by exact_mod_cast (mem_Ico.mp (long hm)).2.le)
      (fun n hn => by exact_mod_cast (short n hn).2.1.le) tl tu
      (block_test mp np xp I J stop long recip short density rho0)
  have qEq : (M:ℝ)*N/r = 2*Q := by unfold Q; ring
  rw [mul_min_of_nonneg _ _ rp.le]
  apply le_min
  · have estimate := raw H hp
    change _ ≤ 2*r*frequencyPrice powers A (H-1:ℕ)+(32*r/π^2)*
      ∑ s ∈ powers,A s*(((M:ℝ)*N/r)^2*(H:ℝ)^s/(H:ℝ)^2)/(1-(2:ℝ)^(s-2)) at estimate
    rw [doubleQ _ _ _ _ _ _ qEq] at estimate
    exact estimate.trans ((cutoff_fee qp rp.le powers A A0 rates).trans
      (mul_le_mul_of_nonneg_left (fee_normalize M N X E rho Q qp.le rho0) rp.le))
  · have estimate := raw 1 (by decide)
    simp only [Nat.sub_self,Nat.cast_zero,Nat.cast_one] at estimate
    change _ ≤ 2*r*frequencyPrice powers A 0+(32*r/π^2)*
      ∑ s ∈ powers,A s*(((M:ℝ)*N/r)^2*(1:ℝ)^s/(1:ℝ)^2)/(1-(2:ℝ)^(s-2)) at estimate
    have norm := doubleQ powers A 1 r _ Q qEq
    simp only [Nat.cast_one] at norm
    rw [norm,empty_low_fee powers A (fun s hs => (rates s hs).1)] at estimate
    exact estimate.trans (mul_le_mul_of_nonneg_left (low_fee_normalize M N X E rho Q rho0) rp.le)

theorem mixed {M N : ℕ} {X E rho Q : ℝ} (rho0 : 0 ≤ rho) (qp : 0 < Q) :
    min (uniformPrice M N X E rho Q) (smallPrice M N X E rho Q) ≤
      6.27*(diagonal M N E/2)*Q^(1/2:ℝ)*min 1 (((11/5:ℝ)*Q)^(3/2:ℝ))+
        15.2*inverse M N X E rho*Q+24.6*positive M N X E rho*Q^(5/4:ℝ) :=
  HeadTailDiagonal.mixed_price (D := diagonal M N E/2) (U := inverse M N X E rho)
    (P := positive M N X E rho) (by unfold diagonal; positivity) (by unfold inverse; positivity)
    (by unfold positive; positivity) qp

#print axioms block_test
#print axioms prices
#print axioms mixed

end
end OppermannP2.ImprovedFoldFourier
