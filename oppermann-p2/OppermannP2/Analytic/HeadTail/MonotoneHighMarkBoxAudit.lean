import OppermannP2.Analytic.HeadTail.MonotoneHighMarkScoreAudit
import OppermannP2.Analytic.HeadTail.MonotoneGateTentPriceAudit
import OppermannP2.Analytic.HeadTail.PrefixPureKernelAudit

/-! Full signed high-mark rectangle with the actual score cap. -/

namespace OppermannP2.MonotoneHighMarkBoxAudit

open Real Finset ScoreSievePhysical ScoreSieveLevels
open LegendreP2.DyadicPrimeMass (Theta4)
open PrefixPurePrice
open ScoreSievePrefixFourierKernelExperiment (uniformPrice smallPrice)
open MonotoneHighMarkScoreAudit

noncomputable section

/-- Signed discrepancy with the ordinary divisor on the short axis and
a high marked prime on the long axis. -/
def scoreBox (windowWidth center : ℕ) (L : ℝ) (I J : Finset ℕ) (sign : ℕ → ℝ)
    (rankAt : ℕ → ℕ) (shift : ℕ) : ℝ :=
  ∑ p ∈ I, ∑ d ∈ J, if rankAt d ≤ marked L p - shift then
    (-markWeight L p)*sign d*ScoreSieveOddTent.discrepancy windowWidth center (p*d) else 0

/-- The actual pure marked rectangle uses the homogeneous price with
prime support on the long axis and unrestricted short support. -/
private theorem cutoff_rectangle {X eta : ℝ} (eta0 : 0 ≤ eta) (xp : 0<X)
    {windowWidth center M N : ℕ} (widthTwo : 2≤windowWidth) (mp : 0<M) (np : 0<N)
    (I J : Finset ℕ) (a b : ℕ→ℂ) (stop : ℕ → ℕ)
    (long : I⊆Ico M (2*M)) (short : ∀ n∈J,N≤n ∧ n<2*N ∧ Odd n)
    (recip : (∑ p∈I,1/(p:ℝ)^2) ≤ eta^2/M) (jcard : J.card≤N)
    (au : ∀ m∈I,‖a m‖≤1) (bu : ∀ n∈J,‖b n‖≤1)
    (fits : ∀ m∈I,∀ n∈J,0 < m * n ∧ Odd (m * n) ∧ m * n ≤ center)
    (tl : X/2≤(center:ℝ)/2) (tu : ((center:ℝ)+2*halfRadius windowWidth)/2≤X) :
    let r : ℝ := halfRadius windowWidth
    ‖MonotoneGateBlockFourierAudit.rectangle windowWidth center 1 I J a b stop‖ ≤
      r/2 * (10.05*(eta*sqrt (2*(4+log (N:ℝ)/2))*(M:ℝ)*sqrt N/r) +
        26*(eta*sqrt (16*sqrt 8)*(M:ℝ)^(5/4:ℝ)*(N:ℝ)^(3/2:ℝ)/(r*X^(1/4:ℝ))) +
        34*(eta*sqrt (32*sqrt 2)*X^(1/4:ℝ)*(M:ℝ)^(1/2:ℝ)*N/r^(5/4:ℝ))) := by
  intro r
  have rpNat : 0<halfRadius windowWidth := by unfold halfRadius; omega
  have rp : 0<r := by dsimp [r]; exact_mod_cast rpNat
  have bound := MonotoneGateTentPriceAudit.prices (X:=X) (fold:=1) widthTwo (by decide) mp np xp I J a b stop
    long short recip
    (show (J.card:ℝ)≤1*(N:ℝ) by simpa only [one_mul,Nat.cast_le] using jcard)
    zero_le_one au bu
    (fun m hm n hn => by simpa only [one_mul] using fits m hm n hn) (by simpa using tl) (by simpa using tu)
  change _ ≤ (r/2)*min (uniformPrice M N X (eta^2/M) 1 ((M:ℝ)*N/(2*(r/2))))
    (smallPrice M N X (eta^2/M) 1 ((M:ℝ)*N/(2*(r/2)))) at bound
  rw [show 2*(r/2)=r by ring] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left
    (by simpa only [mul_one] using price_physical mp np xp eta0 rp zero_le_one)
    (by positivity))

/-- The high-mark score cap is retained exactly, with no comparison norm
in the odd-tent bound. The ordinary signs and ranks are arbitrary. -/
private theorem box_bound_with_eta {L X eta markCap : ℝ}
    (lp : 0 < L) (xp : 0<X) (eta0 : 0 ≤ eta) (markCapPos : 0 < markCap)
    {windowWidth center M N : ℕ} (widthTwo : 2 ≤ windowWidth) (mp : 0<M) (np : 0<N)
    (I J : Finset ℕ) (sign : ℕ → ℝ) (rankAt : ℕ → ℕ) (shift : ℕ)
    (long : I⊆Ico M (2*M)) (short : ∀ d∈J,N≤d ∧ d<2*N ∧ Odd d)
    (marks : ∀ p∈I, 0 < markWeight L p ∧ markWeight L p ≤ markCap)
    (recip : (∑ p∈I,1/(p:ℝ)^2) ≤ eta^2/M) (jcard : J.card≤N)
    (signNorm : ∀ d∈J, |sign d| ≤ 1)
    (fits : ∀ p∈I,∀ d∈J,0 < p * d ∧ Odd (p * d) ∧ p * d ≤ center)
    (tl : X/2 ≤ (center:ℝ)/2) (tu : ((center:ℝ)+2*halfRadius windowWidth)/2 ≤ X) :
    let r : ℝ := halfRadius windowWidth
    |scoreBox windowWidth center L I J sign rankAt shift| ≤
      markCap*(r/2 * (10.05*(eta*sqrt (2*(4+log (N:ℝ)/2))*(M:ℝ)*sqrt N/r) +
        26*(eta*sqrt (16*sqrt 8)*(M:ℝ)^(5/4:ℝ)*(N:ℝ)^(3/2:ℝ)/(r*X^(1/4:ℝ))) +
        34*(eta*sqrt (32*sqrt 2)*X^(1/4:ℝ)*(M:ℝ)^(1/2:ℝ)*N/r^(5/4:ℝ)))) := by
  intro r
  obtain ⟨stop, hstop⟩ := exists_rank_cutoffs (T := 2*M) mp lp rankAt shift
  let a (p : ℕ) : ℂ := ((-markWeight L p / markCap : ℝ):ℂ)
  let b (d : ℕ) : ℂ := (sign d : ℂ)
  have weighted (p : ℕ) (hp : p ∈ I) : ‖a p‖ ≤ 1 := by
    obtain ⟨lo, hi⟩ := marks p hp
    dsimp [a]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos lo, abs_of_pos markCapPos]
    exact (div_le_one markCapPos).mpr hi
  have cap := cutoff_rectangle eta0 xp widthTwo mp np I J a b stop long short
    recip jcard weighted (fun d hd => by simpa [b, Complex.norm_real, Real.norm_eq_abs] using signNorm d hd)
    fits tl tu
  let R := MonotoneGateBlockFourierAudit.rectangle windowWidth center 1 I J a b stop
  have readback : (scoreBox windowWidth center L I J sign rankAt shift : ℂ) = (markCap:ℂ)*R := by
    unfold scoreBox R MonotoneGateBlockFourierAudit.rectangle
    push_cast
    simp_rw [mul_sum, one_mul]
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro d hd
    have test := (hstop d).2 p (long hp)
    by_cases pass : p < stop d
    · simp only [MonotoneGateBlockFourierAudit.gatedCoeff, ite_eq_left pass, ite_eq_left (test.mpr pass), a, b]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr markCapPos.ne']
    · have fail : ¬rankAt d ≤ marked L p - shift := fun h => pass (test.mp h)
      simp [MonotoneGateBlockFourierAudit.gatedCoeff, pass, fail]
  have magnitude : ‖(markCap:ℂ)‖ = markCap := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos markCapPos]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, readback, norm_mul, magnitude]
  exact mul_le_mul_of_nonneg_left cap markCapPos.le

/-- The high-mark score cap is retained exactly, with no comparison norm
in the odd-tent bound. The ordinary signs and ranks are arbitrary. -/
theorem box_bound (theta : Theta4) {L X : ℝ} (height : 1000 ≤ L) (xp : 0<X)
    {windowWidth center M N : ℕ} (widthTwo : 2 ≤ windowWidth) (mp : 0<M) (np : 0<N)
    (I J : Finset ℕ) (sign : ℕ → ℝ) (rankAt : ℕ → ℕ) (shift : ℕ)
    (long : I⊆Ico M (2*M)) (short : ∀ d∈J,N≤d ∧ d<2*N ∧ Odd d)
    (marks : ∀ p∈I,p ∈ markedPrimes L ∧ exp (0.45*L) ≤ (p:ℝ)) (jcard : J.card≤N)
    (signNorm : ∀ d∈J, |sign d| ≤ 1)
    (fits : ∀ p∈I,∀ d∈J,0 < p * d ∧ Odd (p * d) ∧ p * d ≤ center)
    (tl : X/2 ≤ (center:ℝ)/2) (tu : ((center:ℝ)+2*halfRadius windowWidth)/2 ≤ X) :
    let r : ℝ := halfRadius windowWidth
    let eta := primeEta L
    |scoreBox windowWidth center L I J sign rankAt shift| ≤
      0.054*(r/2 * (10.05*(eta*sqrt (2*(4+log (N:ℝ)/2))*(M:ℝ)*sqrt N/r) +
        26*(eta*sqrt (16*sqrt 8)*(M:ℝ)^(5/4:ℝ)*(N:ℝ)^(3/2:ℝ)/(r*X^(1/4:ℝ))) +
        34*(eta*sqrt (32*sqrt 2)*X^(1/4:ℝ)*(M:ℝ)^(1/2:ℝ)*N/r^(5/4:ℝ)))) := by
  have lp : 0 < L := by linarith only [height]
  have actualMarks (p : ℕ) (hp : p ∈ I) : p.Prime ∧ exp (0.124*L) ≤ (p:ℝ) := by
    have mark := mem_markedPrimes.mp (marks p hp).1
    exact ⟨mark.1, by
      rw [show (0.124:ℝ) = ScoreSieveMarked.ordinaryHeight by norm_num [ScoreSieveMarked.ordinaryHeight]]
      exact mark.2.1⟩
  exact box_bound_with_eta lp xp (by unfold primeEta; positivity) (by norm_num) widthTwo mp np
    I J sign rankAt shift long short (fun p hp => mark_weight_at_high lp (marks p hp).1 (marks p hp).2)
    (pure_prime_cauchy theta height mp I long actualMarks) jcard signNorm fits tl tu

/-- Prime inverse square discount above the high-mark cutoff. -/
def highPrimeEta (L : ℝ) : ℝ := sqrt (1.02/(0.444*L))

/-- A pure marked column occupies one dyadic prime band, so its inverse
square norm takes the full prime-density discount. -/
private theorem high_prime_cauchy (theta : Theta4) {L : ℝ} (height : 1000 ≤ L)
    {M : ℕ} (mp : 0<M) (I : Finset ℕ) (box : I⊆Ico M (2*M))
    (marks : ∀ p∈I,p.Prime ∧ exp (0.4455*L) ≤ (p:ℝ)) :
    (∑ p∈I,1/(p:ℝ)^2) ≤ highPrimeEta L ^ 2/M := by
  have lp : 0<L := by linarith only [height]
  have m : (0:ℝ)<M := by exact_mod_cast mp
  have ratio : 0 ≤ 1.02/(0.444*L) := by positivity
  unfold highPrimeEta
  rw [sq_sqrt ratio]
  by_cases empty : I=∅
  · simp [empty,div_nonneg ratio m.le]
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr empty
  have px : (0:ℝ)<p := by exact_mod_cast (marks p hp).1.pos
  have high : (p:ℝ) ≤ 2*(M:ℝ) := by exact_mod_cast (mem_Ico.mp (box hp)).2.le
  have log_p := log_le_log (exp_pos _) (marks p hp).2
  have log_m := log_le_log px high
  rw [log_mul (by norm_num) m.ne'] at log_m
  rw [log_exp] at log_p
  have log_m_min : 0.444*L≤log M := by linarith only [height,log_p,log_m,log_two_lt_d9]
  have qlog : 14≤log (M:ℝ) := by linarith only [height,log_m_min]
  have density := ScoreSieveCofactorPrimeCount.dyadic_prime_count theta m qlog I (fun p hp => by
    refine ⟨(marks p hp).1,?_ ,?_⟩
    · exact_mod_cast (mem_Ico.mp (box hp)).1
    · exact_mod_cast (mem_Ico.mp (box hp)).2.le)
  calc
    _ ≤ ∑ _ ∈ I,1/(M:ℝ)^2 := by
      apply sum_le_sum
      intro p hp
      have order : (M:ℝ)≤p := by exact_mod_cast (mem_Ico.mp (box hp)).1
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ m.le order 2)
    _ = (I.card:ℝ)*(1/(M:ℝ)^2) := by simp
    _ ≤ (1.02*(M:ℝ)/(0.444*L))*(1/(M:ℝ)^2) := by
      refine mul_le_mul_of_nonneg_right (density.trans ?_) (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) log_m_min
    _ = _ := by field_simp [m.ne',lp.ne']

/-- The high-mark score cap is retained exactly, with no comparison norm
in the odd-tent bound. The ordinary signs and ranks are arbitrary. -/
theorem box_bound_4455 (theta : Theta4) {L X : ℝ} (height : 1000 ≤ L) (xp : 0<X)
    {windowWidth center M N : ℕ} (widthTwo : 2 ≤ windowWidth) (mp : 0<M) (np : 0<N)
    (I J : Finset ℕ) (sign : ℕ → ℝ) (rankAt : ℕ → ℕ) (shift : ℕ)
    (long : I⊆Ico M (2*M)) (short : ∀ d∈J,N≤d ∧ d<2*N ∧ Odd d)
    (marks : ∀ p∈I,p ∈ markedPrimes L ∧ exp (0.4455*L) ≤ (p:ℝ)) (jcard : J.card≤N)
    (signNorm : ∀ d∈J, |sign d| ≤ 1)
    (fits : ∀ p∈I,∀ d∈J,0 < p * d ∧ Odd (p * d) ∧ p * d ≤ center)
    (tl : X/2 ≤ (center:ℝ)/2) (tu : ((center:ℝ)+2*halfRadius windowWidth)/2 ≤ X) :
    let r : ℝ := halfRadius windowWidth
    let eta := highPrimeEta L
    |scoreBox windowWidth center L I J sign rankAt shift| ≤
      0.063*(r/2 * (10.05*(eta*sqrt (2*(4+log (N:ℝ)/2))*(M:ℝ)*sqrt N/r) +
        26*(eta*sqrt (16*sqrt 8)*(M:ℝ)^(5/4:ℝ)*(N:ℝ)^(3/2:ℝ)/(r*X^(1/4:ℝ))) +
        34*(eta*sqrt (32*sqrt 2)*X^(1/4:ℝ)*(M:ℝ)^(1/2:ℝ)*N/r^(5/4:ℝ)))) := by
  have lp : 0 < L := by linarith only [height]
  exact box_bound_with_eta lp xp (by unfold highPrimeEta; positivity) (by norm_num) widthTwo mp np
    I J sign rankAt shift long short (fun p hp => mark_weight_at_4455 lp (marks p hp).1 (marks p hp).2)
    (high_prime_cauchy theta height mp I long (fun p hp => ⟨(mem_markedPrimes.mp (marks p hp).1).1,(marks p hp).2⟩))
    jcard signNorm fits tl tu

#print axioms box_bound
#print axioms box_bound_4455

end
end OppermannP2.MonotoneHighMarkBoxAudit
