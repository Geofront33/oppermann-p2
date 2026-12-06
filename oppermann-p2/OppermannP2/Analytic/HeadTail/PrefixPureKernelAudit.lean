import OppermannP2.Analytic.HeadTail.PrefixPurePriceAudit
import OppermannP2.Analytic.ScoreSieveCofactorPrimeCount

namespace OppermannP2.PrefixPurePrice
open Real Finset
open LegendreP2.DyadicPrimeMass (Theta4)
open ScoreSievePrefixFourierKernelExperiment

noncomputable section

def primeEta (L : ℝ) : ℝ := sqrt (1.02/(0.123*L))

/-- A pure marked column occupies one dyadic prime band, so its inverse
square norm takes the full prime-density discount. -/
theorem pure_prime_cauchy (theta : Theta4) {L : ℝ} (height : 1000 ≤ L)
    {M : ℕ} (mp : 0<M) (I : Finset ℕ) (box : I⊆Ico M (2*M))
    (marks : ∀ p∈I,p.Prime ∧ exp (0.124*L) ≤ (p:ℝ)) :
    (∑ p∈I,1/(p:ℝ)^2) ≤ primeEta L ^ 2/M := by
  have lp : 0<L := by linarith only [height]
  have m : (0:ℝ)<M := by exact_mod_cast mp
  have ratio : 0 ≤ 1.02/(0.123*L) := by positivity
  unfold primeEta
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
  have log_m_min : 0.123*L≤log M := by linarith only [height,log_p,log_m,log_two_lt_d9]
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
    _ ≤ (1.02*(M:ℝ)/(0.123*L))*(1/(M:ℝ)^2) := by
      refine mul_le_mul_of_nonneg_right (density.trans ?_) (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) log_m_min
    _ = _ := by field_simp [m.ne',lp.ne']

/-- The actual pure marked rectangle uses the homogeneous price with
prime support on the long axis and unrestricted short support. -/
theorem pure_rectangle (theta : Theta4) {L X : ℝ} (height : 1000≤L) (xp : 0<X)
    {width center M N : ℕ} (widthTwo : 2≤width) (mp : 0<M) (np : 0<N)
    (I J : Finset ℕ) (a b : ℕ→ℂ)
    (long : I⊆Ico M (2*M)) (short : ∀ n∈J,N≤n ∧ n<2*N ∧ Odd n)
    (marks : ∀ p∈I,p.Prime ∧ exp (0.124*L) ≤ (p:ℝ)) (jcard : J.card≤N)
    (au : ∀ m∈I,‖a m‖≤1) (bu : ∀ n∈J,‖b n‖≤1)
    (fits : ∀ m∈I,∀ n∈J,0 < m * n ∧ Odd (m * n) ∧ m * n ≤ center)
    (tl : X/2≤(center:ℝ)/2) (tu : ((center:ℝ)+2*halfRadius width)/2≤X) :
    let r : ℝ := halfRadius width
    let eta := primeEta L
    ‖ScoreSieveOddTent.rectangle width center 1 I J a b‖ ≤
      r/2 * (10.05*(eta*sqrt (2*(4+log (N:ℝ)/2))*(M:ℝ)*sqrt N/r) +
        26*(eta*sqrt (16*sqrt 8)*(M:ℝ)^(5/4:ℝ)*(N:ℝ)^(3/2:ℝ)/(r*X^(1/4:ℝ))) +
        34*(eta*sqrt (32*sqrt 2)*X^(1/4:ℝ)*(M:ℝ)^(1/2:ℝ)*N/r^(5/4:ℝ))) := by
  intro r eta
  have rpNat : 0<halfRadius width := by unfold halfRadius; omega
  have rp : 0<r := by dsimp [r]; exact_mod_cast rpNat
  have eta0 : 0≤eta := by dsimp [eta,primeEta]; positivity
  have bound := prices (X:=X) (fold:=1) widthTwo (by decide) mp np xp I J a b
    long short (pure_prime_cauchy theta height mp I long marks)
    (show (J.card:ℝ)≤1*(N:ℝ) by simpa only [one_mul,Nat.cast_le] using jcard)
    zero_le_one au bu
    (fun m hm n hn => by simpa only [one_mul] using fits m hm n hn) (by simpa using tl) (by simpa using tu)
  change _ ≤ (r/2)*min (uniformPrice M N X (eta^2/M) 1 ((M:ℝ)*N/(2*(r/2))))
    (smallPrice M N X (eta^2/M) 1 ((M:ℝ)*N/(2*(r/2)))) at bound
  rw [show 2*(r/2)=r by ring] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left
    (by simpa only [mul_one] using price_physical mp np xp eta0 rp zero_le_one)
    (by positivity))

#print axioms pure_prime_cauchy
#print axioms pure_rectangle

end
end OppermannP2.PrefixPurePrice
