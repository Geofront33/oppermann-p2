import PureMarkBox1398

/-! Connect the new price to the existing monotone-coded high-mark rectangle. -/
namespace OppermannP2.PureMarkPhysical1398

open Real Finset
open LegendreP2.DyadicPrimeMass (Theta4)
open MonotoneHighMarkBoxAudit (scoreBox highPrimeEta)
open MonotoneHighMarkScoreAudit (exists_rank_cutoffs mark_weight_at_4455)
open ScoreSievePhysical (markedPrimes mem_markedPrimes markWeight)
open ScoreSieveLevels (marked)
open PureMarkBox1398 (physical pureDiagonal pureNonzero)
open PrefixCrossedConstantsAudit

noncomputable section

private theorem prime_energy (theta : Theta4) {L : ℝ} (height : 968 ≤ L)
    {M : ℕ} (mp : 0 < M) (I : Finset ℕ) (box : I⊆Ico M (2*M))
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
  have density := ScoreSieveCofactorPrimeCount.dyadic_prime_count theta m qlog I
    (fun p hp => ⟨(marks p hp).1,by exact_mod_cast (mem_Ico.mp (box hp)).1,
      by exact_mod_cast (mem_Ico.mp (box hp)).2.le⟩)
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

theorem score_box (theta : Theta4) {L X : ℝ} (height : 968 ≤ L) (xp : 0<X)
    {windowWidth center M N : ℕ} (widthTwo : 2 ≤ windowWidth) (mp : 0<M) (np : 0<N)
    (I J : Finset ℕ) (sign : ℕ → ℝ) (rankAt : ℕ → ℕ) (shift : ℕ)
    (long : I⊆Ico M (2*M)) (short : ∀ d∈J,N≤d ∧ d<2*N ∧ Odd d)
    (marks : ∀ p∈I,p ∈ markedPrimes L ∧ exp (0.4455*L) ≤ (p:ℝ)) (jcard : J.card≤N)
    (signNorm : ∀ d∈J, |sign d| ≤ 1)
    (fits : ∀ p∈I,∀ d∈J,0 < p*d ∧ Odd (p*d) ∧ p*d≤center)
    (tl : X/2 ≤ (center:ℝ)/2) (tu : ((center:ℝ)+2*halfRadius windowWidth)/2≤X) :
    let r := (halfRadius windowWidth:ℝ)
    |scoreBox windowWidth center L I J sign rankAt shift| ≤
      0.063*(r/2*highPrimeEta L*(pureDiagonal M N r/2+3*pureNonzero M N X r)) := by
  intro r
  have lp : 0 < L := by linarith only [height]
  have rn : 0 < halfRadius windowWidth := by unfold halfRadius; omega
  have rp : 0 < r := by dsimp [r]; exact_mod_cast rn
  let eta := highPrimeEta L
  have eta0 : 0 ≤ eta := sqrt_nonneg _
  have energy : (∑ p∈I,1/(p:ℝ)^2) ≤ eta^2/M :=
    prime_energy theta height mp I long
      (fun p hp => ⟨(mem_markedPrimes.mp (marks p hp).1).1,(marks p hp).2⟩)
  obtain ⟨stop,hstop⟩ := exists_rank_cutoffs (T:=2*M) mp lp rankAt shift
  let a (p : ℕ) : ℂ := ((-markWeight L p / 0.063 : ℝ):ℂ)
  let b (d : ℕ) : ℂ := (sign d : ℂ)
  have au (p : ℕ) (hp : p ∈ I) : ‖a p‖ ≤ 1 := by
    obtain ⟨lo,hi⟩ := mark_weight_at_4455 lp (marks p hp).1 (marks p hp).2
    dsimp [a]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_neg,
      abs_of_pos lo,abs_of_pos (by norm_num : (0:ℝ)<0.063)]
    exact (div_le_one (by norm_num)).mpr hi
  let R := MonotoneGateBlockFourierAudit.rectangle windowWidth center 1 I J a b stop
  have raw := ImprovedFrequencyTent.prices (X:=X) (fold:=1) widthTwo (by decide) mp np xp
    I J a b stop long short energy
    (show (J.card:ℝ) ≤ 1*(N:ℝ) by simpa only [one_mul,Nat.cast_le] using jcard)
    zero_le_one au (fun d hd => by simpa [b,Complex.norm_real,Real.norm_eq_abs] using signNorm d hd)
    (fun m hm n hn => by simpa only [one_mul] using fits m hm n hn) (by simpa using tl) (by simpa using tu)
  change ‖R‖ ≤ (r/2)*min
    (ImprovedFrequencyTent.uniformPrice M N X (eta^2/M) 1 ((M:ℝ)*N/(2*(r/2))))
    (ImprovedFrequencyTent.smallPrice M N X (eta^2/M) 1 ((M:ℝ)*N/(2*(r/2)))) at raw
  rw [show 2*(r/2)=r by ring] at raw
  have cap := raw.trans (mul_le_mul_of_nonneg_left (physical mp np xp eta0 rp) (by positivity : 0 ≤ r/2))
  have readback : (scoreBox windowWidth center L I J sign rankAt shift : ℂ) = (0.063:ℂ)*R := by
    unfold scoreBox R MonotoneGateBlockFourierAudit.rectangle
    push_cast
    simp_rw [mul_sum,one_mul]
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro d _
    have test := (hstop d).2 p (long hp)
    by_cases pass : p < stop d
    · simp only [MonotoneGateBlockFourierAudit.gatedCoeff,ite_eq_left pass,
        ite_eq_left (test.mpr pass),a,b]
      push_cast
      ring
    · have fail : ¬rankAt d ≤ marked L p-shift := fun h => pass (test.mp h)
      simp [MonotoneGateBlockFourierAudit.gatedCoeff,pass,fail]
  rw [← Real.norm_eq_abs,← Complex.norm_real,readback,norm_mul,
    show ‖(0.063:ℂ)‖=0.063 by norm_num]
  exact mul_le_mul_of_nonneg_left (cap.trans_eq (by ring)) (by norm_num)

#print axioms score_box

end
end OppermannP2.PureMarkPhysical1398
