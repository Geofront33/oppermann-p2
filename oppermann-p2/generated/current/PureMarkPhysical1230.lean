import PureMarkRay1230
import PrimeReciprocalSquare

/-! The pure-prime rectangle with a variable lower cutoff. -/
namespace OppermannP2.PureMarkPhysical1230

open Real Finset
open LegendreP2.DyadicPrimeMass (Theta4)
open MonotoneHighMarkBoxAudit (scoreBox)
open MonotoneHighMarkScoreAudit (exists_rank_cutoffs)
open ScoreSievePhysical (markedPrimes mem_markedPrimes markWeight markWeight_bounds)
open ScoreSieveLevels (marked)
open PureMarkBox1398 (physical pureDiagonal pureNonzero)
open PureMarkRay1230 (eta)

noncomputable section

private theorem mark_weight {L b : ℝ} (lp : 0 < L) (boundary : 0.4444 ≤ b) {p : ℕ}
    (hp : p ∈ markedPrimes L) (high : b*L ≤ log (p:ℝ)) :
    0 < markWeight L p ∧ markWeight L p ≤ 0.065 := by
  refine ⟨(markWeight_bounds lp hp).1,?_⟩
  have lower := boundary.trans ((le_div_iff₀ lp).mpr high)
  have debit := mul_le_mul_of_nonneg_left lower
    (show 0 ≤ ScoreSieveMarked.richert by norm_num [ScoreSieveMarked.richert])
  unfold markWeight
  rw [mul_div_assoc]
  norm_num [ScoreSieveMarked.richert] at debit ⊢
  linarith only [debit]

theorem score_box (theta : Theta4) {L X b : ℝ} (lp : 0 < L)
    (bc : 100 ≤ b*L) (boundary : 0.4444 ≤ b) (xp : 0 < X)
    {windowWidth center M N : ℕ} (widthTwo : 2 ≤ windowWidth) (mp : 0 < M) (np : 0 < N)
    (I J : Finset ℕ) (sign : ℕ → ℝ) (rankAt : ℕ → ℕ) (shift : ℕ)
    (long : I ⊆ Ico M (2*M)) (short : ∀ d∈J, N≤d ∧ d<2*N ∧ Odd d)
    (marks : ∀ p∈I, p∈markedPrimes L ∧ b*L≤log (p:ℝ)) (jcard : J.card ≤ N)
    (signNorm : ∀ d∈J, |sign d|≤1)
    (fits : ∀ p∈I, ∀ d∈J, 0<p*d ∧ Odd (p*d) ∧ p*d≤center)
    (tl : X/2≤(center:ℝ)/2) (tu : ((center:ℝ)+2*halfRadius windowWidth)/2≤X) :
    let r := (halfRadius windowWidth:ℝ)
    |scoreBox windowWidth center L I J sign rankAt shift| ≤
      0.065*(r/2*eta b L*(pureDiagonal M N r/2+3*pureNonzero M N X r)) := by
  intro r
  have rn : 0 < halfRadius windowWidth := by unfold halfRadius; omega
  have rp : 0 < r := by dsimp [r]; exact_mod_cast rn
  let E := eta b L
  have E0 : 0 ≤ E := sqrt_nonneg _
  have posM : (0:ℝ)<M := by exact_mod_cast mp
  have energy : (∑ p∈I,1/(p:ℝ)^2) ≤ E^2/M := by
    have raw := PrimeReciprocalSquare.sum_le posM bc theta I (fun p hp => by
      have hwin := mem_Ico.mp (long hp)
      refine ⟨(mem_markedPrimes.mp (marks p hp).1).1,?_,?_,(marks p hp).2⟩
      · exact_mod_cast hwin.1
      · exact_mod_cast hwin.2.le)
    dsimp [E,eta]
    rw [sq_sqrt (by positivity : (0:ℝ)≤0.501/(b*L))]
    exact raw.trans_eq (by rw [div_div,mul_comm])
  obtain ⟨stop,hstop⟩ := exists_rank_cutoffs (T:=2*M) mp lp rankAt shift
  let a (p : ℕ) : ℂ := ((-markWeight L p / 0.065 : ℝ):ℂ)
  let c (d : ℕ) : ℂ := (sign d : ℂ)
  have au (p : ℕ) (hp : p∈I) : ‖a p‖ ≤ 1 := by
    obtain ⟨lo,hi⟩ := mark_weight lp boundary (marks p hp).1 (marks p hp).2
    dsimp [a]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_neg,
      abs_of_pos lo,abs_of_pos (by norm_num : (0:ℝ)<0.065)]
    exact (div_le_one (by norm_num)).mpr hi
  let R := MonotoneGateBlockFourierAudit.rectangle windowWidth center 1 I J a c stop
  have raw := ImprovedFrequencyTent.prices (X:=X) (fold:=1) widthTwo (by decide) mp np xp
    I J a c stop long short energy
    (show (J.card:ℝ) ≤ 1*(N:ℝ) by simpa only [one_mul,Nat.cast_le] using jcard)
    zero_le_one au (fun d hd => by simpa [c,Complex.norm_real,Real.norm_eq_abs] using signNorm d hd)
    (fun m hm n hn => by simpa only [one_mul] using fits m hm n hn) (by simpa using tl) (by simpa using tu)
  change ‖R‖ ≤ (r/2)*min
    (ImprovedFrequencyTent.uniformPrice M N X (E^2/M) 1 ((M:ℝ)*N/(2*(r/2))))
    (ImprovedFrequencyTent.smallPrice M N X (E^2/M) 1 ((M:ℝ)*N/(2*(r/2)))) at raw
  rw [show 2*(r/2)=r by ring] at raw
  have cap := raw.trans (mul_le_mul_of_nonneg_left (physical mp np xp E0 rp) (by positivity : 0 ≤ r/2))
  have readback : (scoreBox windowWidth center L I J sign rankAt shift : ℂ) = (0.065:ℂ)*R := by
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
        ite_eq_left (test.mpr pass),a,c]
      push_cast
      ring
    · have fail : ¬rankAt d ≤ marked L p-shift := fun h => pass (test.mp h)
      simp [MonotoneGateBlockFourierAudit.gatedCoeff,pass,fail]
  rw [← Real.norm_eq_abs,← Complex.norm_real,readback,norm_mul,
    show ‖(0.065:ℂ)‖=0.065 by norm_num]
  exact mul_le_mul_of_nonneg_left (cap.trans_eq (by ring)) (by norm_num)

#print axioms score_box

end
end OppermannP2.PureMarkPhysical1230
