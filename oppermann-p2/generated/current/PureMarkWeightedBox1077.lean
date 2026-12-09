import PureMarkPhysical1230
import ShiftedIdentityTensor

/-! Apply the weighted odd tent to the physical prime rectangle with
its own mark amplitude and a separate cutoff for each short row. -/

namespace OppermannP2.PureMarkWeightedBox1077

open Real Finset
open LegendreP2.DyadicPrimeMass (Theta4)
open MonotoneHighMarkBoxAudit (scoreBox)
open MonotoneHighMarkScoreAudit (marked_antitone)
open ScoreSievePhysical (markedPrimes mem_markedPrimes markWeight markWeight_bounds)
open ScoreSieveLevels (marked)
open PureMarkRay1230 (eta)
open ShiftedIdentityTensor (weightedEnergyPrice)

noncomputable section

def capScoreBox (windowWidth center : ℕ) (L : ℝ) (I J : Finset ℕ) (sign : ℕ → ℝ)
    (rankAt level : ℕ → ℕ) (shift : ℕ) : ℝ :=
  ∑ p ∈ I, ∑ d ∈ J, if rankAt d ≤ level p-shift then
    (-markWeight L p)*sign d*ScoreSieveOddTent.discrepancy windowWidth center (p*d) else 0

theorem cap_score_box_price (theta : Theta4) {L X b w : ℝ} (lp : 0 < L)
    (bc : 100 ≤ b*L) (wp : 0 < w) (xp : 0 < X)
    {windowWidth center P N : ℕ} (widthTwo : 2 ≤ windowWidth)
    (pp : 0 < P) (size : 16 ≤ N) (even : Even N)
    (I J : Finset ℕ) (sign : ℕ → ℝ) (rankAt level : ℕ → ℕ) (shift : ℕ)
    (decreases : ∀ p q : ℕ, 0 < p → p ≤ q → level q ≤ level p)
    (long : I ⊆ Ico (2*P) (4*P)) (longOdd : ∀ p ∈ I, Odd p)
    (short : ∀ d ∈ J, N ≤ d ∧ d < 2*N ∧ Odd d)
    (marks : ∀ p ∈ I, p ∈ markedPrimes L ∧ b*L ≤ log (p:ℝ))
    (amplitude : ∀ p ∈ I, markWeight L p ≤ w)
    (density : (J.card:ℝ) ≤ (1/2:ℝ)*N)
    (signNorm : ∀ d ∈ J, |sign d| ≤ 1)
    (fits : ∀ p ∈ I, ∀ d ∈ J, 0 < p*d ∧ Odd (p*d) ∧ p*d ≤ center)
    (tl : X/4 ≤ (center:ℝ)/2) (tu : ((center:ℝ)+2*halfRadius windowWidth)/2 ≤ X/2) :
    let r := (halfRadius windowWidth:ℝ)
    |capScoreBox windowWidth center L I J sign rankAt level shift| ≤
      w*weightedEnergyPrice P N X r (1/2) (eta b L ^ 2/(2*P)) := by
  intro r
  let M : ℕ := 2*P
  let E := eta b L
  have posM : (0:ℝ) < M := by dsimp [M]; positivity
  have mp : 0 < M := by dsimp [M]; positivity
  have longM : I ⊆ Ico M (2*M) := by
    simpa only [M, ← Nat.mul_assoc, show 2*2 = (4:ℕ) by decide] using long
  have energy : (∑ p ∈ I,1/(p:ℝ)^2) ≤ E^2/M := by
    have raw := PrimeReciprocalSquare.sum_le posM bc theta I (fun p hp => by
      have hwin := mem_Ico.mp (longM hp)
      refine ⟨(mem_markedPrimes.mp (marks p hp).1).1, ?_, ?_, (marks p hp).2⟩
      · exact_mod_cast hwin.1
      · exact_mod_cast hwin.2.le)
    dsimp [E,eta]
    rw [sq_sqrt (by positivity : (0:ℝ) ≤ 0.501/(b*L))]
    exact raw.trans_eq (by rw [div_div,mul_comm])
  have pointwise (d : ℕ) : ∃ c ≤ 2*M, ∀ p ∈ Ico M (2*M),
      rankAt d ≤ level p-shift ↔ p < c := by
    apply MonotoneGateCauchyAudit.exists_cutoff (fun p => rankAt d ≤ level p-shift)
    intro p hp q hq pq accepted
    exact accepted.trans (Nat.sub_le_sub_right (decreases p q (mp.trans_le (mem_Ico.mp hp).1) pq) shift)
  choose stop hstop using pointwise
  let a (p : ℕ) : ℂ := ((-markWeight L p / w : ℝ):ℂ)
  let c (d : ℕ) : ℂ := (sign d : ℂ)
  have au (p : ℕ) (hp : p ∈ I) : ‖a p‖ ≤ 1 := by
    have pWeight := (markWeight_bounds lp (marks p hp).1).1
    dsimp [a]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos pWeight, abs_of_pos wp]
    exact (div_le_one wp).mpr (amplitude p hp)
  let R := MonotoneGateBlockFourierAudit.rectangle windowWidth center 1 I J a c stop
  have raw := WeightedOddTent.rectangle_price (fold:=1) (X:=X/2) widthTwo (by decide)
    pp size even (by positivity) I J a c stop long longOdd short energy density
    (by norm_num : (0:ℝ) ≤ 1/2) au
    (fun d hd => by simpa [c,Complex.norm_real,Real.norm_eq_abs] using signNorm d hd)
    (fun p hp d hd => by simpa only [one_mul] using fits p hp d hd)
    (by simpa using
      (show (X/2)/2 ≤ (center:ℝ)/2 by convert tl using 1; ring))
    (by simpa using tu)
  dsimp only at raw
  have radius : 2*((halfRadius windowWidth:ℝ)/2) = ↑(halfRadius windowWidth) := by ring
  have cap : ‖R‖ ≤ weightedEnergyPrice P N X r (1/2) (E^2/M) := by
    simpa only [R, r, M, weightedEnergyPrice, mul_one, Nat.cast_ofNat, radius, mul_assoc] using raw
  have readback : (capScoreBox windowWidth center L I J sign rankAt level shift : ℂ) = (w:ℂ)*R := by
    unfold capScoreBox R MonotoneGateBlockFourierAudit.rectangle
    push_cast
    simp_rw [mul_sum,one_mul]
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro d _
    have test := (hstop d).2 p (longM hp)
    by_cases pass : p < stop d
    · simp only [MonotoneGateBlockFourierAudit.gatedCoeff, ite_eq_left pass,
        ite_eq_left (test.mpr pass), a, c]
      push_cast
      have wn : (w:ℂ) ≠ 0 := by exact_mod_cast wp.ne'
      field_simp [wn]
    · have fail : ¬rankAt d ≤ level p - shift := fun h => pass (test.mp h)
      simp [MonotoneGateBlockFourierAudit.gatedCoeff, pass, fail]
  have norm_w : ‖(w:ℂ)‖=w := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos wp]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, readback, norm_mul, norm_w]
  exact mul_le_mul_of_nonneg_left (by simpa only [M,E,Nat.cast_mul,Nat.cast_ofNat] using cap) wp.le

theorem score_box_price (theta : Theta4) {L X b w : ℝ} (lp : 0 < L)
    (bc : 100 ≤ b*L) (wp : 0 < w) (xp : 0 < X)
    {windowWidth center P N : ℕ} (widthTwo : 2 ≤ windowWidth)
    (pp : 0 < P) (size : 16 ≤ N) (even : Even N)
    (I J : Finset ℕ) (sign : ℕ → ℝ) (rankAt : ℕ → ℕ) (shift : ℕ)
    (long : I ⊆ Ico (2*P) (4*P)) (longOdd : ∀ p ∈ I, Odd p)
    (short : ∀ d ∈ J, N ≤ d ∧ d < 2*N ∧ Odd d)
    (marks : ∀ p ∈ I, p ∈ markedPrimes L ∧ b*L ≤ log (p:ℝ))
    (amplitude : ∀ p ∈ I, markWeight L p ≤ w)
    (density : (J.card:ℝ) ≤ (1/2:ℝ)*N)
    (signNorm : ∀ d ∈ J, |sign d| ≤ 1)
    (fits : ∀ p ∈ I, ∀ d ∈ J, 0 < p*d ∧ Odd (p*d) ∧ p*d ≤ center)
    (tl : X/4 ≤ (center:ℝ)/2) (tu : ((center:ℝ)+2*halfRadius windowWidth)/2 ≤ X/2) :
    let r := (halfRadius windowWidth:ℝ)
    |scoreBox windowWidth center L I J sign rankAt shift| ≤
      w*weightedEnergyPrice P N X r (1/2) (eta b L ^ 2/(2*P)) :=
  cap_score_box_price theta lp bc wp xp widthTwo pp size even I J sign rankAt (marked L) shift
    (fun _ _ => marked_antitone lp) long longOdd short marks amplitude density signNorm fits tl tu

#print axioms cap_score_box_price
#print axioms score_box_price

end
end OppermannP2.PureMarkWeightedBox1077
