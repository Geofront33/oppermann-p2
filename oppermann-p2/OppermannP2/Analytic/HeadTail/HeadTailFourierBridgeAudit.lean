import OppermannP2.Analytic.HeadTail.HeadTailBudgetPartsAudit
import OppermannP2.Analytic.HeadTail.HeadTailExceptionalAudit
import OppermannP2.Analytic.HeadTail.HeadTailScalarBridgeAudit

/-! Direct counting discharges the tiny and unit-short boxes. Only the
nonunit Fourier boxes enter the two-axis scalar budget. -/

namespace OppermannP2.HeadTailFourierBridge

open Finset Real ScoreSieveShiftedMass
open TentTailCount (reference logReference cutoff)
open HeadTailExceptional (fourierBoxes tiny_on_ray whole_on_ray sum_three_box_classes tinyScalar wholeScalar)
open HeadTailLowFootprint (height2)
open HeadTailLowPartition (boxContribution)
open ScoreSievePhysicalAxes (ordinarySet)
open HeadTailAddresses (addressSize)
open ScoreSieveWordMasks (comparisonCost)
open PrefixCrossedMomentsAudit (dyad)
open private height2_log from OppermannP2.Analytic.HeadTail.HeadTailLowFootprintAudit
open private reference_dyad from OppermannP2.Analytic.HeadTail.HeadTailIdentityPriceAudit
open private dyad_pos dyad_rpow from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private lambda from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit

noncomputable section

def FourierPriceBound (n A B : ℕ) : Prop :=
  let h := height2 n
  let L := logReference n
  let r : ℝ := halfRadius (B-A)
  let J := comparisonCost (addressSize n)
  ∀ terminal, (∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈EulerScoreLaw.law p) →
    (∑ k∈fourierBoxes n terminal, |triangularMean (shiftWidth L) (fun s => boxContribution n A B s terminal k)|) ≤
      (r/L)*(HeadTailBudgetParts.identityTail h J+HeadTailBudgetParts.foldedTail h J+HeadTailBudgetParts.singleton h J)

private theorem wholeScalar_le {h : ℝ} (h0 : 0 ≤ h) : wholeScalar h ≤ HeadTailBudgetParts.whole h := by
  have lp := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  unfold HeadTailBudgetParts.whole
  have p0 : 0 ≤ HeadTailLowScalar.positiveMultiplier h := by
    unfold HeadTailLowScalar.positiveMultiplier
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 lp))
      (sqrt_nonneg _)) (rpow_nonneg (by norm_num [lambda]) _)
  have u0 : 0 ≤ HeadTailLowScalar.inverseMultiplier h := by
    unfold HeadTailLowScalar.inverseMultiplier
    exact mul_nonneg (div_nonneg (by norm_num) (by norm_num [lambda])) (mul_nonneg h0 lp)
  have p := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2*0.896*3.41422) p0) (dyad_pos (-0.15205*h)).le
  have u := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2*0.896*1.72548) u0) (dyad_pos (-0.192625*h)).le
  exact (le_add_of_nonneg_right p).trans (le_add_of_nonneg_right u)

theorem ray_parameters {n A B : ℕ} (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B)
    (hb : B ≤ n^2+2*n) (height : 1000 ≤ logReference n)
    (length : 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ)) :
    0 < reference n ∧ 2 ≤ B-A ∧ 3 ≤ cutoff n ∧
      0.4851*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ) := by
  obtain ⟨xp,wide,_,_,radius⟩ := ScoreSieveReduction.window_parameters_at_1000 hn ha hab hb height length
  have root : sqrt (reference n) = dyad (height2 n/2) := by
    rw [reference_dyad xp (height2_log n).symm,sqrt_eq_rpow,dyad_rpow]
    congr 1
    ring
  rw [root] at radius
  have large : 3 ≤ cutoff n := by
    have raw : (3:ℝ) ≤ (31/250:ℝ)*logReference n+1 := by linarith only [height]
    exact raw.trans (add_one_le_exp _)
  exact ⟨xp,wide,large,radius⟩

theorem box_price_of_fourier {n A B : ℕ} (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B)
    (hb : B ≤ n^2+2*n) (height : 1000 ≤ logReference n)
    (length : 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (fourier : FourierPriceBound n A B) : HeadTailScalarBridge.BoxPriceBound n A B := by
  obtain ⟨_,wide,large,radius⟩ := ray_parameters hn ha hab hb height length
  let L := logReference n
  let h := height2 n
  let r : ℝ := halfRadius (B-A)
  let J := comparisonCost (addressSize n)
  have lp : 0 < L := by dsimp [L]; linarith only [height]
  have h0 : 0 ≤ h := div_nonneg lp.le (log_nonneg (by norm_num))
  have factor0 : 0 ≤ r/L := div_nonneg (by unfold r; positivity) lp.le
  intro terminal choices
  have tiny := tiny_on_ray hn ha wide large height choices radius
  have whole := whole_on_ray hn ha wide large height choices radius
  rw [sum_three_box_classes]
  have sumLe := add_le_add (add_le_add tiny (whole.trans
    (mul_le_mul_of_nonneg_left (wholeScalar_le h0) factor0))) (fourier terminal choices)
  apply sumLe.trans_eq
  change r/L*tinyScalar h+r/L*HeadTailBudgetParts.whole h+
      r/L*(HeadTailBudgetParts.identityTail h J+HeadTailBudgetParts.foldedTail h J+HeadTailBudgetParts.singleton h J) =
    r/L*HeadTailLowScalar.scalarPrice (L/log 2) J
  rw [show L/log 2 = h from rfl, HeadTailBudgetParts.scalar_eq_parts,
    show tinyScalar h = HeadTailBudgetParts.tiny h from rfl]
  ring

theorem holdsAt_of_fourier_price (payment : ∀ {n A B : ℕ},
    2 ≤ n → n^2 ≤ A → A < B → B ≤ n^2+2*n → 1000 ≤ logReference n →
    0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ) → FourierPriceBound n A B)
    {n : ℕ} (start : 2^1956 ≤ (n^2+2*n)^4) : HoldsAt n := by
  apply HeadTailScalarBridge.holdsAt_of_box_price _ start
  intro k A B hk ha hab hb height length
  exact box_price_of_fourier hk ha hab.le hb height length (payment hk ha hab hb height length)

#print axioms box_price_of_fourier
#print axioms holdsAt_of_fourier_price

end
end OppermannP2.HeadTailFourierBridge
