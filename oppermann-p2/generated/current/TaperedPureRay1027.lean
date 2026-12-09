import TaperedPurePhysical1027
import TaperedPureThin1027
import TaperedPureDiagonal1027
import PureMarkWeightedRay1077

/-! The actual signed pure-mark contribution for the tapered spatial
cap has a single uniform payment above the new anchor. -/

namespace OppermannP2.TaperedPureRay1027

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open ScoreSievePhysicalAxes (ordinarySet)
open EulerScoreLaw (law)
open ScoreSieveShiftedMass (triangularMean shiftWidth mean_add)
open HeadTailHighMarkRemainder (ordinaryAxis rankAt)
open TaperedPureSupport1027 (boxes primeAxis highContribution high_contribution_eq_boxes boxes_geometry)
open PureMarkWeightedBox1077 (capScoreBox)
open PureMarkWeightedTerms (boxPrice amplitude sum_full_with_diagonal)
open PureMarkEndpointPrices (Y Vscale positiveBudget inverseBudget thinBudget)
open TaperedPureScalar1027 (diagonalBudget)
open PrefixCrossedMomentsAudit (dyad)
open private dyad_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private mean_sum from OppermannP2.Analytic.HeadTail.PrefixAssemblyAudit
open private thin_normalize from PureMarkWeightedRay1077
open scoped Classical

noncomputable section

theorem pure_source_of_budget {n A B : ℕ} {terminal : ℕ → ℤ} {h V spatial budget : ℝ}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (wide : 2 ≤ B-A) (height : 988 ≤ h) (spatialLower : 0.498 ≤ spatial) (large : 3 ≤ cutoff n)
    (choices : ∀ q∈ordinarySet (reference n), ∃ w>0,(terminal q,w)∈law q)
    (scale : logReference n=h*log 2)
    (rad : 0.4949*dyad (h/2) ≤ (halfRadius (B-A):ℝ))
    (volume : 0.56 ≤ V*((31/250:ℝ)*logReference n))
    (payment : Vscale h*(diagonalBudget h+positiveBudget h+inverseBudget h+thinBudget h) ≤ budget) :
    |triangularMean (shiftWidth (logReference n)) (fun s =>
      ∑ a∈AdaptiveMarkedDepth.pureSource n s (2/5) (AdaptiveMarkedDepth.capAtSpatial spatial (logReference n)) terminal,
        OccupiedSupport.payoffAt n A B (2/5) terminal a)| ≤
      budget*((halfRadius (B-A):ℝ)*V) := by
  let L := logReference n
  let markCap := AdaptiveMarkedDepth.capAtSpatial spatial L
  change |triangularMean (shiftWidth L) (fun s => highContribution markCap n A B s terminal)| ≤ _
  let r : ℝ := halfRadius (B-A)
  let W := shiftWidth L
  let U := boxes markCap n terminal
  let T := U.filter (fun x => ¬x.2 < 4)
  let S := TaperedPureThin1027.thinBoxes markCap n terminal
  let F (x : Cell) (s : ℕ) := capScoreBox (B-A) A L (primeAxis n x.1) (ordinaryAxis n x.2)
    HeadTailHighMarkSupport.sign (rankAt terminal) markCap s
  have hL : 684 ≤ L := by
    change 684 ≤ logReference n
    rw [scale]
    linarith only [mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2)),
      Real.log_two_gt_d9]
  have lp : 0 < L := by linarith only [hL]
  have hp : 0 < h := by linarith only [height]
  have ref : reference n = dyad h := by
    unfold dyad
    rw [rpow_def_of_pos (by norm_num),mul_comm,←scale,exp_log (by positivity)]
  have identity : (fun s => highContribution markCap n A B s terminal) =
      (fun s => (∑ k∈S,F k s)+(∑ k∈T,F k s)) := by
    funext s
    rw [high_contribution_eq_boxes lp large choices]
    exact (sum_filter_add_sum_filter_not U (fun k => k.2<4) (fun k => F k s)).symm
  rw [identity,mean_add,mean_sum W T F]
  have thin := (TaperedPureThin1027.direct_on_ray (markCap:=markCap) hn ha wide large (by linarith only [hL])
    choices (terminal:=terminal)).trans (thin_normalize scale rad)
  have geo (x : Cell) (hx : x∈T) := boxes_geometry spatialLower lp large choices scale (mem_filter.mp hx).1
  have long (x : Cell) (hx : x∈T) : (x.1:ℝ) ≤ Y*h ∧ 0.4*h-1 ≤ (x.1:ℝ) := by
    exact ⟨by simpa only [Y,ScoreSieveMarked.lastHeight] using (geo x hx).2.2.2,
      by simpa only [show (2/5:ℝ)=0.4 by norm_num] using (geo x hx).2.2.1⟩
  have index (x : Cell) (hx : x∈T) : 0 < x.1 := by
    have positive : 0 < (x.1:ℝ) := by linarith only [height,(long x hx).2]
    exact_mod_cast positive
  have area (x : Cell) (hx : x∈T) : (x.1:ℝ)+x.2 ≤ 0.55*h :=
    by simpa only [show ScoreSieveMarked.grossHeight=0.55 by norm_num [ScoreSieveMarked.grossHeight]]
      using (geo x hx).1
  have tapered (x : Cell) (hx : x∈T) : 4*(x.1:ℝ)+x.2 ≤ (28/29+2*Y)*h :=
    by simpa only [Y,ScoreSieveMarked.lastHeight,show 2*ScoreSieveMarked.spatialHeight=28/29 by norm_num
      [ScoreSieveMarked.spatialHeight]] using (geo x hx).2.1
  have diagonal := TaperedPureDiagonal1027.diagonal_sum T height rad
    (fun x hx => ⟨index x hx,(long x hx).1⟩) tapered
  have thick : |∑ k∈T,triangularMean W (F k)| ≤ r*(diagonalBudget h+positiveBudget h+inverseBudget h) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
      (sum_full_with_diagonal T hp rad index long area diagonal))
    intro x hx
    have price := TaperedPurePhysical1027.weighted_box_mean theta hn ha hab hb wide height spatialLower large choices
      scale (mem_filter.mp hx).1 (by have := (mem_filter.mp hx).2; omega)
    simpa only [W,F,L,markCap,r,boxPrice,amplitude,scale,ref,
      show ScoreSieveMarked.richert=(263/125:ℝ) by norm_num [ScoreSieveMarked.richert],
      show (1-(263/125:ℝ)*0.4)=0.1584 by norm_num] using price
  let C := diagonalBudget h+positiveBudget h+inverseBudget h+thinBudget h
  have Vscale0 : 0 < Vscale h := by unfold Vscale; rw [←scale]; positivity
  have paid : 1 ≤ V*Vscale h := by
    rw [show Vscale h=((31/250:ℝ)*logReference n)/0.56 by unfold Vscale; rw [←scale]; ring,
      ←mul_div_assoc]
    exact (one_le_div (by norm_num : (0:ℝ)<0.56)).mpr volume
  have Vp : 0 < V := pos_of_mul_pos_left (zero_lt_one.trans_le paid) Vscale0.le
  have split : |triangularMean W (fun s => ∑ k∈S,F k s)+∑ k∈T,triangularMean W (F k)| ≤ r*C := by
    exact (abs_add_le _ _).trans ((add_le_add thin thick).trans_eq (by unfold C; ring))
  have cost0 : 0 ≤ r*C := (abs_nonneg _).trans split
  refine split.trans ?_
  calc
    _ ≤ (r*C)*(V*Vscale h) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left paid cost0
    _ = (Vscale h*C)*(r*V) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right payment (by positivity)

theorem pure_source_on_ray {n A B : ℕ} {terminal : ℕ → ℤ} {h V : ℝ}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (wide : 2 ≤ B-A) (height : 1027 ≤ h) (large : 3 ≤ cutoff n)
    (choices : ∀ q∈ordinarySet (reference n), ∃ w>0,(terminal q,w)∈law q)
    (scale : logReference n=h*log 2)
    (rad : 0.4949*dyad (h/2) ≤ (halfRadius (B-A):ℝ))
    (volume : 0.56 ≤ V*((31/250:ℝ)*logReference n)) :
    |triangularMean (shiftWidth (logReference n)) (fun s =>
      ∑ a∈AdaptiveMarkedDepth.pureSource n s (2/5) (AdaptiveMarkedDepth.cap (logReference n)) terminal,
        OccupiedSupport.payoffAt n A B (2/5) terminal a)| ≤
      0.001033*((halfRadius (B-A):ℝ)*V) := by
  refine pure_source_of_budget theta hn ha hab hb wide (by linarith only [height]) le_rfl
    large choices scale rad volume ?_
  simp only [mul_add]
  linarith only [TaperedPureScalar1027.diagonal_cap height,TaperedPureScalar1027.positive_cap height,
    TaperedPureScalar1027.inverse_cap height,TaperedPureScalar1027.thin_cap height]

theorem pure_source_on_ray_1000 {n A B : ℕ} {terminal : ℕ → ℤ} {h V : ℝ}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (wide : 2 ≤ B-A) (height : 1000 ≤ h) (large : 3 ≤ cutoff n)
    (choices : ∀ q∈ordinarySet (reference n), ∃ w>0,(terminal q,w)∈law q)
    (scale : logReference n=h*log 2)
    (rad : 0.4949*dyad (h/2) ≤ (halfRadius (B-A):ℝ))
    (volume : 0.56 ≤ V*((31/250:ℝ)*logReference n)) :
    |triangularMean (shiftWidth (logReference n)) (fun s =>
      ∑ a∈AdaptiveMarkedDepth.pureSource n s (2/5)
          (AdaptiveMarkedDepth.capAtSpatial 0.49895 (logReference n)) terminal,
        OccupiedSupport.payoffAt n A B (2/5) terminal a)| ≤
      0.001348*((halfRadius (B-A):ℝ)*V) := by
  refine pure_source_of_budget theta hn ha hab hb wide (le_trans (by norm_num) height) (by norm_num)
    large choices scale rad volume ?_
  simp only [mul_add]
  linarith only [TaperedPureScalar1027.diagonal_cap_1000 height,TaperedPureScalar1027.positive_cap_1000 height,
    TaperedPureScalar1027.inverse_cap_1000 height,TaperedPureScalar1027.thin_cap_1000 height]

#print axioms pure_source_on_ray_1000
#print axioms pure_source_on_ray

end
end OppermannP2.TaperedPureRay1027
