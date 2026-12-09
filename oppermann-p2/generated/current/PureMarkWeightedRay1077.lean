import PureMarkThin1077
import PureMarkWeightedTerms
import Batteries.Tactic.OpenPrivate

/-! The actual pure-mark contribution on the uniform height ray. -/

namespace OppermannP2.PureMarkWeightedRay1077

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open ScoreSievePhysicalAxes (ordinarySet)
open EulerScoreLaw (law)
open ScoreSievePhysical (mem_markedPrimes)
open ScoreSieveShiftedMass (triangularMean shiftWidth mean_add)
open HeadTailHighMarkRemainder (ordinaryAxis boxIndex rankAt)
open MonotoneHighMarkBoxAudit (scoreBox)
open PureMarkSupport1230 (boxes pairs pairs_read primeAxis highContribution high_contribution_eq_boxes)
open PureMarkEndpointPrices PureMarkWeightedTerms
open PrefixCrossedMomentsAudit (dyad)
open private dyad_pos dyad_add pow_dyad from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private mean_sum from OppermannP2.Analytic.HeadTail.PrefixAssemblyAudit
open scoped Classical

noncomputable section

private theorem actual_long {n : ℕ} {terminal : ℕ → ℤ} {h : ℝ}
    (lp : 0 < logReference n) (large : 3 ≤ cutoff n) (scale : logReference n=h*log 2)
    {x : Cell} (hit : x∈boxes n 0.4 terminal) :
    0 < x.1 ∧ (x.1:ℝ) ≤ Y*h ∧ 0.4*h-1 ≤ (x.1:ℝ) := by
  obtain ⟨⟨d,p⟩,mem,rfl⟩ := mem_image.mp hit
  obtain ⟨_,mark,lower,_⟩ := pairs_read lp (by norm_num : (0:ℝ)≤0.4) large mem
  obtain ⟨prime,_,upper⟩ := mem_markedPrimes.mp mark
  have pair := (Nat.log2_eq_iff prime.ne_zero).mp (rfl : p.log2=p.log2)
  have l2 := log_pos (by norm_num : (1:ℝ)<2)
  have l1 : (p.log2:ℝ)*log 2 ≤ log (p:ℝ) := by
    rw [←log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast pair.1)
  have l3 : log (p:ℝ) ≤ Y*logReference n := by
    have edge := log_le_log (by exact_mod_cast prime.pos : (0:ℝ)<p) upper.le
    rwa [log_exp,show ScoreSieveMarked.lastHeight=Y by norm_num [ScoreSieveMarked.lastHeight,Y]] at edge
  have l4 : log (p:ℝ) < ((p.log2:ℝ)+1)*log 2 := by
    rw [←Nat.cast_add_one,←log_pow]
    exact log_lt_log (by exact_mod_cast prime.pos) (by exact_mod_cast pair.2)
  change 0 < p.log2 ∧ (p.log2:ℝ) ≤ Y*h ∧ 0.4*h-1 ≤ (p.log2:ℝ)
  refine ⟨?_,(mul_le_mul_iff_right₀ l2).mp ?_,(mul_le_mul_iff_right₀ l2).mp ?_⟩
  · by_contra! h
    have zero : p.log2=0 := Nat.eq_zero_of_le_zero h
    have below := pair.2
    rw [zero] at below
    norm_num at below
    have two := prime.two_le
    omega
  · rw [scale] at l3
    simpa only [mul_assoc,mul_comm,mul_left_comm] using l1.trans l3
  · rw [scale] at lower
    nlinarith only [lower,l4]

private theorem thin_normalize {L h r : ℝ} (scale : L=h*log 2)
    (rad : 0.4949*dyad (h/2) ≤ r) :
    (16*exp (ScoreSieveMarked.lastHeight*L))^2/(2*r) ≤ r*thinBudget h := by
  have rp : 0 < r := (mul_pos (by norm_num) (dyad_pos _)).trans_le rad
  have q := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ)≤0.4949) (dyad_pos (h/2)).le) rad 2
  rw [mul_pow,pow_dyad] at q
  simp only [Nat.cast_ofNat] at q
  rw [show h/2*2=h by ring] at q
  have ex : exp (ScoreSieveMarked.lastHeight*L)=dyad (Y*h) := by
    rw [scale,show ScoreSieveMarked.lastHeight=Y by norm_num [ScoreSieveMarked.lastHeight,Y]]
    unfold dyad
    rw [rpow_def_of_pos (by norm_num)]
    congr 1
    ring
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2*r)).mpr
  rw [ex,mul_pow,pow_dyad]
  simp only [Nat.cast_ofNat]
  have m := mul_le_mul_of_nonneg_right q (dyad_pos ((2*Y-1)*h)).le
  have ident : dyad h*dyad ((2*Y-1)*h) = dyad (Y*h*2) := by
    rw [←dyad_add]
    congr 1
    ring
  calc
    _ = 256*(dyad h*dyad ((2*Y-1)*h)) := by rw [ident]; norm_num
    _ = (256/(0.4949:ℝ)^2)*((0.4949:ℝ)^2*dyad h*dyad ((2*Y-1)*h)) := by ring
    _ ≤ (256/(0.4949:ℝ)^2)*(r^2*dyad ((2*Y-1)*h)) := mul_le_mul_of_nonneg_left m (by norm_num)
    _ = _ := by unfold thinBudget; ring

/-- A single pure-mark penalty at the independently moved .4 mark split. -/
theorem high_on_ray {n A B : ℕ} {terminal : ℕ → ℤ} {h V : ℝ}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (wide : 2 ≤ B-A) (height : 1077 ≤ h) (large : 3 ≤ cutoff n)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈law q)
    (scale : logReference n=h*log 2)
    (rad : 0.4949*dyad (h/2) ≤ (halfRadius (B-A):ℝ))
    (volume : 0.56 ≤ V*((31/250:ℝ)*logReference n)) :
    |triangularMean (shiftWidth (logReference n)) (fun s => highContribution n A B s 0.4 terminal)| ≤
      0.000073*((halfRadius (B-A):ℝ)*V) := by
  let L := logReference n
  let r : ℝ := halfRadius (B-A)
  let W := shiftWidth L
  let U := boxes n 0.4 terminal
  let T := U.filter (fun x => ¬x.2 < 4)
  let S := PureMarkThin1077.thinBoxes n terminal
  let F (x : Cell) (s : ℕ) := scoreBox (B-A) A L (primeAxis n 0.4 x.1) (ordinaryAxis n x.2)
    HeadTailHighMarkSupport.sign (rankAt terminal) s
  have hL : 746 ≤ L := by
    change 746 ≤ logReference n
    rw [scale]
    linarith only [mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2)),Real.log_two_gt_d9]
  have lp : 0 < L := by linarith only [hL]
  have rp : 0 < r := (mul_pos (by norm_num) (dyad_pos _)).trans_le rad
  have ref : reference n = dyad h := by
    unfold dyad
    rw [rpow_def_of_pos (by norm_num),mul_comm,←scale,exp_log (by positivity)]
  have identity : (fun s => highContribution n A B s 0.4 terminal) =
      (fun s => (∑ k∈S,F k s)+(∑ k∈T,F k s)) := by
    funext s
    rw [high_contribution_eq_boxes lp (by norm_num : (0:ℝ)≤0.4) large choices]
    exact (sum_filter_add_sum_filter_not U (fun k => k.2<4) (fun k => F k s)).symm
  rw [identity,mean_add,mean_sum W T F]
  have thin := (PureMarkThin1077.direct_on_ray hn ha wide large hL choices (terminal:=terminal)).trans
    (thin_normalize scale rad)
  have geo (x : Cell) (hx : x∈T) := PureMarkWindow1230.boxes_geometry_at
    (by linarith only [hL]) (by norm_num : (0:ℝ)≤0.4) large choices scale (mem_filter.mp hx).1
  have long (x : Cell) (hx : x∈T) := actual_long lp large scale (mem_filter.mp hx).1
  have thick : |∑ k∈T,triangularMean W (F k)| ≤ r*(diagonalBudget h+positiveBudget h+inverseBudget h) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
      (sum_full T height rad (fun x hx => (long x hx).1) (fun x hx => (long x hx).2)
        (fun x hx => (geo x hx).1) (fun x hx => by
          simpa only [show 2*(14/29:ℝ)=28/29 by norm_num] using (geo x hx).2.2)))
    intro x hx
    have step := PureMarkWindow1230.weighted_box_mean_at_1077 theta hn ha hab hb wide height large choices
      scale (mem_filter.mp hx).1 (by have := (mem_filter.mp hx).2; omega)
    simpa only [W,F,L,r,boxPrice,amplitude,scale,ref,show ScoreSieveMarked.richert=(263/125:ℝ) by norm_num [ScoreSieveMarked.richert],
      show (1-(263/125:ℝ)*0.4)=0.1584 by norm_num] using step
  let C := diagonalBudget h+positiveBudget h+inverseBudget h+thinBudget h
  have Vscale0 : 0 < Vscale h := by unfold Vscale; rw [←scale]; positivity
  have paid : 1 ≤ V*Vscale h := by
    rw [show Vscale h=((31/250:ℝ)*logReference n)/0.56 by unfold Vscale; rw [←scale]; ring,
      ←mul_div_assoc]
    exact (one_le_div (by norm_num : (0:ℝ)<0.56)).mpr volume
  have Vp : 0 < V := pos_of_mul_pos_left (zero_lt_one.trans_le paid) Vscale0.le
  have normalized : Vscale h*C ≤ 0.000073 := by
    unfold C
    simp only [mul_add]
    linarith only [diagonal_cap height,positive_cap height,inverse_cap height,thin_cap height]
  have split : |triangularMean W (fun s => ∑ k∈S,F k s)+∑ k∈T,triangularMean W (F k)| ≤ r*C := by
    exact (abs_add_le _ _).trans ((add_le_add thin thick).trans_eq (by unfold C; ring))
  have cost0 : 0 ≤ r*C := (abs_nonneg _).trans split
  refine split.trans ?_
  calc
    _ ≤ (r*C)*(V*Vscale h) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left paid cost0
    _ = (Vscale h*C)*(r*V) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right normalized (mul_nonneg rp.le Vp.le)

#print axioms high_on_ray

end
end OppermannP2.PureMarkWeightedRay1077
