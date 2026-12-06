import OppermannP2.Analytic.HeadTail.HeadTailFourierBridgeAudit
import OppermannP2.Analytic.HeadTail.HeadTailTailIdentityAudit
import OppermannP2.Analytic.HeadTail.HeadTailBoxSplitAudit

/-! The exact low-box decomposition and its three prices have a common
shift average. The identity term is paid here for the full long axis. -/

namespace OppermannP2.HeadTailFourierSum

open Finset Real ScoreSieveShiftedMass
open TentTailCount (reference logReference cutoff)
open HeadTailAddresses (addressSize)
open HeadTailLowFootprint (height2 boxes_at_zero)
open HeadTailExceptional (fourierBoxes headContribution)
open HeadTailTailBox (Cuts uniform_cuts foldGroup)
open HeadTailTailIdentity (identityContribution identityFee identity_on_ray)
open HeadTailLowPartition (boxContribution)
open HeadTailBudgetParts (identityTail foldedTail singleton)
open ScoreSieveCoprime (eligible)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSieveWordMasks (comparisonCost)
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open PrefixCrossedMomentsAudit (dyad)
open EulerScoreLaw (law)
open private tailFee from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open scoped Classical

noncomputable section

theorem sum_on_ray {n A B : ℕ} {terminal : ℕ → ℤ}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (wide : 2 ≤ B-A) (height : 1000 ≤ logReference n) (large : 3 ≤ cutoff n)
    (xp : 0 < reference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (radius : 0.4851*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ)) :
    let T := fourierBoxes n terminal
    let L := logReference n
    let W := shiftWidth L
    let h := height2 n
    let J := comparisonCost (addressSize n)
    let r : ℝ := halfRadius (B-A)
    (∑ k∈T, |triangularMean W (fun s => headContribution n A B s terminal k)|) ≤ (r/L)*singleton h J →
    (∀ chart : Cell → ℕ → Cuts n true,
      (∑ k∈T, |triangularMean W (fun s =>
        ∑ e∈((range (2*2^k.2+1)).filter eligible).erase 1, (ArithmeticFunction.moebius e:ℝ)*
          ∑ g : Bool×Bool, foldGroup n A B s terminal k (chart k s) e g)|) ≤ (r/L)*foldedTail h J) →
    (∑ k∈T, |triangularMean W (fun s => boxContribution n A B s terminal k)|) ≤
      (r/L)*(identityTail h J+foldedTail h J+singleton h J) := by
  intro T L W h J r headPrice foldPrice
  have lp : 0 ≤ logReference n := by linarith only [height]
  have h0 : 0 ≤ h := div_nonneg lp (log_nonneg (by norm_num))
  have covered : T ⊆ HeadTailLowFootprint.boxes n 0 terminal := by
    rw [boxes_at_zero]
    exact filter_subset _ _
  have long : ∀ k∈T, 0 < k.1 := by
    intro k hk
    have bound := (mem_filter.mp hk).2.1
    exact Nat.cast_pos.mp ((mul_nonneg (by norm_num : (0:ℝ) ≤ 0.1) h0).trans_lt bound)
  choose chart read using (fun (k : Cell) (s : ℕ) =>
    uniform_cuts (s:=s) (terminal:=terminal) (k:=k) (includeEmpty:=true) theta xp height large choices)
  have idPrice := identity_on_ray theta hn ha hab hb wide height large xp choices radius T covered long chart
  have exactSplit (k : Cell) (hk : k∈T) :=
    HeadTailBoxSplit.box_mean_eq_head_identity_fold (A:=A) (B:=B) (W:=W) large
      (mem_filter.mp hk).2.2 choices (chart k) (read k)
  dsimp only at idPrice
  have fee : identityFee J = tailFee J := by
    unfold identityFee tailFee
    ring
  change (∑ k∈T,|triangularMean W (fun s => identityContribution n A B s terminal k (chart k s))|) ≤
    (r/L)*(identityFee J*(HeadTailIdentityMoment.diagonalBudget h+
      HeadTailIdentityMoment.positiveBudget h+HeadTailIdentityMoment.inverseBudget h)) at idPrice
  rw [fee, ←identityTail] at idPrice
  calc
    _ ≤ ∑ k∈T, (|triangularMean W (fun s => headContribution n A B s terminal k)| +
      |triangularMean W (fun s => identityContribution n A B s terminal k (chart k s))| +
      |triangularMean W (fun s =>
        ∑ e∈((range (2*2^k.2+1)).filter eligible).erase 1, (ArithmeticFunction.moebius e:ℝ)*
          ∑ g : Bool×Bool, foldGroup n A B s terminal k (chart k s) e g)|) := by
      apply sum_le_sum
      intro k hk
      rw [exactSplit k hk]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ (r/L)*singleton h J+(r/L)*identityTail h J+(r/L)*foldedTail h J := by
      simp only [sum_add_distrib]
      exact add_le_add (add_le_add headPrice idPrice) (foldPrice chart)
    _ = _ := by ring

#print axioms sum_on_ray

end
end OppermannP2.HeadTailFourierSum
