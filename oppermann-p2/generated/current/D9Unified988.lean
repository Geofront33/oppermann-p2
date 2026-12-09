import D9TaperedCount1027
import D9DiagonalTails988
import D9Ray988Empty
import D9Ray1000Other
import PrimeSingletonAt988
import TiedFoldRay1000
import D9LowPositive988
import D9NonemptySincExtras988
import D9NonemptyAssembly

/-! One quantitative ray with the near complete-kernel diagonal isolated
as its only outstanding physical estimate. -/

namespace OppermannP2.D9Unified988

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open TailHeight (height2 height2_log)
open PrefixCrossedMomentsAudit (dyad)
open ScoreSieveShiftedMass (triangularMean shiftWidth mean_add)
open D9Ray1230Assembly (Chart admissibleTerminal sumMean)
open D9Ray1077Assembly (markBoundary radiusVolume)
open D9SplitChart (ChartSpec mainBoxes main_boxes_covered main_boxes_short witnessedLow witnessed_low_subset)
open D9SplitFold (headLow identityLow nonemptyLow tiedContributionOn)
open D9DiagonalTails988 (nearBoxes diagonal)
open CompleteComparisonPayment (comparisonFee)
open MarkedBoundarySplit (lowBox)
open ShiftedTailTransport (foldGroupOn tailRowsAt)
open ScoreSievePhysicalPackets (columnWord)
open private mean_sum from OppermannP2.Analytic.HeadTail.PrefixAssemblyAudit
open private holdsAt_of_counts from OppermannP2.Analytic.ScoreSieveReduction
open scoped Classical

noncomputable section

local notation "b₀" => (0.442:ℝ)

private theorem low_decomposition (n A B s : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (chart : Chart n)
    (choices : admissibleTerminal n terminal) (read : ChartSpec n b terminal chart) (large : 3 ≤ cutoff n) :
    let K := mainBoxes n b terminal
    (∑ k ∈ OccupiedSupport.boxesAt n 0 b terminal, lowBox n A B s b markBoundary terminal k) =
      (∑ k ∈ D9Ray1000Other.otherBoxesAt n b terminal, lowBox n A B s b markBoundary terminal k) +
      (∑ k ∈ K, headLow n A B s b terminal k) +
      (∑ k ∈ K, foldGroupOn n A B s b terminal (chart k s) 1 (tailRowsAt n b terminal k)
        ((witnessedLow n b terminal k).filter fun c => columnWord n c = [])) +
      (∑ k ∈ K, nonemptyLow n A B s b terminal k chart) +
      (∑ k ∈ K, tiedContributionOn n A B s b terminal k (chart k s) (witnessedLow n b terminal k)) := by
  intro K
  let f (k : Cell) := lowBox n A B s b markBoundary terminal k
  let missed (k : Cell) := foldGroupOn n A B s b terminal (chart k s) 1
    (tailRowsAt n b terminal k) ((witnessedLow n b terminal k).filter fun c => columnWord n c = [])
  let tied (k : Cell) := tiedContributionOn n A B s b terminal k (chart k s) (witnessedLow n b terminal k)
  have cover : K ⊆ OccupiedSupport.boxesAt n 0 b terminal := main_boxes_covered
  have box (k : Cell) (hk : k ∈ K) :
      f k = headLow n A B s b terminal k + missed k + nonemptyLow n A B s b terminal k chart + tied k := by
    have short := main_boxes_short hk
    change lowBox n A B s b markBoundary terminal k = _
    rw [D9SplitFold.low_box_eq_head_identity_fold s large (by omega) choices chart read]
    change headLow n A B s b terminal k + identityLow n A B s b terminal k chart + tied k = _
    rw [D9SplitFold.identity_low_split]
    unfold missed tied nonemptyLow D9SplitFold.nonemptyColumns
    ring
  change (∑ k ∈ OccupiedSupport.boxesAt n 0 b terminal, f k) = _
  rw [←sum_sdiff (f:=f) cover, sum_congr rfl box]
  unfold D9Ray1000Other.otherBoxesAt
  simp only [sum_add_distrib]
  ring

def NearBudgetWith (n A B : ℕ) (cap : ℝ) : Prop :=
  2 ≤ B-A → 3 ≤ cutoff n →
  0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ) →
  0.56 ≤ Volume.sieveVolume (cutoff n)*((31/250:ℝ)*logReference n) →
  ∀ terminal, admissibleTerminal n terminal →
    comparisonFee n*(halfRadius (B-A):ℝ)*
      (∑ k∈nearBoxes n terminal,diagonal n terminal (halfRadius (B-A):ℝ) k) ≤
        cap*radiusVolume n A B

def NearBudget (n A B : ℕ) : Prop := NearBudgetWith n A B 0.0092

set_option maxHeartbeats 500000 in
theorem low_boxes_from_near {n A B : ℕ} {cap : ℝ} (theta : Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (height : 988 ≤ height2 n) (near : NearBudgetWith n A B cap) :
    D9TaperedCount1027.LowBoxBudget n A B b₀ (cap+0.00577400112+1e-28) := by
  intro wide large rad volume terminal choices
  have heightL : 124 ≤ logReference n := by
    have z := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    rw [height2_log] at z
    linarith only [Real.log_two_gt_d9,z]
  have lp : 0 < logReference n := by linarith only [heightL]
  have volDiv := (div_le_iff₀ (show 0 < (31/250:ℝ)*logReference n by positivity)).mpr volume
  obtain ⟨chart,read,retained⟩ := D9SplitChart.exists_chart_with_tests theta heightL
    (show b₀ ≤ 0.467 by norm_num) large choices
  let K := mainBoxes n b₀ terminal
  let H := D9NonemptyAssembly.highBoxesAt n b₀ terminal
  let tied (k : Cell) (s : ℕ) := tiedContributionOn n A B s b₀ terminal k (chart k s)
    (witnessedLow n b₀ terminal k)
  have small := D9Ray1000Other.other_on_ray_at (b:=b₀) hn ha wide height large
    le_rfl (by norm_num) rad volDiv choices
  have single := PrimeSingletonAt988.singleton_on_ray theta hn ha hab.le hb wide height large rad volDiv choices
  have empty := D9Ray988Empty.folded_empty_on_ray theta hn ha hab.le hb wide height large rad volDiv choices read
  have diag := D9DiagonalTails988.paid_with_near height large choices rad volume
    (near wide large rad volume terminal choices)
  have low := D9LowPositive988.low_positive (A:=A) (B:=B) theta hn height large choices chart retained
  obtain ⟨hi,inv⟩ := D9NonemptySincExtras988.actual_prices height large choices rad volume K H
    Subset.rfl (filter_subset _ _) (fun k hk => (mem_filter.mp hk).2)
  have many := D9NonemptyAssembly.nonempty_on_ray_from_support_at theta hn ha hab.le hb wide
    (show 216 ≤ height2 n by linarith only [height]) (b:=b₀) (by norm_num) (by norm_num)
    large choices rad diag chart low hi inv
  have folds : |sumMean n K tied| ≤ 0.0012*radiusVolume n A B := by
    unfold sumMean
    rw [mean_sum]
    exact (abs_sum_le_sum_abs _ _).trans
      (TiedFoldRay1000.folded_on_ray_988 theta hn ha hab.le hb wide height large rad volDiv choices K
        main_boxes_covered chart (witnessedLow n b₀ terminal) (fun k _ => witnessed_low_subset n b₀ terminal k))
  rw [show (2/5:ℝ) = markBoundary by norm_num [markBoundary]]
  simp_rw [low_decomposition n A B _ b₀ terminal chart choices read large, mean_add]
  have add {a z u v : ℝ} (ha : |a| ≤ u) (hz : |z| ≤ v) : |a+z| ≤ u+v :=
    (abs_add_le _ _).trans (add_le_add ha hz)
  refine (add (add (add (add small single) empty) many) folds).trans ?_
  calc
    _ = (1e-28+0.00036+0.000292+(cap+0.000201+0.000181+0.00354+1.12e-9)+0.0012)*
        radiusVolume n A B := by ring
    _ ≤ (cap+0.00577400112+1e-28)*radiusVolume n A B := le_of_eq (by ring)

/-- A near-diagonal bound gives a lower density in every admissible
window. The remaining space budget is independent of the near constant. -/
theorem count_with_near_margin {n A B : ℕ} {cap divisor : ℝ} (theta : Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (height : 988 ≤ height2 n) (length : 0.99*sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (near : NearBudgetWith n A B cap)
    (reserve : (112/125:ℝ)/divisor <
      (0.01658-(0.001518+(cap+0.00577400112+1e-28))-(112/125:ℝ)*0.000001)*
        (0.49*0.56/(31/250)))
    (net : 0 ≤ 0.01658-(0.001518+(cap+0.00577400112+1e-28))-(112/125:ℝ)*0.000001) :
    ((B-A:ℕ):ℝ)/(divisor*logReference n) <
      (((Ioo A B).filter (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p)).card:ℝ) :=
  D9TaperedCount1027.count_from_low_boxes_988_with theta hn ha hab hb height length
    (low_boxes_from_near theta hn ha hab hb height near) reserve net

theorem count_from_near {n A B : ℕ} (theta : Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (height : 988 ≤ height2 n) (length : 0.99*sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (near : NearBudget n A B) :
    ((B-A:ℕ):ℝ)/(12000*logReference n) <
      (((Ioo A B).filter (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p)).card:ℝ) :=
  count_with_near_margin theta hn ha hab hb height length near (by norm_num) (by norm_num)

theorem holdsAt_from_near (near : ∀ {n A B : ℕ}, 988 ≤ height2 n → NearBudget n A B)
    {n : ℕ} (lo : Nat.sqrt (2^988) ≤ n) : HoldsAt n := by
  apply holdsAt_of_counts (by decide : 16 ≤ 988) lo (by norm_num : (0:ℝ) ≤ 12000)
  intro side ha hab hb hn h length
  have height : 988 ≤ height2 n := by
    apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1:ℝ)<2))
    simpa only [height2_log,Nat.cast_ofNat] using h
  have words := count_from_near CompactThetaCount.theta4 (show 2 ≤ n by omega) ha hab hb height length (near height)
  refine words.trans_le ?_
  exact_mod_cast card_le_card (fun m hm =>
    mem_filter.mpr ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2.1⟩ :
    (Ioo (TailModel.ends n side).1 (TailModel.ends n side).2).filter
      (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p) ⊆
    (Ioo (TailModel.ends n side).1 (TailModel.ends n side).2).filter IsP2)

theorem holdsAt_on_height_from_near (near : ∀ {n A B : ℕ}, 988 ≤ height2 n → NearBudget n A B)
    {n : ℕ} (height : 2^988 ≤ n^2+2*n) : HoldsAt n := by
  apply holdsAt_from_near near
  by_contra! before
  have successor : n+1 ≤ Nat.sqrt (2^988) := Nat.succ_le_of_lt before
  have square : (n+1)^2 ≤ (2:ℕ)^988 := (Nat.pow_le_pow_left successor 2).trans (Nat.sqrt_le' _)
  rw [show (n+1)^2 = n^2+2*n+1 by ring] at square
  omega

#print axioms count_from_near
#print axioms count_with_near_margin
#print axioms holdsAt_from_near
#print axioms holdsAt_on_height_from_near

end
end OppermannP2.D9Unified988
