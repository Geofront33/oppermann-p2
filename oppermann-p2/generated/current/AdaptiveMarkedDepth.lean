import MarkedBoundarySplit
import Batteries.Tactic.OpenPrivate

/-! Increase sieve depth only on the ordinary factors of the separated
large marks. The actual low boxes can still use the original cap. -/

namespace OppermannP2.AdaptiveMarkedDepth

open Finset Real TentTailCount ScoreSievePhysicalAxes ScoreSieveShiftedAssembly
open ScoreSieveLevels (base marked markedExponent gridLevel)
open ScoreSieveMarked (grossHeight lastHeight spatialHeight)
open ScoreSieveWordMasks (actualKey)
open OccupiedSupport (selectedAt sourceAt boxesAt payoffAt)
open MarkedBoundarySplit (lowSource lowBox)
open private selector from MarkedBoundarySplit
open scoped Classical

noncomputable section

/-- The adjustable spatial restriction caps the marked modulus.  The
gross restriction and the final decreasing branch are shared. -/
def depthAt (spatial t : ℝ) : ℝ :=
  min (grossHeight-t) (min (2*spatial-2*t) (2*spatialHeight-2*t+2*(lastHeight-t)))

def depth (t : ℝ) : ℝ := depthAt 0.498 t

def capAtSpatial (spatial L : ℝ) (p : ℕ) : ℕ :=
  gridLevel (depthAt spatial (log (p:ℝ)/L)*L)

def cap (L : ℝ) (p : ℕ) : ℕ := gridLevel (depth (log (p:ℝ)/L)*L)

theorem depthAt_eq_low {spatial t : ℝ} (spatialLower : (0.498:ℝ) ≤ spatial)
    (low : t ≤ 2/5) : depthAt spatial t = markedExponent t := by
  unfold depthAt markedExponent
  norm_num [grossHeight, spatialHeight,lastHeight] at low ⊢
  have a : (11/20:ℝ)-t ≤ 2*(14/29-t) := by linarith only [low]
  have b : (11/20:ℝ)-t ≤ 2*spatial-2*t := by linarith only [spatialLower,low]
  have c : (11/20:ℝ)-t ≤ (28/29:ℝ)-2*t+2*(125/263-t) := by linarith only [low]
  rw [min_eq_left (le_min b c), min_eq_left a]

theorem depth_eq_low {t : ℝ} (low : t ≤ 2/5) : depth t = markedExponent t :=
  depthAt_eq_low le_rfl low

theorem depth_eq_at_last : depth lastHeight = markedExponent lastHeight := by
  unfold depth depthAt markedExponent
  norm_num [grossHeight, spatialHeight,lastHeight, min_def]

theorem capAtSpatial_eq_low {spatial L : ℝ} {p : ℕ} (spatialLower : (0.498:ℝ) ≤ spatial)
    (height : 0 < L) (low : log (p:ℝ) ≤ (2/5)*L) :
    capAtSpatial spatial L p = marked L p := by
  unfold capAtSpatial marked
  rw [depthAt_eq_low spatialLower ((div_le_iff₀ height).mpr low)]

theorem cap_eq_low {L : ℝ} {p : ℕ} (height : 0 < L) (low : log (p:ℝ) ≤ (2/5)*L) :
    cap L p = marked L p := capAtSpatial_eq_low le_rfl height low

theorem capAtSpatial_antitone {spatial L : ℝ} (height : 0 < L)
    (p q : ℕ) (positive : 0 < p) (ordered : p ≤ q) :
    capAtSpatial spatial L q ≤ capAtSpatial spatial L p := by
  have ratio := div_le_div_of_nonneg_right
    (log_le_log (by exact_mod_cast positive : (0:ℝ)<p) (by exact_mod_cast ordered : (p:ℝ)≤q)) height.le
  unfold capAtSpatial gridLevel
  apply Nat.floor_mono
  apply div_le_div_of_nonneg_right _ (by norm_num [EulerScoreLaw.delta])
  apply mul_le_mul_of_nonneg_right _ height.le
  unfold depthAt
  exact min_le_min (by linarith only [ratio]) (min_le_min (by linarith only [ratio]) (by linarith only [ratio]))

theorem cap_antitone {L : ℝ} (height : 0 < L) (p q : ℕ) (positive : 0 < p) (ordered : p ≤ q) :
    cap L q ≤ cap L p := capAtSpatial_antitone height p q positive ordered

def pureSource (n s : ℕ) (cut : ℝ) (capAtMark : ℕ → ℕ) (terminal : ℕ → ℤ) : Finset MarkedAxes :=
  (supportAt (reference n) terminal (base (logReference n)-s) (fun p => capAtMark p-s)
    (HeadTailSelection.selector (reference n) cut) (actualKey terminal)).filter
      (fun a => cut*logReference n < log (a.1:ℝ))

theorem remainder_eq_pure_add_original_boxes (n A B s : ℕ) {geometry cut : ℝ}
    (capAtMark : ℕ → ℕ) (terminal : ℕ → ℤ)
    (height : 0 ≤ logReference n) (cutLe : cut ≤ geometry) (large : 3 ≤ cutoff n)
    (agree : ∀ p : ℕ, log (p:ℝ) ≤ cut*logReference n → capAtMark p = marked (logReference n) p) :
    ScoreSievePhysical.remainderAt n A B (base (logReference n)-s) (fun p => capAtMark p-s) terminal =
      (∑ a ∈ pureSource n s cut capAtMark terminal, payoffAt n A B cut terminal a) +
      ∑ k ∈ boxesAt n 0 geometry terminal, lowBox n A B s geometry cut terminal k := by
  let choose := selector n geometry cut
  let S := supportAt (reference n) terminal (base (logReference n)-s) (fun p => capAtMark p-s)
    choose (actualKey terminal)
  let high (a : MarkedAxes) : Prop := cut*logReference n < log (a.1:ℝ)
  let f (a : MarkedAxes) := weightAt (reference n) choose (actualKey terminal) a *
    ScoreSieveOddTent.discrepancy (B-A) A ((encode a).1*(encode a).2)
  have subset (p : ℕ) (d : Finset ℕ) : choose p d ⊆ d := by
    dsimp [choose,selector]
    split
    · exact Subset.rfl
    · exact HeadTailSelection.selector_subset _ _ _ _
  have exactSum := remainder_at_eq_support n A B (base (logReference n)-s)
    (fun p => capAtMark p-s) terminal choose (actualKey terminal) (fun p _ d _ => subset p d)
  change _ = ∑ a ∈ S, f a at exactSum
  have sameRow (a : MarkedAxes) (g : ℝ) (same : ∀ d, choose a.1 d = HeadTailSelection.selector (reference n) g a.1 d) :
      rowCounts choose (actualKey terminal) a.1 (a.2.1 ∪ a.2.2) =
        rowCounts (HeadTailSelection.selector (reference n) g) (actualKey terminal) a.1 (a.2.1 ∪ a.2.2) := by
    funext i
    unfold rowCounts
    rw [same]
  have atHigh (a : MarkedAxes) (ha : high a) :
      ∀ d, choose a.1 d = HeadTailSelection.selector (reference n) cut a.1 d := by
    intro d
    unfold choose selector HeadTailSelection.selector
    rw [ite_eq_left ha, ite_eq_left ha]
  have atLow (a : MarkedAxes) (ha : ¬high a) :
      ∀ d, choose a.1 d = HeadTailSelection.selector (reference n) geometry a.1 d := by
    intro d
    exact ite_eq_right ha
  have highSet : S.filter high = pureSource n s cut capAtMark terminal := by
    ext a
    simp only [mem_filter,pureSource]
    refine and_congr_left fun hi => ?_
    simp only [S,mem_supportAt,sameRow a cut (atHigh a hi)]
  have lowSet : (S.filter fun a => ¬high a) = lowSource n s geometry cut terminal := by
    ext a
    simp only [mem_filter,lowSource,sourceAt]
    by_cases hi : high a
    · exact iff_of_false (fun h => h.2 hi) (fun h => (not_le_of_gt hi) h.2)
    · have lo : log (a.1:ℝ) ≤ cut*logReference n := le_of_not_gt hi
      have keep : ¬geometry*logReference n < log (a.1:ℝ) :=
        not_lt_of_ge (lo.trans (mul_le_mul_of_nonneg_right cutLe height))
      simp only [hi,not_false_eq_true,lo,keep,and_true,S,selectedAt,mem_supportAt,
        sameRow a geometry (atLow a hi),moduliAt,capAt,agree a.1 lo]
  have split : (∑ a ∈ S, f a) = (∑ a ∈ S.filter high, f a) + (∑ a ∈ S.filter (fun a => ¬high a), f a) := by
    rw [sum_filter,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro a ha
    change f a = (if high a then f a else 0) + (if ¬high a then f a else 0)
    by_cases hi : high a
    · rw [ite_eq_left hi, ite_eq_right (not_not_intro hi), add_zero]
    · rw [ite_eq_right hi, ite_eq_left hi, zero_add]
  rw [← MarkedBoundarySplit.low_eq_sum_boxes n A B s geometry cut terminal large, exactSum, split, highSet, lowSet]
  congr 1
  · apply sum_congr rfl
    intro a ha
    simp only [f,payoffAt,weightAt,sameRow a cut (atHigh a (mem_filter.mp ha).2)]
  · apply sum_congr rfl
    intro a ha
    simp only [f,payoffAt,weightAt,sameRow a geometry (atLow a (not_lt_of_ge (mem_filter.mp ha).2))]

theorem tapered_remainder_at (n A B s : ℕ) (terminal : ℕ → ℤ) {spatial geometry : ℝ}
    (spatialLower : (0.498:ℝ) ≤ spatial) (boundary : (2/5:ℝ) ≤ geometry)
    (height : 0 < logReference n) (large : 3 ≤ cutoff n) :
    ScoreSievePhysical.remainderAt n A B (base (logReference n)-s)
      (fun p => capAtSpatial spatial (logReference n) p-s) terminal =
      (∑ a ∈ pureSource n s (2/5) (capAtSpatial spatial (logReference n)) terminal,
        payoffAt n A B (2/5) terminal a) +
      ∑ k ∈ boxesAt n 0 geometry terminal, lowBox n A B s geometry (2/5) terminal k :=
  remainder_eq_pure_add_original_boxes n A B s (capAtSpatial spatial (logReference n)) terminal
    height.le boundary large (fun _ low => capAtSpatial_eq_low spatialLower height low)

theorem tapered_remainder (n A B s : ℕ) (terminal : ℕ → ℤ)
    (height : 0 < logReference n) (large : 3 ≤ cutoff n) :
    ScoreSievePhysical.remainderAt n A B (base (logReference n)-s)
      (fun p => cap (logReference n) p-s) terminal =
      (∑ a ∈ pureSource n s (2/5) (cap (logReference n)) terminal, payoffAt n A B (2/5) terminal a) +
      ∑ k ∈ boxesAt n 0 0.4444 terminal, lowBox n A B s 0.4444 (2/5) terminal k :=
  remainder_eq_pure_add_original_boxes n A B s (cap (logReference n)) terminal height.le (by norm_num)
    large (fun _ low => cap_eq_low height low)

#print axioms cap_eq_low
#print axioms cap_antitone
#print axioms remainder_eq_pure_add_original_boxes
#print axioms tapered_remainder

end
end OppermannP2.AdaptiveMarkedDepth
