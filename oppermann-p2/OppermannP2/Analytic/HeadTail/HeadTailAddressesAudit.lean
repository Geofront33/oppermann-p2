import OppermannP2.Analytic.HeadTail.HeadTailLowCutsAudit
import OppermannP2.Analytic.ScoreSieveWordMasksTransport

/-! The local comparison coordinates and their sentinels fit the same
range at every height. Only the tail rank depends on the parity group. -/

namespace OppermannP2.HeadTailAddresses

open Real Finset TentTailCount HeadTailLowCuts ScoreSieveWordMasks
open ScoreSievePhysicalAxes (ordinarySet mem_ordinarySet)
open ScoreSieveLevels (base marked marked_le_base base_with_sentinels_lt_at_1000)
open ScoreSieveShiftedAssembly (capAt)
open EulerScoreLaw (charge law)
open LegendreP2.NestedGeometry («after»)

noncomputable section

def keyLimit (n : ℕ) : ℕ := ⌈1104 * logReference n⌉₊
def addressSize (n : ℕ) : ℝ := 1104 * logReference n + 4
def addressLimit (n : ℕ) : ℕ := ⌈addressSize n⌉₊

theorem padding {n : ℕ} (height : 1000 ≤ logReference n) : Padding (addressLimit n) (addressSize n) :=
  ⟨by unfold addressSize; linarith only [height], rfl⟩

theorem addressLimit_eq {n : ℕ} (height : 1000 ≤ logReference n) : addressLimit n = keyLimit n + 4 := by
  unfold addressLimit addressSize keyLimit
  exact Nat.ceil_add_natCast (by linarith only [height]) 4

theorem ordinary_keys {n : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 1000 ≤ logReference n) {terminal : ℕ → ℤ}
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p) :
    ∀ p ∈ ordinarySet (reference n), actualKey terminal p < keyLimit n := by
  intro p hp
  obtain ⟨prime, large, below⟩ := mem_ordinarySet.mp hp
  obtain ⟨w,positive,member⟩ := choices p hp
  exact ScoreSieveKeyCode.code_lt_padding_at_1000 theta height prime large below member positive

theorem level_le_base {n s p : ℕ} (height : 1000 ≤ logReference n) (positive : 1 ≤ p) :
    capAt (base (logReference n)-s) (fun q => marked (logReference n) q-s) p ≤ base (logReference n) := by
  unfold capAt
  split
  · exact Nat.sub_le _ _
  · exact (Nat.sub_le _ _).trans (marked_le_base (by linarith only [height]) positive)

def residualLeft (n : ℕ) (terminal : ℕ → ℤ) (tailMode : Bool) (head : ℕ) (tail : List ℕ) : ℕ :=
  suffixLeft terminal charge (base (logReference n)) tailMode [head] tail

def residualRight (n : ℕ) (level : ℕ) (mid : List ℕ) : ℕ :=
  suffixRight charge (base (logReference n)) level mid

theorem residual_addresses {n : ℕ} (height : 1000 ≤ logReference n) (terminal : ℕ → ℤ)
    (tailMode : Bool) (level head : ℕ) (mid tail : List ℕ) :
    residualLeft n terminal tailMode head tail < addressLimit n ∧
    residualRight n level mid < addressLimit n := by
  rw [addressLimit_eq height]
  exact ⟨((levelLeft_bounds terminal charge _ tailMode [head] tail).2.2.trans_lt
      (lt_of_le_of_lt (Nat.le_succ _) (base_with_sentinels_lt_at_1000 height))).trans_le (Nat.le_add_right ..),
    ((levelRight_bounds terminal charge _ level tailMode mid).2.2.trans_lt
      (base_with_sentinels_lt_at_1000 height)).trans_le (Nat.le_add_right ..)⟩

theorem residual_exact {n level : ℕ} (hle : level ≤ base (logReference n))
    (terminal : ℕ → ℤ) (checked : Bool) (head : ℕ) (mid tail : List ℕ) :
    tailTest terminal checked level mid head tail ↔
      residualLeft n terminal («after» (!checked) mid) head tail < residualRight n level mid :=
  suffix_addresses hle checked head mid tail

/-- The padded domain permits the successor of either seam and the
inclusive upper endpoint of the pivot interval. -/
theorem column_cuts {n : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 1000 ≤ logReference n) {terminal : ℕ → ℤ}
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (checked : Bool) (level : ℕ) (levelFit : level ≤ base (logReference n))
    (mark cap : ℝ) (mid : List ℕ) (nonempty : mid ≠ [])
    (ordinary : ∀ p ∈ mid, p ∈ ordinarySet (reference n))
    (ordered : mid.Pairwise (fun p q => actualKey terminal q ≤ actualKey terminal p)) :
    let key := actualKey terminal
    let P := ordinarySet (reference n)
    let D := addressLimit n
    top key mid + 1 < D ∧ bot key mid + 1 < D ∧
    ∃ upper < D, ∃ lower < D, ∀ (head pivot : ℕ) (rest : List ℕ),
      head ∈ P → pivot ∈ P → (∀ p ∈ rest, p ∈ P) →
      (head :: pivot :: rest).Pairwise (fun p q => key q ≤ key p) →
      ((([head] ++ mid ++ (pivot :: rest)).Pairwise (fun p q => key q ≤ key p) ∧
        HeadTailPhysical.Route mark cap
          (⟨[head],mid,pivot::rest,rfl⟩ : ScoreSieveScoreGeometry.Pieces ([head]++mid++pivot::rest)) ∧
        LegendreP2.NestedWeights.accepted (fun l q => l-charge q) (fun l q => terminal q < l) (level : ℤ)
          checked ([head] ++ mid ++ (pivot :: rest))) ↔
      (top key mid ≤ key head ∧ key head < upper) ∧
        (lower ≤ key pivot ∧ key pivot < bot key mid + 1) ∧
        fits mark cap mid ∧
        residualLeft n terminal («after» (!checked) mid) head (pivot :: rest) < residualRight n level mid) := by
  intro key P D
  have keys := ordinary_keys theta height choices
  have dEq : D = keyLimit n + 4 := addressLimit_eq height
  have dPos : 0 < keyLimit n := Nat.lt_ceil.mpr (by
    rw [Nat.cast_zero]
    linarith only [height])
  obtain ⟨topBound,botBound⟩ := seam_addresses dPos (fun p hp => keys p (ordinary p hp))
  obtain ⟨upper,upBound,lower,loBound,read⟩ := tail_with_intervals P
    (fun p hp => (mem_ordinarySet.mp hp).1) keys choices checked level mark cap mid ordinary ordered
    (top key mid) (bot key mid) (top_iff ordered) (fun k _ => bottom_iff nonempty ordered k)
  refine ⟨by dsimp only [key]; omega,by dsimp only [key]; omega,upper,by omega,lower,by omega,?_⟩
  intro head pivot rest h p all sort
  simpa only [residual_exact levelFit, Nat.lt_succ_iff] using read head pivot rest h p all sort

#print axioms padding
#print axioms ordinary_keys
#print axioms residual_addresses
#print axioms column_cuts

end
end OppermannP2.HeadTailAddresses
