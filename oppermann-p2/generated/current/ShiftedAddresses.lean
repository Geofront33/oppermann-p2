import ShiftedMainGeometry
import OppermannP2.Analytic.HeadTail.HeadTailAddressesAudit
import Batteries.Tactic.OpenPrivate

/-! The integer comparison domain needs the Euler volume lower bound,
not a particular analytic partition. The comparison tests and their
indices remain unchanged at the new height. -/
namespace OppermannP2.ShiftedAddresses

open Real Finset TentTailCount HeadTailLowCuts ScoreSieveWordMasks
open ScoreSievePhysicalAxes (ordinarySet mem_ordinarySet)
open ScoreSieveLevels (base marked marked_le_base gridLevel)
open ScoreSieveMarked (grossHeight)
open ScoreSieveShiftedAssembly (capAt)
open EulerScoreLaw ScoreSieveFirstLayer
open Volume (sieveVolume sieveVolume_pos)
open ScoreSieveKeyCode (code)
open HeadTailAddresses (keyLimit addressSize addressLimit residualLeft residualRight residual_exact)
open LegendreP2.NestedGeometry («after»)
open private code_cast left_ge_cutoff from OppermannP2.Analytic.ScoreSieveKeyCode

noncomputable section

theorem code_lt_padding_of_volume {n : ℕ}
    (lower : (14/25:ℝ) ≤ sieveVolume (cutoff n)*((31/250)*logReference n)) {terminal : ℕ → ℤ} {p : ℕ} {w : ℝ}
    (prime : p.Prime) (large : 3 ≤ p) (below : (p:ℝ) < cutoff n)
    (mem : (terminal p,w) ∈ law p) (pos : 0 < w) :
    code terminal p < ⌈1104 * logReference n⌉₊ := by
  let L := logReference n
  let V := sieveVolume (cutoff n)
  have vp : 0 < V := sieveVolume_pos _
  have vpLe := left_ge_cutoff prime below
  have vr : V ≤ right p := vpLe.trans (left_lt_right prime.pos).le
  have bBound : (charge p:ℝ) ≤ constant/delta/V := charge_le_euler_point large vp vr
  have cBound : (terminal p:ℝ) < scale/V := (terminal_upper prime.one_lt mem pos).trans_le
    (div_le_div_of_nonneg_left (by norm_num) vp vpLe)
  have total : (charge p:ℝ)+(terminal p:ℝ) < (4*constant/delta)/V := by
    have h := add_lt_add_of_le_of_lt bBound cBound
    unfold scale at h
    exact h.trans_eq (by ring)
  have compare : (4*constant/delta)/V ≤ 1104*L := by
    apply (div_le_iff₀ vp).mpr
    have k : (4*constant/delta:ℝ) ≤ (1104/(31/250))*(14/25) := by norm_num
    apply k.trans
    calc
      _ ≤ (1104/(31/250))*(V*((31/250)*L)) :=
        mul_le_mul_of_nonneg_left lower (by norm_num)
      _ = _ := by ring
  have coord : ((code terminal p:ℕ):ℝ) < 1104*L := by
    have eq := congrArg (fun k : ℤ => (k:ℝ)) (code_cast mem)
    push_cast at eq
    rw [eq]
    exact total.trans_le compare
  exact Nat.lt_ceil.mpr coord

theorem base_with_sentinels_lt {L : ℝ} (height : 1 ≤ L) : base L + 2 < ⌈1104 * L⌉₊ := by
  have floorBound : (base L:ℝ) ≤ 1100 * L := by
    unfold base gridLevel
    have eq : grossHeight * L / delta = 1100 * L := by norm_num [grossHeight,delta]; ring
    rw [eq]
    exact Nat.floor_le (by positivity)
  apply Nat.lt_ceil.mpr
  push_cast
  linarith only [height,floorBound]

theorem padding {n : ℕ} (height : 968 ≤ logReference n) : Padding (addressLimit n) (addressSize n) :=
  ⟨by unfold addressSize; linarith only [height], rfl⟩

theorem addressLimit_eq {n : ℕ} (height : 1 ≤ logReference n) : addressLimit n = keyLimit n + 4 := by
  unfold addressLimit addressSize keyLimit
  exact Nat.ceil_add_natCast (by linarith only [height]) 4

theorem ordinary_keys_at_846 {n : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 846 ≤ logReference n) {terminal : ℕ → ℤ}
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p) :
    ∀ p ∈ ordinarySet (reference n), actualKey terminal p < keyLimit n := by
  intro p hp
  obtain ⟨prime, large, below⟩ := mem_ordinarySet.mp hp
  obtain ⟨w,positive,member⟩ := choices p hp
  exact code_lt_padding_of_volume (ShiftedMainGeometry.volume_lower_at_846 theta height).le prime large below member positive

theorem level_le_base {n s p : ℕ} (height : 1 ≤ logReference n) (positive : 1 ≤ p) :
    capAt (base (logReference n)-s) (fun q => marked (logReference n) q-s) p ≤ base (logReference n) := by
  unfold capAt
  split
  · exact Nat.sub_le _ _
  · exact (Nat.sub_le _ _).trans (marked_le_base (by linarith only [height]) positive)

theorem residual_addresses {n : ℕ} (height : 1 ≤ logReference n) (terminal : ℕ → ℤ)
    (tailMode : Bool) (level head : ℕ) (mid tail : List ℕ) :
    residualLeft n terminal tailMode head tail < addressLimit n ∧
    residualRight n level mid < addressLimit n := by
  rw [addressLimit_eq height]
  exact ⟨((levelLeft_bounds terminal charge _ tailMode [head] tail).2.2.trans_lt
      (lt_of_le_of_lt (Nat.le_succ _) (base_with_sentinels_lt height))).trans_le (Nat.le_add_right ..),
    ((levelRight_bounds terminal charge _ level tailMode mid).2.2.trans_lt
      (base_with_sentinels_lt height)).trans_le (Nat.le_add_right ..)⟩

/-- The padded domain permits the successor of either seam and the
inclusive upper endpoint of the pivot interval. -/
theorem column_cuts_at_846 {n : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 846 ≤ logReference n) {terminal : ℕ → ℤ}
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
  have keys := ordinary_keys_at_846 theta height choices
  have dEq : D = keyLimit n + 4 := addressLimit_eq (le_trans (by norm_num) height)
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

theorem ordinary_keys {n : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 968 ≤ logReference n) {terminal : ℕ → ℤ}
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p) :
    ∀ p ∈ ordinarySet (reference n), actualKey terminal p < keyLimit n :=
  ordinary_keys_at_846 theta (by linarith only [height]) choices

theorem column_cuts {n : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 968 ≤ logReference n) {terminal : ℕ → ℤ}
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
        residualLeft n terminal («after» (!checked) mid) head (pivot :: rest) < residualRight n level mid) :=
  column_cuts_at_846 theta (by linarith only [height]) choices checked level levelFit
    mark cap mid nonempty ordinary ordered

#print axioms code_lt_padding_of_volume
#print axioms ordinary_keys
#print axioms residual_addresses
#print axioms column_cuts_at_846

end
end OppermannP2.ShiftedAddresses
