import PureMarkSupport1230
import ShiftedActualProjection

/-! Choose the threshold for sending a marked prime to the pure-prime
sum before choosing the geometry of the remaining ordinary factors. -/

namespace OppermannP2.MarkedBoundarySplit

open Finset Real TentTailCount ScoreSievePhysicalAxes ScoreSieveShiftedAssembly
open ScoreSieveShiftedMass (residue)
open ScoreSieveLevels (base marked)
open ScoreSieveWordMasks (actualKey)
open ScoreSievePhysicalPackets (mark)
open LegendreP2.FullScore (Cell)
open OccupiedSupport (sourceAt selectedAt highSourceAt payoffAt pairsAt boxesAt)
open ShiftedActualProjection (pointsAt index coefficientAt shortCoordinatesAt longCoordinatesAt)
open scoped Classical

noncomputable section

def lowSource (n s : ℕ) (geometry markCut : ℝ) (terminal : ℕ → ℤ) : Finset MarkedAxes :=
  (sourceAt n s geometry terminal).filter (fun a => log (a.1:ℝ) ≤ markCut*logReference n)

private def selector (n : ℕ) (geometry markCut : ℝ) (p : ℕ) (d : Finset ℕ) : Finset ℕ :=
  if markCut*logReference n < log (p:ℝ) then d
  else HeadTailSelection.selector (reference n) geometry p d

/-- The pure-prime threshold can be moved down while the remaining
coefficient and all of its ordinary split tests retain the old cap. -/
theorem residue_split (n A B s : ℕ) (geometry markCut : ℝ) (terminal : ℕ → ℤ)
    (height : 0 ≤ logReference n) (cutLe : markCut ≤ geometry) :
    residue n A B s terminal = PureMarkSupport1230.highContribution n A B s markCut terminal +
      ∑ a ∈ lowSource n s geometry markCut terminal, payoffAt n A B geometry terminal a := by
  let choose := selector n geometry markCut
  let S := supportAt (reference n) terminal (base (logReference n)-s)
    (fun p => marked (logReference n) p-s) choose (actualKey terminal)
  let high (a : MarkedAxes) : Prop := markCut*logReference n < log (a.1:ℝ)
  let pay (a : MarkedAxes) := weightAt (reference n) choose (actualKey terminal) a *
    ScoreSieveOddTent.discrepancy (B-A) A ((encode a).1*(encode a).2)
  have subset (p : ℕ) (d : Finset ℕ) : choose p d ⊆ d := by
    dsimp [choose,selector]
    split
    · exact Subset.rfl
    · exact HeadTailSelection.selector_subset _ _ _ _
  have all := remainder_at_eq_support n A B (base (logReference n)-s)
    (fun p => marked (logReference n) p-s) terminal choose (actualKey terminal)
    (fun p _ d _ => subset p d)
  change residue n A B s terminal = ∑ a ∈ S, pay a at all
  have stopHigh (a : MarkedAxes) (hit : high a) :
      ∀ d, choose a.1 d = HeadTailSelection.selector (reference n) markCut a.1 d := by
    intro d
    unfold choose selector HeadTailSelection.selector
    rw [ite_eq_left hit, ite_eq_left hit]
  have keepLow (a : MarkedAxes) (hit : ¬high a) :
      ∀ d, choose a.1 d = HeadTailSelection.selector (reference n) geometry a.1 d := by
    intro d
    exact ite_eq_right hit
  have sameRow (a : MarkedAxes) (boundary : ℝ)
      (agree : ∀ d, choose a.1 d = HeadTailSelection.selector (reference n) boundary a.1 d) :
      rowCounts choose (actualKey terminal) a.1 (a.2.1 ∪ a.2.2) =
        rowCounts (HeadTailSelection.selector (reference n) boundary) (actualKey terminal) a.1
          (a.2.1 ∪ a.2.2) := by
    funext i
    unfold rowCounts
    rw [agree]
  have highSet : S.filter high = highSourceAt n s markCut terminal := by
    ext a
    change (a ∈ S.filter high) ↔ a ∈ (selectedAt n s markCut terminal).filter high
    simp only [mem_filter]
    refine and_congr_left fun hit => ?_
    simp only [S,selectedAt,mem_supportAt,sameRow a markCut (stopHigh a hit)]
  have lowSet : (S.filter fun a => ¬high a) = lowSource n s geometry markCut terminal := by
    ext a
    simp only [mem_filter,lowSource,sourceAt]
    have capLe := mul_le_mul_of_nonneg_right cutLe height
    by_cases hit : high a
    · exact iff_of_false (fun h => h.2 hit) (fun h => (not_lt_of_ge h.2) hit)
    · have lo : log (a.1:ℝ) ≤ markCut*logReference n := le_of_not_gt hit
      simp only [hit,not_false_eq_true,lo,not_lt_of_ge (lo.trans capLe),and_true]
      simp only [S,selectedAt,mem_supportAt,sameRow a geometry (keepLow a hit)]
  have split : (∑ a ∈ S, pay a) = (∑ a ∈ S.filter high, pay a) +
      ∑ a ∈ S.filter (fun a => ¬high a), pay a := by
    rw [sum_filter,sum_filter,←sum_add_distrib]
    exact sum_congr rfl fun a _ => by
      change pay a = (if high a then pay a else 0) + (if ¬high a then pay a else 0)
      by_cases hit : high a <;>
        simp only [hit,not_true_eq_false,not_false_eq_true,ite_true,ite_false,add_zero,zero_add]
  rw [all,split,highSet,lowSet,PureMarkSupport1230.highContribution]
  congr 1
  · apply sum_congr rfl
    intro a ha
    have hit : high a := (mem_filter.mp ha).2
    simp only [pay,payoffAt,weightAt,sameRow a markCut (stopHigh a hit)]
  · apply sum_congr rfl
    intro a ha
    have hit : ¬high a := not_lt_of_ge (mem_filter.mp ha).2
    simp only [pay,payoffAt,weightAt,sameRow a geometry (keepLow a hit)]

def lowBox (n A B s : ℕ) (geometry markCut : ℝ) (terminal : ℕ → ℤ) (k : Cell) : ℝ :=
  ∑ x ∈ (pointsAt n s geometry terminal k).filter
      (fun x => log (mark n x.2:ℝ) ≤ markCut*logReference n),
    coefficientAt n s geometry terminal x * ScoreSieveOddTent.discrepancy (B-A) A (x.1*x.2)

/-- On the old zero-shift box cover the new cutoff is a column predicate.
The same coordinates, coefficient and support tests can be reused. -/
theorem low_eq_sum_boxes (n A B s : ℕ) (geometry markCut : ℝ) (terminal : ℕ → ℤ)
    (large : 3 ≤ cutoff n) :
    (∑ a ∈ lowSource n s geometry markCut terminal, payoffAt n A B geometry terminal a) =
      ∑ k ∈ boxesAt n 0 geometry terminal, lowBox n A B s geometry markCut terminal k := by
  let Q := (pairsAt n s geometry terminal).filter
    (fun x => log (mark n x.2:ℝ) ≤ markCut*logReference n)
  have valid (a : MarkedAxes) (ha : a ∈ sourceAt n s geometry terminal) :
      Admissible (ordinarySet (reference n)) a := admissible_at large (mem_filter.mp ha).1
  have markRead (a : MarkedAxes) (ha : a ∈ sourceAt n s geometry terminal) :
      mark n (encode a).2 = a.1 :=
    congrArg Prod.fst (decode_encode (valid a ha) (ordinarySet_primes _))
  have image : Q = (lowSource n s geometry markCut terminal).image encode := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
      have low := (mem_filter.mp hx).2
      rw [markRead a ha] at low
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,low⟩,rfl⟩
    · intro hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨source,low⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨mem_image_of_mem encode source,?_⟩
      rwa [markRead a source]
  let payment (x : Cell) := coefficientAt n s geometry terminal x *
    ScoreSieveOddTent.discrepancy (B-A) A (x.1*x.2)
  have physical : (∑ x ∈ Q, payment x) =
      ∑ a ∈ lowSource n s geometry markCut terminal, payoffAt n A B geometry terminal a := by
    have inject : Set.InjOn encode (↑(lowSource n s geometry markCut terminal) : Set MarkedAxes) := by
      intro a ha b hb eq
      exact encode_injOn (ordinarySet_primes _) (valid a (mem_filter.mp ha).1)
        (valid b (mem_filter.mp hb).1) eq
    rw [image,sum_image inject]
    apply sum_congr rfl
    intro a ha
    have source : a ∈ sourceAt n s geometry terminal := (mem_filter.mp ha).1
    have mem : encode a ∈ pairsAt n s geometry terminal := mem_image_of_mem encode source
    dsimp [payment]
    rw [coefficientAt,ite_eq_left mem,decode_encode (valid a source) (ordinarySet_primes _)]
    rfl
  have cover (x : Cell) (hx : x ∈ Q) : index x ∈ boxesAt n 0 geometry terminal :=
    mem_image_of_mem index (OccupiedSupport.pairs_at_shift_mono (Nat.zero_le s) (mem_filter.mp hx).1)
  rw [←physical]
  symm
  refine (sum_congr rfl fun k _ => ?_).trans (sum_fiberwise_of_maps_to cover payment)
  unfold lowBox pointsAt Q
  rw [filter_filter,filter_filter]
  congr 1
  ext x
  simp only [mem_filter]
  tauto

theorem residue_eq_pure_add_low_boxes (n A B s : ℕ) (geometry markCut : ℝ)
    (terminal : ℕ → ℤ) (height : 0 ≤ logReference n) (cutLe : markCut ≤ geometry)
    (large : 3 ≤ cutoff n) :
    residue n A B s terminal = PureMarkSupport1230.highContribution n A B s markCut terminal +
      ∑ k ∈ boxesAt n 0 geometry terminal, lowBox n A B s geometry markCut terminal k := by
  rw [residue_split n A B s geometry markCut terminal height cutLe,
    low_eq_sum_boxes n A B s geometry markCut terminal large]

theorem lowBox_on_projections (n A B s : ℕ) (geometry markCut : ℝ)
    (terminal : ℕ → ℤ) (k : Cell) :
    lowBox n A B s geometry markCut terminal k =
      ∑ m ∈ shortCoordinatesAt n geometry terminal k,
        ∑ c ∈ (longCoordinatesAt n geometry terminal k).filter
            (fun c => log (mark n c:ℝ) ≤ markCut*logReference n),
          coefficientAt n s geometry terminal (m,c)*ScoreSieveOddTent.discrepancy (B-A) A (m*c) := by
  let p (c : ℕ) := log (mark n c:ℝ) ≤ markCut*logReference n
  let R := shortCoordinatesAt n geometry terminal k
  let C := (longCoordinatesAt n geometry terminal k).filter p
  let S := (pointsAt n s geometry terminal k).filter (fun x => p x.2)
  let f (x : Cell) := coefficientAt n s geometry terminal x*ScoreSieveOddTent.discrepancy (B-A) A (x.1*x.2)
  change (∑ x ∈ S, f x) = ∑ m ∈ R, ∑ c ∈ C, f (m,c)
  rw [←sum_product]
  have cover : S ⊆ R ×ˢ C := by
    intro x hx
    obtain ⟨point,low⟩ := mem_filter.mp hx
    obtain ⟨active,ind⟩ := mem_filter.mp point
    have atZero : x ∈ pointsAt n 0 geometry terminal k :=
      mem_filter.mpr ⟨OccupiedSupport.pairs_at_shift_mono (Nat.zero_le s) active,ind⟩
    exact mem_product.mpr ⟨mem_image_of_mem _ atZero,mem_filter.mpr ⟨mem_image_of_mem _ atZero,low⟩⟩
  apply sum_subset cover
  intro x hx off
  obtain ⟨hm,hc⟩ := mem_product.mp hx
  obtain ⟨r,hr,short⟩ := mem_image.mp hm
  obtain ⟨c,hc',long⟩ := mem_image.mp (mem_filter.mp hc).1
  have ind : index x = k := Prod.ext
    ((congrArg Nat.log2 long).symm.trans (congrArg Prod.fst (mem_filter.mp hc').2))
    ((congrArg Nat.log2 short).symm.trans (congrArg Prod.snd (mem_filter.mp hr).2))
  have absent : x ∉ pairsAt n s geometry terminal := fun active =>
    off (mem_filter.mpr ⟨mem_filter.mpr ⟨active,ind⟩,(mem_filter.mp hc).2⟩)
  simp [f,coefficientAt,absent]

#print axioms residue_eq_pure_add_low_boxes
#print axioms lowBox_on_projections

end
end OppermannP2.MarkedBoundarySplit
