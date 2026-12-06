import OppermannP2.Analytic.HeadTail.HeadTailLowFootprintAudit
import OppermannP2.Analytic.HeadTail.HeadTailPhysicalCutsAudit

/-! The physical low-mark box is exactly a rectangular sum on its
zero-shift projections, extended by zero off the accepted fibre. -/

namespace OppermannP2.HeadTailActualBox

open Finset TentTailCount ScoreSievePhysicalAxes ScoreSieveShiftedAssembly
open LegendreP2.FullScore (Cell)
open HeadTailLowPartition (boxIndex boxSource boxContribution)
open HeadTailHighMarkSupport (choose selected)
open ScoreSieveWordMasks (actualKey)
open ScoreSievePhysicalPackets (mark)
open scoped Classical

noncomputable section

def index (x : Cell) : Cell := (x.2.log2,x.1.log2)

def points (n s : ℕ) (terminal : ℕ → ℤ) (k : Cell) : Finset Cell :=
  (HeadTailLowFootprint.pairs n s terminal).filter (fun x => index x = k)

def shortCoordinates (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) : Finset ℕ :=
  (points n 0 terminal k).image Prod.fst

def longCoordinates (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) : Finset ℕ :=
  (points n 0 terminal k).image Prod.snd

def coefficient (n s : ℕ) (terminal : ℕ → ℤ) (x : Cell) : ℝ :=
  if x ∈ HeadTailLowFootprint.pairs n s terminal then
    weightAt (reference n) (choose n) (actualKey terminal) (decode (ordinarySet (reference n)) x)
  else 0

private theorem physical_image (n s : ℕ) (terminal : ℕ → ℤ) (k : Cell) :
    (boxSource n s terminal k).image encode = points n s terminal k := by
  ext x
  simp only [boxSource, points, HeadTailLowFootprint.pairs, physicalSupport, mem_filter, mem_image]
  constructor
  · rintro ⟨a,⟨source,index⟩,rfl⟩
    exact ⟨⟨a,source,rfl⟩,index⟩
  · rintro ⟨⟨a,source,rfl⟩,index⟩
    exact ⟨a,⟨source,index⟩,rfl⟩

theorem short_subset (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) :
    shortCoordinates n terminal k ⊆ HeadTailLowFootprint.shortAxis n 0 terminal k.2 := by
  intro d hd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
  obtain ⟨pair,level⟩ := mem_filter.mp hx
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨pair,congrArg Prod.snd level⟩,rfl⟩

private theorem mark_read {n : ℕ} {a : MarkedAxes} {x : Cell}
    (valid : Admissible (ordinarySet (reference n)) a) (read : encode a = x) : mark n x.2 = a.1 := by
  have decodeRead := decode_encode valid (ordinarySet_primes (reference n))
  rw [read] at decodeRead
  exact congrArg Prod.fst decodeRead

theorem long_is_low {n c : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (hc : c ∈ longCoordinates n terminal k) :
    Real.log (mark n c:ℝ) ≤ 0.4459*logReference n := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  obtain ⟨a,ha,read⟩ := mem_image.mp (mem_filter.mp hx).1
  obtain ⟨member,low⟩ := mem_filter.mp ha
  rw [mark_read (admissible_at large member) read]
  exact le_of_not_gt low

theorem coefficient_of_low_column {n s m c : ℕ} {terminal : ℕ → ℤ}
    (large : 3 ≤ cutoff n) (low : Real.log (mark n c:ℝ) ≤ 0.4459*logReference n) :
    coefficient n s terminal (m,c) = HeadTailCoefficient.physicalCoefficient n s 0.4459 terminal m c := by
  have active : (m,c) ∈ HeadTailLowFootprint.pairs n s terminal ↔
      (m,c) ∈ physicalSupport (HeadTailCoefficient.source n s 0.4459 terminal) := by
    constructor
    · intro hm
      obtain ⟨a,ha,read⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨a,(mem_filter.mp ha).1,read⟩
    · intro hm
      obtain ⟨a,ha,read⟩ := mem_image.mp hm
      have markEq := mark_read (admissible_at large ha) read
      have aLow : Real.log (a.1:ℝ) ≤ 0.4459*logReference n := markEq ▸ low
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,not_lt_of_ge aLow⟩,read⟩
  unfold coefficient HeadTailCoefficient.physicalCoefficient
  exact if_congr active rfl rfl

/-- Enlarging to the product of the two occupied projections preserves
the exact sum because the actual coefficient is zero off support. -/
theorem box_on_projections (n A B s : ℕ) (terminal : ℕ → ℤ) (k : Cell) (large : 3 ≤ cutoff n) :
    boxContribution n A B s terminal k =
      ∑ m ∈ shortCoordinates n terminal k, ∑ c ∈ longCoordinates n terminal k,
        coefficient n s terminal (m,c) * ScoreSieveOddTent.discrepancy (B-A) A (m*c) := by
  let r := shortCoordinates n terminal k
  let t := longCoordinates n terminal k
  let pay (x : Cell) := coefficient n s terminal x *
    ScoreSieveOddTent.discrepancy (B-A) A (x.1*x.2)
  have good (a : MarkedAxes) (ha : a ∈ boxSource n s terminal k) :
      Admissible (ordinarySet (reference n)) a :=
    admissible_at large (mem_filter.mp (mem_filter.mp ha).1).1
  have exactSum : boxContribution n A B s terminal k = ∑ x ∈ points n s terminal k, pay x := by
    rw [← physical_image, sum_image (fun a ha b hb eq =>
      encode_injOn (ordinarySet_primes _) (good a ha) (good b hb) eq)]
    apply sum_congr rfl
    intro a ha
    have source := (mem_filter.mp ha).1
    have active : encode a ∈ HeadTailLowFootprint.pairs n s terminal := mem_image_of_mem encode source
    simp only [pay, coefficient, ite_eq_left active, decode_encode (good a ha) (ordinarySet_primes _),
      HeadTailHighMarkRemainder.payoff]
  have onto : points n s terminal k ⊆ r ×ˢ t := by
    intro x hx
    have inZero : x ∈ points n 0 terminal k := mem_filter.mpr
      ⟨HeadTailLowFootprint.pairs_antitone n terminal (Nat.zero_le s) (mem_filter.mp hx).1,
        (mem_filter.mp hx).2⟩
    exact mem_product.mpr ⟨mem_image_of_mem _ inZero,mem_image_of_mem _ inZero⟩
  rw [exactSum]
  change _ = ∑ m ∈ r, ∑ c ∈ t, pay (m,c)
  rw [← sum_product]
  apply sum_subset onto
  intro x inProduct outside
  obtain ⟨rightShort, rightLong⟩ := mem_product.mp inProduct
  obtain ⟨p,hp,pEq⟩ := mem_image.mp rightShort
  obtain ⟨q,hq,qEq⟩ := mem_image.mp rightLong
  have read : index x = k := Prod.ext
    ((congrArg Nat.log2 qEq).symm.trans (congrArg Prod.fst (mem_filter.mp hq).2))
    ((congrArg Nat.log2 pEq).symm.trans (congrArg Prod.snd (mem_filter.mp hp).2))
  have off : x ∉ HeadTailLowFootprint.pairs n s terminal := fun hit =>
    outside (mem_filter.mpr ⟨hit,read⟩)
  simp [pay,coefficient,off]

#print axioms short_subset
#print axioms coefficient_of_low_column
#print axioms box_on_projections

end
end OppermannP2.HeadTailActualBox
