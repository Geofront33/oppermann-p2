import OccupiedSupport
import OppermannP2.Analytic.HeadTail.HeadTailPhysicalCutsAudit

/-! The physical low-mark box is exactly a rectangular sum on its
zero-shift projections, extended by zero off the accepted fibre. -/

namespace OppermannP2.ShiftedActualProjection

open Finset TentTailCount ScoreSievePhysicalAxes ScoreSieveShiftedAssembly
open LegendreP2.FullScore (Cell)
open HeadTailHighMarkSupport (choose selected)
open ScoreSieveWordMasks (actualKey)
open ScoreSievePhysicalPackets (mark)
open scoped Classical

noncomputable section

def index (x : Cell) : Cell := (x.2.log2,x.1.log2)

def pointsAt (n s : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (k : Cell) : Finset Cell :=
  (OccupiedSupport.pairsAt n s b terminal).filter (fun x => index x = k)

def shortCoordinatesAt (n : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (k : Cell) : Finset ℕ :=
  (pointsAt n 0 b terminal k).image Prod.fst

def longCoordinatesAt (n : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (k : Cell) : Finset ℕ :=
  (pointsAt n 0 b terminal k).image Prod.snd

def witnessedColumnsAt (n : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (k : Cell) (rows : Finset ℕ) : Finset ℕ :=
  ((pointsAt n 0 b terminal k).filter fun x => x.1 ∈ rows).image Prod.snd

def coefficientAt (n s : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (x : Cell) : ℝ :=
  if x ∈ OccupiedSupport.pairsAt n s b terminal then
    weightAt (reference n) (HeadTailSelection.selector (reference n) b) (actualKey terminal)
      (decode (ordinarySet (reference n)) x)
  else 0

def points (n s : ℕ) (terminal : ℕ → ℤ) (k : Cell) : Finset Cell :=
  (OccupiedSupport.pairs n s terminal).filter (fun x => index x = k)

def shortCoordinates (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) : Finset ℕ :=
  (points n 0 terminal k).image Prod.fst

def longCoordinates (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) : Finset ℕ :=
  (points n 0 terminal k).image Prod.snd

/-- Only retain columns witnessed by a zero-shift pair in the chosen rows. -/
def witnessedColumns (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) (rows : Finset ℕ) : Finset ℕ :=
  ((points n 0 terminal k).filter fun x => x.1 ∈ rows).image Prod.snd

def coefficient (n s : ℕ) (terminal : ℕ → ℤ) (x : Cell) : ℝ :=
  if x ∈ OccupiedSupport.pairs n s terminal then
    weightAt (reference n) (choose n) (actualKey terminal) (decode (ordinarySet (reference n)) x)
  else 0

theorem short_subset (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) :
    shortCoordinates n terminal k ⊆ OccupiedSupport.shortAxis n 0 terminal k.2 := by
  intro d hd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
  obtain ⟨pair,level⟩ := mem_filter.mp hx
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨pair,congrArg Prod.snd level⟩,rfl⟩

theorem witnessedColumns_subset {n : ℕ} {terminal : ℕ → ℤ} {k : Cell} {rows : Finset ℕ} :
    witnessedColumns n terminal k rows ⊆ longCoordinates n terminal k :=
  image_subset_image (filter_subset _ _)

theorem sum_on_witnessed_columns_at {n s : ℕ} {terminal : ℕ → ℤ} {k : Cell} {b : ℝ}
    {rows columns : Finset ℕ} {pay : ℕ → ℕ → ℝ}
    (mono : OccupiedSupport.pairsAt n s b terminal ⊆ OccupiedSupport.pairsAt n 0 b terminal)
    (rowSubset : rows ⊆ shortCoordinatesAt n b terminal k)
    (colSubset : columns ⊆ longCoordinatesAt n b terminal k) :
    (∑ m ∈ rows, ∑ c ∈ columns ∩ witnessedColumnsAt n b terminal k rows,
      coefficientAt n s b terminal (m,c) * pay m c) =
    ∑ m ∈ rows, ∑ c ∈ columns, coefficientAt n s b terminal (m,c) * pay m c := by
  apply sum_congr rfl
  intro m hm
  apply sum_subset inter_subset_left
  intro c hc excluded
  obtain ⟨rowPoint,hr,rm⟩ := mem_image.mp (rowSubset hm)
  obtain ⟨colPoint,hc',cc⟩ := mem_image.mp (colSubset hc)
  have loc : index (m,c) = k := Prod.ext
    ((congrArg Nat.log2 cc).symm.trans (congrArg Prod.fst (mem_filter.mp hc').2))
    ((congrArg Nat.log2 rm).symm.trans (congrArg Prod.snd (mem_filter.mp hr).2))
  have off : (m,c) ∉ OccupiedSupport.pairsAt n s b terminal := by
    intro active
    apply excluded
    exact mem_inter.mpr ⟨hc,mem_image.mpr
      ⟨(m,c),mem_filter.mpr ⟨mem_filter.mpr ⟨mono active,loc⟩,hm⟩,rfl⟩⟩
  simp [coefficientAt,off]

theorem sum_on_witnessed_columns {n s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {rows columns : Finset ℕ} {pay : ℕ → ℕ → ℝ}
    (mono : OccupiedSupport.pairs n s terminal ⊆ OccupiedSupport.pairs n 0 terminal)
    (rowSubset : rows ⊆ shortCoordinates n terminal k)
    (colSubset : columns ⊆ longCoordinates n terminal k) :
    (∑ m ∈ rows, ∑ c ∈ columns ∩ witnessedColumns n terminal k rows,
      coefficient n s terminal (m,c) * pay m c) =
    ∑ m ∈ rows, ∑ c ∈ columns, coefficient n s terminal (m,c) * pay m c :=
  sum_on_witnessed_columns_at mono rowSubset colSubset

private theorem mark_read {n : ℕ} {a : MarkedAxes} {x : Cell}
    (valid : Admissible (ordinarySet (reference n)) a) (read : encode a = x) : mark n x.2 = a.1 := by
  have decodeRead := decode_encode valid (ordinarySet_primes (reference n))
  rw [read] at decodeRead
  exact congrArg Prod.fst decodeRead

theorem long_is_low_at {n c : ℕ} {terminal : ℕ → ℤ} {k : Cell} {b : ℝ}
    (large : 3 ≤ cutoff n) (hc : c ∈ longCoordinatesAt n b terminal k) :
    Real.log (mark n c:ℝ) ≤ b*logReference n := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  obtain ⟨a,ha,read⟩ := mem_image.mp (mem_filter.mp hx).1
  obtain ⟨member,low⟩ := mem_filter.mp ha
  rw [mark_read (admissible_at large member) read]
  exact le_of_not_gt low

theorem coefficient_of_low_column_at {n s m c : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (large : 3 ≤ cutoff n) (low : Real.log (mark n c:ℝ) ≤ b*logReference n) :
    coefficientAt n s b terminal (m,c) = HeadTailCoefficient.physicalCoefficient n s b terminal m c := by
  have active : (m,c) ∈ OccupiedSupport.pairsAt n s b terminal ↔
      (m,c) ∈ physicalSupport (HeadTailCoefficient.source n s b terminal) := by
    constructor
    · intro hm
      obtain ⟨a,ha,read⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨a,(mem_filter.mp ha).1,read⟩
    · intro hm
      obtain ⟨a,ha,read⟩ := mem_image.mp hm
      have markEq := mark_read (admissible_at large ha) read
      have aLow : Real.log (a.1:ℝ) ≤ b*logReference n := markEq ▸ low
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,not_lt_of_ge aLow⟩,read⟩
  unfold coefficientAt HeadTailCoefficient.physicalCoefficient
  exact if_congr active rfl rfl

theorem long_is_low {n c : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (hc : c ∈ longCoordinates n terminal k) :
    Real.log (mark n c:ℝ) ≤ 0.4459*logReference n :=
  long_is_low_at large hc

theorem coefficient_of_low_column {n s m c : ℕ} {terminal : ℕ → ℤ}
    (large : 3 ≤ cutoff n) (low : Real.log (mark n c:ℝ) ≤ 0.4459*logReference n) :
    coefficient n s terminal (m,c) = HeadTailCoefficient.physicalCoefficient n s 0.4459 terminal m c :=
  coefficient_of_low_column_at large low

#print axioms coefficient_of_low_column_at
#print axioms sum_on_witnessed_columns_at
#print axioms coefficient_of_low_column
#print axioms sum_on_witnessed_columns

end
end OppermannP2.ShiftedActualProjection
