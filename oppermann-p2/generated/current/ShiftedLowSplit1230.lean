import ShiftedExceptional1230
import ShiftedWitnessedFoldPaid

/-! Split the actual nonunit box by the short word, then split its tail
over the identity and the witnessed nonidentity quotients. -/
namespace OppermannP2.ShiftedLowSplit1230

open Finset
open TentTailCount (reference logReference cutoff)
open LegendreP2.FullScore (Cell)
open ShiftedActualProjection (pointsAt index shortCoordinatesAt longCoordinatesAt coefficientAt)
open ShiftedExceptional1230 (boxContributionAt boundary)
open ShiftedTailTransport (tailRowsAt tailColsAt witnessedTailColsAt Cuts testsAt orderWeight foldGroupOn)
open ScoreSievePhysicalPackets (rowWord mem_row_word)
open ScoreSieveShiftedMass (triangularMean mean_add)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes (ordinarySet)
open OccupiedSupport (pairsAt pairs_at_shift_mono)
open private point_read_at from ShiftedTailTransport
open scoped Classical

noncomputable section

def headShortCoordinates (n : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (k : Cell) : Finset ℕ :=
  (shortCoordinatesAt n b terminal k).filter Nat.Prime

theorem head_short_word {n m : ℕ} {terminal : ℕ → ℤ} {b : ℝ} {k : Cell}
    (inside : m ∈ headShortCoordinates n b terminal k) : rowWord m = [m] := by
  have prime := (mem_filter.mp inside).2
  simp [rowWord,prime.primeFactors]

def headContribution (n A B s : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (k : Cell) : ℝ :=
  ∑ x ∈ headShortCoordinates n b terminal k, ∑ y ∈ longCoordinatesAt n b terminal k,
    coefficientAt n s b terminal (x,y)*ScoreSieveOddTent.discrepancy (B-A) A (x*y)

theorem box_on_projections (n A B s : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (k : Cell) :
    boxContributionAt n A B s b terminal k =
      ∑ x ∈ shortCoordinatesAt n b terminal k, ∑ y ∈ longCoordinatesAt n b terminal k,
        coefficientAt n s b terminal (x,y)*ScoreSieveOddTent.discrepancy (B-A) A (x*y) := by
  let pay (x : Cell) := coefficientAt n s b terminal x*ScoreSieveOddTent.discrepancy (B-A) A (x.1*x.2)
  have onto : pointsAt n s b terminal k ⊆ (shortCoordinatesAt n b terminal k) ×ˢ (longCoordinatesAt n b terminal k) := by
    intro x hx
    have inZero : x ∈ pointsAt n 0 b terminal k := mem_filter.mpr
      ⟨pairs_at_shift_mono (Nat.zero_le s) (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    exact mem_product.mpr ⟨mem_image_of_mem _ inZero,mem_image_of_mem _ inZero⟩
  unfold boxContributionAt
  change (∑ x ∈ pointsAt n s b terminal k, pay x) = _
  change _ = ∑ m ∈ shortCoordinatesAt n b terminal k, ∑ c ∈ longCoordinatesAt n b terminal k, pay (m,c)
  rw [← sum_product]
  apply sum_subset onto
  intro x inProduct outside
  obtain ⟨hx,hy⟩ := mem_product.mp inProduct
  obtain ⟨u,hu,uEq⟩ := mem_image.mp hx
  obtain ⟨v,hv,vEq⟩ := mem_image.mp hy
  have read : index x = k := Prod.ext
    ((congrArg Nat.log2 vEq).symm.trans (congrArg Prod.fst (mem_filter.mp hv).2))
    ((congrArg Nat.log2 uEq).symm.trans (congrArg Prod.snd (mem_filter.mp hu).2))
  have off : x ∉ pairsAt n s b terminal := fun hit =>
    outside (mem_filter.mpr ⟨hit,read⟩)
  simp [pay,coefficientAt,off]

/-- Squarefreeness converts a singleton word back to its row prime. -/
theorem short_cases {n m : ℕ} {terminal : ℕ → ℤ} {b : ℝ} {k : Cell}
    (large : 3 ≤ cutoff n) (nonunit : 0 < k.2) (hm : m ∈ shortCoordinatesAt n b terminal k) :
    m.Prime ∨ ∃ p q rest, rowWord m = p :: q :: rest := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  have rv := (point_read_at large hx).1
  have index := congrArg Prod.snd (mem_filter.mp hx).2
  have geom := (Nat.log2_eq_iff rv.1.ne').mp index
  have gt : 1 < x.1 := ((show 2^1 ≤ (2:ℕ)^k.2 from Nat.pow_le_pow_right (by decide) nonunit).trans
    geom.1)
  have factors : (rowWord x.1).toFinset = x.1.primeFactors := by
    ext p
    exact List.mem_toFinset.trans mem_row_word
  have reconstruct := Nat.prod_primeFactors_of_squarefree rv.2.1
  rw [←factors] at reconstruct
  cases word : rowWord x.1 with
  | nil =>
    simp [word] at reconstruct
    omega
  | cons p more =>
    cases more with
    | nil =>
      have inFactors : p ∈ x.1.primeFactors := mem_row_word.mp (by simp [word])
      have pp := Nat.prime_of_mem_primeFactors inFactors
      simp [word] at reconstruct
      exact Or.inl (reconstruct ▸ pp)
    | cons q rest => exact Or.inr ⟨p,q,rest,rfl⟩

theorem partition_short {n : ℕ} {terminal : ℕ → ℤ} {b : ℝ} {k : Cell}
    (large : 3 ≤ cutoff n) (nonunit : 0 < k.2) :
    Disjoint (headShortCoordinates n b terminal k) (tailRowsAt n b terminal k) ∧
      headShortCoordinates n b terminal k ∪ tailRowsAt n b terminal k = shortCoordinatesAt n b terminal k := by
  refine ⟨disjoint_left.mpr ?_,?_⟩
  · intro m hs ht
    obtain ⟨_,p,q,rest,word⟩ := mem_filter.mp ht
    have singleton := head_short_word hs
    rw [word] at singleton
    simp at singleton
  · ext m
    constructor
    · intro h
      exact (mem_union.mp h).elim (fun hs => (mem_filter.mp hs).1) (fun ht => (mem_filter.mp ht).1)
    · intro hm
      rcases short_cases large nonunit hm with prime|tail
      · exact mem_union_left _ (mem_filter.mpr ⟨hm,prime⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hm,tail⟩)

/-- No middle-word restriction enters this exact partition. -/
theorem box_eq_head_add_tail {n A B s : ℕ} {terminal : ℕ → ℤ} {b : ℝ} {k : Cell}
    (large : 3 ≤ cutoff n) (nonunit : 0 < k.2) :
    boxContributionAt n A B s b terminal k = headContribution n A B s b terminal k +
      ShiftedTailTransport.pieceAt n A B s b terminal k true := by
  obtain ⟨disjoint,cover⟩ := partition_short (terminal:=terminal) (b:=b) large nonunit
  rw [box_on_projections n A B s b terminal k]
  unfold ShiftedTailTransport.pieceAt headContribution
  rw [show tailColsAt n b terminal k true = longCoordinatesAt n b terminal k by simp [tailColsAt],
    ←cover,sum_union disjoint]

def identityTail (n A B s : ℕ) (terminal : ℕ → ℤ) (k : Cell) (C : Cuts n true) : ℝ :=
  foldGroupOn n A B s boundary terminal C 1 (tailRowsAt n boundary terminal k)
    (witnessedTailColsAt n boundary terminal k true)

theorem box_eq_head_identity_fold {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (nonunit : 0 < k.2)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (C : Cuts n true)
    (read : ∀ m∈tailRowsAt n boundary terminal k,∀ c∈tailColsAt n boundary terminal k true,
      coefficientAt n s boundary terminal (m,c) = if m.Coprime c ∧ testsAt n s boundary terminal C m c then
        HeadTailCoefficient.signedAxes n m c*(orderWeight n terminal m c).re else 0) :
    boxContributionAt n A B s boundary terminal k =
      headContribution n A B s boundary terminal k+identityTail n A B s terminal k C+
        ShiftedWitnessedFoldPaid.contribution n A B s terminal k C := by
  rw [box_eq_head_add_tail large nonunit,ShiftedWitnessedFoldPaid.piece_eq_fold_split
    (pairs_at_shift_mono (Nat.zero_le s)) large choices C read]
  rw [identityTail,add_assoc]

theorem box_mean_eq_head_identity_fold {n A B W : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (nonunit : 0 < k.2)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (chart : ℕ → Cuts n true)
    (read : ∀ s,∀ m∈tailRowsAt n boundary terminal k,∀ c∈tailColsAt n boundary terminal k true,
      coefficientAt n s boundary terminal (m,c) = if m.Coprime c ∧ testsAt n s boundary terminal (chart s) m c then
        HeadTailCoefficient.signedAxes n m c*(orderWeight n terminal m c).re else 0) :
    triangularMean W (fun s => boxContributionAt n A B s boundary terminal k) =
      triangularMean W (fun s => headContribution n A B s boundary terminal k) +
      triangularMean W (fun s => identityTail n A B s terminal k (chart s)) +
      triangularMean W (fun s => ShiftedWitnessedFoldPaid.contribution n A B s terminal k (chart s)) := by
  rw [funext (fun s => box_eq_head_identity_fold (A:=A) (B:=B) large nonunit choices (chart s) (read s)),
    mean_add,mean_add]

#print axioms box_mean_eq_head_identity_fold

end
end OppermannP2.ShiftedLowSplit1230
