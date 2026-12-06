import OppermannP2.Analytic.HeadTail.HeadTailTailBoxAudit
import OppermannP2.Analytic.HeadTail.HeadTailExceptionalProjectionAudit

/-! A nonunit actual low box splits exactly by the length of its short
word, then by the identity and nonidentity terms of the same wheel. -/

namespace OppermannP2.HeadTailBoxSplit

open Finset
open TentTailCount (cutoff)
open LegendreP2.FullScore (Cell)
open HeadTailActualBox (points shortCoordinates longCoordinates coefficient)
open HeadTailLowPartition (boxContribution)
open HeadTailTailBox (tailRows Cuts tests orderWeight foldGroup)
open HeadTailExceptional (headShortCoordinates head_short_word headContribution head_on_projections)
open ScoreSievePhysicalPackets (rowWord mem_row_word)
open ScoreSieveShiftedMass (triangularMean mean_add)
open ScoreSieveCoprime (eligible)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes (ordinarySet)
open private point_read from OppermannP2.Analytic.HeadTail.HeadTailTailBoxAudit
open scoped Classical

noncomputable section

/-- Squarefreeness converts a singleton word back to its row prime. -/
theorem short_cases {n m : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (nonunit : 0 < k.2) (hm : m ∈ shortCoordinates n terminal k) :
    m.Prime ∨ ∃ p q rest, rowWord m = p :: q :: rest := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  have rv := (point_read large hx).1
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

theorem partition_short {n : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (nonunit : 0 < k.2) :
    Disjoint (headShortCoordinates n terminal k) (tailRows n terminal k) ∧
      headShortCoordinates n terminal k ∪ tailRows n terminal k = shortCoordinates n terminal k := by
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
theorem box_eq_head_add_tail {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (nonunit : 0 < k.2) :
    boxContribution n A B s terminal k = headContribution n A B s terminal k +
      HeadTailTailBox.piece n A B s terminal k true := by
  obtain ⟨disjoint,cover⟩ := partition_short (terminal:=terminal) large nonunit
  rw [HeadTailActualBox.box_on_projections _ _ _ _ _ _ large,head_on_projections]
  unfold HeadTailTailBox.piece
  rw [HeadTailTailBox.tailCols_all,←cover,sum_union disjoint]

/-- A shared chart remains fixed across the head/tail partition and both
parts of the wheel. This is the exact identity before taking norms. -/
theorem box_eq_head_identity_fold {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (nonunit : 0 < k.2)
    (choices : ∀ p ∈ ordinarySet (TentTailCount.reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (C : Cuts n true)
    (read : ∀ m∈tailRows n terminal k, ∀ c∈HeadTailTailBox.tailCols n terminal k true,
      coefficient n s terminal (m,c) = if m.Coprime c ∧ tests n s terminal C m c then
        HeadTailCoefficient.signedAxes n m c * (orderWeight n terminal m c).re else 0) :
    boxContribution n A B s terminal k = headContribution n A B s terminal k +
      (∑ g : Bool×Bool, foldGroup n A B s terminal k C 1 g) +
      ∑ e ∈ ((range (2*2^k.2+1)).filter eligible).erase 1, (ArithmeticFunction.moebius e:ℝ)*
        ∑ g : Bool×Bool, foldGroup n A B s terminal k C e g := by
  rw [box_eq_head_add_tail large nonunit,HeadTailTailBox.piece_eq_grouped_folds large choices C read]
  have one : 1 ∈ (range (2*2^k.2+1)).filter eligible := by
    have pos : 0 < (2:ℕ)^k.2 := by positivity
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl rfl⟩
  rw [←sum_erase_add _ _ one]
  simp only [ArithmeticFunction.moebius_apply_one,Int.cast_one,one_mul]
  ring

/-- Exact decomposition commutes with the triangular mean over the
common shift. No group is charged twice by a separate shift average. -/
theorem box_mean_eq_head_identity_fold {n A B W : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (nonunit : 0 < k.2)
    (choices : ∀ p ∈ ordinarySet (TentTailCount.reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (chart : ℕ → Cuts n true)
    (read : ∀ s, ∀ m∈tailRows n terminal k, ∀ c∈HeadTailTailBox.tailCols n terminal k true,
      coefficient n s terminal (m,c) = if m.Coprime c ∧ tests n s terminal (chart s) m c then
        HeadTailCoefficient.signedAxes n m c * (orderWeight n terminal m c).re else 0) :
    triangularMean W (fun s => boxContribution n A B s terminal k) =
      triangularMean W (fun s => headContribution n A B s terminal k) +
      triangularMean W (fun s => ∑ g : Bool×Bool, foldGroup n A B s terminal k (chart s) 1 g) +
      triangularMean W (fun s => ∑ e ∈ ((range (2*2^k.2+1)).filter eligible).erase 1,
        (ArithmeticFunction.moebius e:ℝ)*∑ g : Bool×Bool, foldGroup n A B s terminal k (chart s) e g) := by
  rw [funext (fun s => box_eq_head_identity_fold (A:=A) (B:=B) large nonunit choices (chart s) (read s)),
    mean_add,mean_add]

#print axioms partition_short
#print axioms box_eq_head_add_tail
#print axioms box_eq_head_identity_fold
#print axioms box_mean_eq_head_identity_fold

end
end OppermannP2.HeadTailBoxSplit
