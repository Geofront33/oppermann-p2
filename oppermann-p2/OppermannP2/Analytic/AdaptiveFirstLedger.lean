import OppermannP2.D9Ledger
import OppermannP2.HalfTableFirstD9

/-! Exact terminal arithmetic for the first deficit cell, with aggregate
marked and refund bounds as the two remaining finite ledger inputs. -/

namespace OppermannP2.AdaptiveFirstLedger

open Finset Real LegendreP2 SievePointwise
open DyadicPrimeMass (Theta4 boundary boundary_log)
open ExplicitPrimeEstimates (ThetaRoot)
open HalfTable (scale halfTableVolume quarterPrefix)
open private marked_coverage from OppermannP2.FineD9

set_option exponentiation.threshold 10000

def halves (n : ℕ) : Finset ℕ := {n^2, n*(n+1)}

def grossWord : ℕ := 8788309542489 * FineD9.initialWord 1957 955 / scale
def squareWord : ℕ := dyadicSquareDebit 1956 190 scale

def archivedMark : ℕ := 8682207443867
def archivedRefund : ℕ := 254767291898 + 75720780476
def archivedFirstMark : ℕ := 74436558361 + 33720974
def archivedRest : ℕ := 8607737164532
def conservativeFirstMark : ℕ := 74478929343

def MarkBound (n left word : ℕ) : Prop :=
  (scale:ℝ) * (∑ m ∈ halfSupport n left (boundary 190), halfTent n left m * debit 955 m) ≤
    (word:ℝ) * 955 * halfTableVolume n 190

def RefundBound (n left word : ℕ) : Prop :=
  (word:ℝ) * 955 * halfTableVolume n 190 ≤ (scale:ℝ) *
    ∑ m ∈ halfSupport n left (boundary 190), halfTent n left m * refund 1957 955 m

private noncomputable def charge (n left p : ℕ) : ℝ :=
  max 0 ((955:ℝ) - score p) * SieveMass.cofactorMass n left p (boundary 190)

/-- The marked-fraction inputs on an exact interval of sixteenth-bit scores. -/
def MarkBlockBound (n left lo hi word : ℕ) : Prop :=
  (scale:ℝ) * (∑ p ∈ FinePrimeMass.block lo hi, charge n left p) ≤
    (word:ℝ) * 955 * halfTableVolume n 190

theorem ledger_words :
    FineD9.initialWord 1957 955 = 8363196297554 ∧
      grossWord = 8355795879140 ∧ squareWord = 8 := by decide +kernel

theorem archived_words :
    archivedFirstMark = 74470279335 ∧ archivedFirstMark + archivedRest = archivedMark ∧
      archivedRefund = 330488072374 := by decide +kernel

theorem archive_indices :
    Icc (190/4) ((955-1)/4) = (Icc 47 238 : Finset ℕ) ∧
    FineD9.markedBitLo 190 47 = 760 ∧ FineD9.markedBitHi 955 47 = 768 ∧
    FineD9.ledgerBits 1957 955 = (range 251 ×ˢ range 251 : Finset (ℕ×ℕ)) := by
  exact ⟨rfl, by decide, by decide, rfl⟩

theorem archived_margin :
    (grossWord:ℤ) - (archivedMark:ℤ) - (squareWord:ℤ) + (archivedRefund:ℤ) = 4076507639 := by
  decide +kernel

theorem conservative_first_margin :
    (grossWord:ℤ) - ((conservativeFirstMark + archivedRest : ℕ):ℤ) -
      (squareWord:ℤ) + (archivedRefund:ℤ) = 4067857631 := by
  decide +kernel

theorem archived_refund_threshold {F : ℕ} :
    (0:ℤ) < (grossWord:ℤ) - (archivedMark:ℤ) - (squareWord:ℤ) + (F:ℤ) ↔
      326411564736 ≤ F := by
  rw [ledger_words.2.1, ledger_words.2.2]
  unfold archivedMark
  omega

theorem first_block_budget {word : ℕ} :
    (0:ℤ) < (grossWord:ℤ) - ((word+archivedRest : ℕ):ℤ) -
      (squareWord:ℤ) + (archivedRefund:ℤ) ↔ word ≤ 78546786973 := by
  rw [ledger_words.2.1, ledger_words.2.2, archived_words.2.2]
  simp only [archivedRest, Int.natCast_add]
  omega

private theorem enough_height {n : ℕ} (lo : 2^1956 ≤ (n^2+2*n)^4) : 1999 ≤ n := by
  by_contra! low
  have small : n^2+2*n ≤ (2000:ℕ)^2 := by
    calc
      _ ≤ (n+1)^2 := by nlinarith
      _ ≤ _ := Nat.pow_le_pow_left (by omega) 2
  have tooSmall := Nat.pow_le_pow_left small 4
  exact (not_le_of_gt (by decide +kernel : ((2000:ℕ)^2)^4 < 2^1956)) (lo.trans tooSmall)

/-- The checked rough lane and the square correction close the cell from
one total marked upper bound and one total refund lower bound per half. -/
theorem holdsAt_of_totals (theta : Theta4) (root : ThetaRoot) {n M F : ℕ}
    (lo : 2^1956 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^1957)
    (marks : ∀ left ∈ halves n, MarkBound n left M)
    (refunds : ∀ left ∈ halves n, RefundBound n left F)
    (margin : (0:ℤ) < (grossWord:ℤ) - (M:ℤ) - (squareWord:ℤ) + (F:ℤ)) : HoldsAt n := by
  have hn := enough_height lo
  have hr : 2^1956 ≤ ((n+1)^2-1)^4 := by
    rw [show (n+1)^2 = n^2+2*n+1 by ring, Nat.add_sub_cancel]
    exact lo
  have volume : 0 < halfTableVolume n 190 := by
    unfold halfTableVolume
    exact mul_pos (Nat.cast_pos.mpr (by unfold halfRadius; omega))
      (BlockSieve.V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1))
  have normal := ExplicitPrimeEstimates.half_normalization theta hn (by decide : 88 ≤ 190)
  change sqrt (((n^2+2*n : ℕ):ℝ)) ≤ (31:ℝ)/50 * 190 * halfTableVolume n 190 at normal
  have components (left : ℕ) (member : left ∈ halves n) :
      HalfComponents n left (boundary 190) 1957 955 (halfTableVolume n 190) :=
    { Q := scale
      B := 8788309542489
      L := FineD9.initialWord 1957 955
      M := M
      F := F
      D := squareWord
      q_pos := by decide
      scale_pos := volume
      initial := by norm_num [FineD9.initialWord, scale]
      base := by
        rw [SieveMass.actual_base]
        exact HalfTable.Packed.FirstD9.rough theta root hr
      marks := by simpa only [MarkBound, Int.cast_natCast] using marks left member
      pairs := by simpa only [RefundBound, Int.cast_natCast] using refunds left member
      squares := by
        simpa only [squareWord, boundary, Int.cast_natCast] using
          (dyadic_square_debit_sound (Q := scale) (J := 1957) (Y := 955) (by omega)
            (by decide : 4 ≤ 190) (by norm_num) (by norm_num) lo normal)
      margin := margin }
  have logValue : 4 * logb 2 (boundary 190) = 190 := by
    rw [Real.logb, boundary_log]
    field_simp [(Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
    norm_num
  have actualScore : score (n^2+2*n) ≤ (1957:ℝ) := by
    have positive : 0 < n^2+2*n := by positivity
    exact_mod_cast (score_le_iff_pow_le positive).mpr hi.le
  apply holdsAt_of_halfComponents (by omega) (z := boundary 190) (J := 1957) (Y := 955)
    (by unfold boundary; exact one_lt_rpow (by norm_num) (by norm_num)) (by norm_num) _
    (by norm_num) actualScore
    (components _ (mem_insert_self ..)) (components _ (mem_insert_of_mem (mem_singleton_self _)))
  rw [logValue]
  norm_num

theorem holdsAt_of_archived_totals (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lo : 2^1956 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^1957)
    (marks : ∀ left ∈ halves n, MarkBound n left archivedMark)
    (refunds : ∀ left ∈ halves n, RefundBound n left archivedRefund) : HoldsAt n :=
  holdsAt_of_totals theta root lo hi marks refunds (archived_margin.symm ▸ (by decide : (0:ℤ) < 4076507639))

private theorem split_mark_block :
    FinePrimeMass.block 760 3820 = FinePrimeMass.block 760 768 ∪ FinePrimeMass.block 768 3820 := by
  ext p
  rw [mem_union, FinePrimeMass.mem_block (by decide : 16 < 760) (by decide : 760 ≤ 3820),
    FinePrimeMass.mem_block (by decide : 16 < 760) (by decide : 760 ≤ 768),
    FinePrimeMass.mem_block (by decide : 16 < 768) (by decide : 768 ≤ 3820)]
  constructor
  · rintro ⟨prime, low, high⟩
    rcases lt_or_ge (p:ℝ) (FinePrimeMass.boundary 768) with inside | outside
    · exact Or.inl ⟨prime, low, inside⟩
    · exact Or.inr ⟨prime, outside, high⟩
  · rintro (⟨prime, low, high⟩ | ⟨prime, low, high⟩)
    · exact ⟨prime, low, high.trans_le (FineD9.boundary_mono (by decide : 768 ≤ 3820))⟩
    · exact ⟨prime, (FineD9.boundary_mono (by decide : 760 ≤ 768)).trans low, high⟩

private theorem mark_blocks_disjoint :
    Disjoint (FinePrimeMass.block 760 768) (FinePrimeMass.block 768 3820) := by
  apply disjoint_left.mpr
  intro p h1 h2
  exact (not_le_of_gt ((FinePrimeMass.mem_block (by decide) (by decide)).mp h1).2.2)
    ((FinePrimeMass.mem_block (by decide) (by decide)).mp h2).2.1

/-- The first marked block is sixteenth scores [760,768). The remainder
includes precisely the disjoint block [768,3820). -/
theorem markBound_of_blocks {n left first rest : ℕ}
    (firstBound : MarkBlockBound n left 760 768 first)
    (restBound : MarkBlockBound n left 768 3820 rest) : MarkBound n left (first+rest) := by
  unfold MarkBlockBound at firstBound restBound
  unfold MarkBound
  rw [SieveMass.actual_debit]
  change (scale:ℝ) * (∑ p ∈ SieveMass.marks n left (boundary 190), charge n left p) ≤ _
  have cover : (∑ p ∈ SieveMass.marks n left (boundary 190), charge n left p) ≤
      ∑ p ∈ FinePrimeMass.block 760 3820, charge n left p := by
    simpa only [charge, Nat.cast_ofNat, show (4*190:ℕ)=760 by decide, show (4*955:ℕ)=3820 by decide] using
      (marked_coverage (n:=n) (left:=left) (z:=190) (Y:=955)
        (by decide : 160 ≤ 190) (by decide : 190 ≤ 955))
  calc
    _ ≤ (scale:ℝ) * ∑ p ∈ FinePrimeMass.block 760 3820, charge n left p :=
      mul_le_mul_of_nonneg_left cover (Nat.cast_nonneg _)
    _ = (scale:ℝ) * (∑ p ∈ FinePrimeMass.block 760 768, charge n left p) +
        (scale:ℝ) * (∑ p ∈ FinePrimeMass.block 768 3820, charge n left p) := by
      rw [split_mark_block, sum_union mark_blocks_disjoint, mul_add]
    _ ≤ (first:ℝ) * 955 * halfTableVolume n 190 + (rest:ℝ) * 955 * halfTableVolume n 190 :=
      add_le_add firstBound restBound
    _ = _ := by push_cast; ring

/-- Any first cofactor word within the checked budget suffices when the
remaining mark block and pair-refund total reach their archived targets. -/
theorem holdsAt_of_first_block_with_budget (theta : Theta4) (root : ThetaRoot) {n word : ℕ}
    (lo : 2^1956 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^1957)
    (cap : word ≤ 78546786973)
    (first : ∀ left ∈ halves n, MarkBlockBound n left 760 768 word)
    (rest : ∀ left ∈ halves n, MarkBlockBound n left 768 3820 archivedRest)
    (refunds : ∀ left ∈ halves n, RefundBound n left archivedRefund) : HoldsAt n :=
  holdsAt_of_totals theta root lo hi
    (fun left h => markBound_of_blocks (first left h) (rest left h)) refunds
    (first_block_budget.mpr cap)

/-- Keep the exact first Lean cofactor debit with the archived residual targets. -/
theorem holdsAt_of_first_block (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lo : 2^1956 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^1957)
    (first : ∀ left ∈ halves n, MarkBlockBound n left 760 768 conservativeFirstMark)
    (rest : ∀ left ∈ halves n, MarkBlockBound n left 768 3820 archivedRest)
    (refunds : ∀ left ∈ halves n, RefundBound n left archivedRefund) : HoldsAt n :=
  holdsAt_of_first_block_with_budget theta root lo hi (by decide) first rest refunds

#print axioms archived_margin
#print axioms conservative_first_margin
#print axioms holdsAt_of_totals
#print axioms holdsAt_of_first_block

end OppermannP2.AdaptiveFirstLedger
