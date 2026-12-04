import OppermannP2.Analytic.AdaptiveFirstD9Verified

/-! Reuse the certified height-1956 rough and pair ledgers at height
1957. Both score parameters increase by one, preserving the actual
pair-refund function. -/

namespace OppermannP2.AdaptiveSecondD9Ledger

open Finset LegendreP2 SievePointwise
open DyadicPrimeMass (Theta4 boundary boundary_log)
open ExplicitPrimeEstimates (ThetaRoot)
open HalfTable (scale halfTableVolume quarterPrefix)
open AdaptiveFirstLedger (halves)
open private AdaptiveFirstLedger.enough_height from OppermannP2.Analytic.AdaptiveFirstLedger
open private WeightedFirstMarked.enough48 from OppermannP2.Analytic.WeightedFirstMarkedChecks
open private HalfTable.halfTableVolume_nonneg from OppermannP2.HalfTableD9

set_option Elab.async false
set_option exponentiation.threshold 10000
set_option maxRecDepth 8192

private theorem previous_height {n : ℕ} (height : 2^1957 ≤ (n^2+2*n)^4) :
    2^1956 ≤ (n^2+2*n)^4 :=
  (Nat.pow_le_pow_right (by decide) (by decide)).trans height

theorem refund_eq_of_difference {J Y J' Y' : ℝ} (h : J'-Y'=J-Y) (m : ℕ) :
    refund J' Y' m = refund J Y m := by
  unfold refund
  simp only [h]

def RefundBound (n left word : ℕ) : Prop :=
  (word:ℝ)*956*halfTableVolume n 190 ≤ (scale:ℝ)*
    ∑ m ∈ halfSupport n left (boundary 190), halfTent n left m*refund 1958 956 m

def MarkBound (n left word : ℕ) : Prop :=
  (scale:ℝ)*(∑ m ∈ halfSupport n left (boundary 190), halfTent n left m*debit 956 m) ≤
    (word:ℝ)*956*halfTableVolume n 190

/-- A change of normalization from 955 to 956 only costs one directed division. -/
theorem reuse_refund {n A w : ℕ} (prior : AdaptiveFirstLedger.RefundBound n A w) :
    RefundBound n A (w*955/956) := by
  have scaled : ((w*955/956:ℕ):ℝ)*956 ≤ (w:ℝ)*955 := by
    exact_mod_cast Nat.div_mul_le_self (w*955) 956
  have next (m : ℕ) : refund 1958 956 m = refund 1957 955 m :=
    refund_eq_of_difference (by norm_num) m
  unfold RefundBound AdaptiveFirstLedger.RefundBound at *
  simp only [next]
  exact (mul_le_mul_of_nonneg_right scaled (HalfTable.halfTableVolume_nonneg n 190)).trans prior

/-- All 614 analytic rectangles and 17 physical boxes are still valid. -/
theorem refund_bound (theta : Theta4) (root : ThetaRoot) {n A : ℕ}
    (height : 2^1957 ≤ (n^2+2*n)^4) (hA : A=n^2 ∨ A=n*(n+1)) :
    RefundBound n A 327331910611 := by
  have before := previous_height height
  have hn := WeightedFirstMarked.enough48 before
  have positive : 1 ≤ A := by
    have np : 0 < n := (by decide : 0 < (2:ℕ)^48).trans_le hn
    rcases hA with rfl | rfl <;> exact Nat.succ_le_of_lt (by positivity)
  have key : (n+1)^2-1 = n^2+2*n := by
    rw [show (n+1)^2 = n^2+2*n+1 by ring, Nat.add_sub_cancel]
  have oldScore : (2:ℕ)^1956 ≤ ((n+1)^2-1)^4 :=
    Eq.mpr (congrArg (fun x : ℕ => (2:ℕ)^1956 ≤ x^4) key) before
  have old := AdaptivePairLedger.refund_of_spatial theta root hn positive oldScore
    (fun i : Fin 614 => AdaptiveFirstD9Verified.spatial theta root before hA i.isLt)
  have cast : 327674666539*955/956 = (327331910611:ℕ) := by decide
  exact Eq.mp (congrArg (RefundBound n A) cast) (reuse_refund old)

def grossWord : ℕ := 8788309542489 * FineD9.initialWord 1958 956 / scale
def squareWord : ℕ := dyadicSquareDebit 1957 190 scale

theorem ledger_words : grossWord = 8365441091699 ∧ squareWord = 8 := by decide +kernel

theorem mark_threshold {M : ℕ} :
    (0:ℤ) < (grossWord:ℤ) - M - squareWord + 327331910611 ↔ M ≤ 8692773002301 := by
  rw [ledger_words.1, ledger_words.2]
  omega

theorem unchanged_marks_failure :
    (grossWord:ℤ) - 8693699249277 - squareWord + 327331910611 = -926246975 := by
  rw [ledger_words.1,ledger_words.2]
  decide +kernel

/-- The old D3 rows and old pair boxes prove both halves whenever the
reweighted marked ledger reaches this cell's exact budget. -/
theorem holdsAt_of_marks (theta : Theta4) (root : ThetaRoot) {n M : ℕ}
    (lo : 2^1957 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^1958)
    (marks : ∀ A ∈ halves n, MarkBound n A M) (fit : M ≤ 8692773002301) : HoldsAt n := by
  have before := previous_height lo
  have hn := AdaptiveFirstLedger.enough_height before
  have oldHeight : 2^1956 ≤ ((n+1)^2-1)^4 := by
    rw [show (n+1)^2 = n^2+2*n+1 by ring,Nat.add_sub_cancel]
    exact before
  have vp : 0 < halfTableVolume n 190 := by
    unfold halfTableVolume
    exact mul_pos (Nat.cast_pos.mpr (by unfold halfRadius; omega))
      (BlockSieve.V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1))
  have normal := ExplicitPrimeEstimates.half_normalization theta hn (by decide : 88 ≤ 190)
  change Real.sqrt (((n^2+2*n:ℕ):ℝ)) ≤ (31:ℝ)/50*190*halfTableVolume n 190 at normal
  have components (A : ℕ) (member : A ∈ halves n) :
      HalfComponents n A (boundary 190) 1958 956 (halfTableVolume n 190) :=
    { Q := scale
      B := 8788309542489
      L := FineD9.initialWord 1958 956
      M := M
      F := 327331910611
      D := squareWord
      q_pos := by decide
      scale_pos := vp
      initial := by norm_num [FineD9.initialWord,scale]
      base := by
        rw [SieveMass.actual_base]
        exact HalfTable.Packed.FirstD9.rough theta root oldHeight
      marks := by simpa only [MarkBound,Int.cast_natCast] using marks A member
      pairs := by
        apply refund_bound theta root lo
        simpa only [halves,mem_insert,mem_singleton] using member
      squares := by
        simpa only [squareWord,boundary,Int.cast_natCast] using
          (dyadic_square_debit_sound (Q := scale) (J := 1958) (Y := 956) (by omega)
            (by decide : 4 ≤ 190) (by norm_num) (by norm_num) lo normal)
      margin := mark_threshold.mpr fit }
  have logValue : 4*Real.logb 2 (boundary 190) = 190 := by
    rw [Real.logb,boundary_log]
    field_simp [(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
    norm_num
  have actualScore : score (n^2+2*n) ≤ (1958:ℝ) := by
    have positive : 0 < n^2+2*n := by positivity
    exact_mod_cast (score_le_iff_pow_le positive).mpr hi.le
  apply holdsAt_of_halfComponents (by omega) (z := boundary 190) (J := 1958) (Y := 956)
    (by unfold boundary; exact Real.one_lt_rpow (by norm_num) (by norm_num)) (by norm_num) _
    (by norm_num) actualScore
    (components _ (mem_insert_self ..)) (components _ (mem_insert_of_mem (mem_singleton_self _)))
  rw [logValue]
  norm_num

end OppermannP2.AdaptiveSecondD9Ledger
