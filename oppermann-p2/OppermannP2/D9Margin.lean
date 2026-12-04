import OppermannP2.FineD9Pairs

namespace OppermannP2.FineD9

open Finset LegendreP2 SievePointwise
open HalfTable (Table Bounds scale halfTableVolume quarterPrefix mem_quarterPrefix)
open DyadicPrimeMass (Theta4 boundary boundary_log)

/-- The downward-rounded normalized initial weight in the D9 replay. -/
def initialWord (J Y : ℕ) : ℕ := scale * (3*Y-J) / Y

set_option maxHeartbeats 1000000 in
/-- Complete the integer-to-half-window transfer for a bounded height cell.
The marked words are minimized on each clipped binary block. The pair
ledger may combine any methods that certify its lower word. -/
theorem holdsAt_of_margin_with_upper (theta : Theta4) {n a J z Y width offset s F : ℕ} {t : Table}
    (hn : 1999 ≤ n) (hz : 160 ≤ z) (hzy : z < Y)
    (heightLo : 2^a ≤ (n^2+2*n)^4) (heightHi : (n^2+2*n)^4 ≤ 2^J)
    (low : 2*Y ≤ J) (high : J < 3*Y) (compat : J ≤ z+2*Y)
    (addr : offset ≤ s) (baseLive : s < width) (markLive : offset+4*Y < width)
    (analytic : ℕ → ℕ)
    (table : ∀ left ∈ ({n^2, n*(n+1)} : Finset ℕ), Bounds offset n left width (quarterPrefix z) t)
    (marks : ∀ left ∈ ({n^2, n*(n+1)} : Finset ℕ), ∀ i ∈ Icc (z/4) ((Y-1)/4),
      (scale : ℝ) * ∑ p ∈ FinePrimeMass.block (markedBitLo z i) (markedBitHi Y i),
        max 0 ((Y : ℝ) - score p) * SieveMass.cofactorMass n left p (boundary z) ≤
        (analytic i : ℝ) * Y * halfTableVolume n z)
    (pairs : ∀ left ∈ ({n^2, n*(n+1)} : Finset ℕ),
      (F : ℝ) * Y * halfTableVolume n z ≤ (scale : ℝ) *
        ∑ m ∈ halfSupport n left (boundary z), halfTent n left m * refund (J : ℝ) Y m)
    (margin : (0 : ℤ) < ((scale - t false s : ℕ) * initialWord J Y / scale : ℕ) -
      (∑ i ∈ Icc (z/4) ((Y-1)/4), min (analytic i) (markedBitWords t offset z Y i) : ℕ) -
      dyadicSquareDebit a z scale + F) : HoldsAt n := by
  have hn' : 2 ≤ n := by omega
  have yPos : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
  have lowR : (2 : ℝ)*Y ≤ J := by exact_mod_cast low
  have highR : (J : ℝ) ≤ 3*Y := by exact_mod_cast high.le
  have compatR : (J : ℝ) ≤ z+2*Y := by exact_mod_cast compat
  have logExpr : 4 * Real.logb 2 (boundary z) = (z : ℝ) := by
    rw [Real.logb, boundary_log]
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have large : (2 : ℝ)^22 ≤ boundary z := by
    rw [boundary, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : (160 : ℝ) ≤ z := by exact_mod_cast hz
    push_cast
    linarith
  have zLarge : 1 < boundary z := (by norm_num : (1 : ℝ) < 2^22).trans_le large
  have vPos : 0 < BlockSieve.V (quarterPrefix z) :=
    BlockSieve.V_pos (fun _ hp => (mem_quarterPrefix.mp hp).1)
  have hp : 0 < halfTableVolume n z := by
    apply mul_pos ?_ vPos
    exact_mod_cast (by unfold halfRadius; omega : 0 < halfRadius n)
  have normal := halfTent_normalization hn vPos.le
    (ExplicitPrimeEstimates.density_set theta large _ (fun _ p =>
      ⟨(mem_quarterPrefix.mp p).1, (mem_quarterPrefix.mp p).2.le⟩)).le
  have massPos : 0 < n^2+2*n := by positivity
  have ht : score (n^2+2*n) ≤ (J : ℝ) := (score_le_iff_pow_le massPos).mpr heightHi
  have init : (initialWord J Y : ℝ)*Y ≤ (scale : ℝ)*(3*Y-(J : ℝ)) := by
    have h := Nat.div_mul_le_self (scale * (3*Y-J)) Y
    have cast : (initialWord J Y : ℝ)*Y ≤ ((scale * (3*Y-J) : ℕ) : ℝ) :=
      by exact_mod_cast h
    simpa only [Nat.cast_mul, Nat.cast_sub high.le, Nat.cast_ofNat] using cast
  have components (left : ℕ) (hl : left ∈ ({n^2, n*(n+1)} : Finset ℕ)) :
      HalfComponents n left (boundary z) (J : ℝ) Y (halfTableVolume n z) :=
    { Q := scale
      B := scale - t false s
      L := initialWord J Y
      M := (∑ i ∈ Icc (z/4) ((Y-1)/4), min (analytic i) (markedBitWords t offset z Y i) : ℕ)
      F := F
      D := dyadicSquareDebit a z scale
      q_pos := by decide
      scale_pos := hp
      initial := init
      base := by
        rw [SieveMass.actual_base]
        exact HalfTable.rough_word_sound hn' addr baseLive (table left hl)
      marks := by
        simpa only [Int.cast_natCast] using
          markedBitMin_sound theta hn' hz hzy markLive (table left hl) analytic (marks left hl)
      pairs := by simpa only [Int.cast_natCast] using pairs left hl
      squares := by
        exact dyadic_square_debit_sound (by omega) (by omega : 4 ≤ z)
          (sub_nonneg.mpr highR) (by linarith only [lowR]) heightLo normal
      margin := margin }
  apply holdsAt_of_halfComponents hn' zLarge yPos _ (sub_nonneg.mpr highR) ht
    (components _ (mem_insert_self ..)) (components _ (mem_insert_of_mem (mem_singleton_self _)))
  rw [logExpr]
  linarith only [compatR]

/-- Integer-to-half-window transfer for one quarter-height cell. -/
theorem holdsAt_of_margin (theta : Theta4) {n a z Y width offset s F : ℕ} {t : Table}
    (hn : 1999 ≤ n) (hz : 160 ≤ z) (hzy : z < Y)
    (heightLo : 2^a ≤ (n^2+2*n)^4) (heightHi : (n^2+2*n)^4 < 2^(a+1))
    (low : 2*Y ≤ a+1) (high : a+1 < 3*Y) (compat : a+1 ≤ z+2*Y)
    (addr : offset ≤ s) (baseLive : s < width) (markLive : offset+4*Y < width)
    (analytic : ℕ → ℕ)
    (table : ∀ left ∈ ({n^2, n*(n+1)} : Finset ℕ), Bounds offset n left width (quarterPrefix z) t)
    (marks : ∀ left ∈ ({n^2, n*(n+1)} : Finset ℕ), ∀ i ∈ Icc (z/4) ((Y-1)/4),
      (scale : ℝ) * ∑ p ∈ FinePrimeMass.block (markedBitLo z i) (markedBitHi Y i),
        max 0 ((Y : ℝ) - score p) * SieveMass.cofactorMass n left p (boundary z) ≤
        (analytic i : ℝ) * Y * halfTableVolume n z)
    (pairs : ∀ left ∈ ({n^2, n*(n+1)} : Finset ℕ),
      (F : ℝ) * Y * halfTableVolume n z ≤ (scale : ℝ) *
        ∑ m ∈ halfSupport n left (boundary z), halfTent n left m * refund (a+1 : ℕ) Y m)
    (margin : (0 : ℤ) < ((scale - t false s : ℕ) * initialWord (a+1) Y / scale : ℕ) -
      (∑ i ∈ Icc (z/4) ((Y-1)/4), min (analytic i) (markedBitWords t offset z Y i) : ℕ) -
      dyadicSquareDebit a z scale + F) : HoldsAt n :=
  holdsAt_of_margin_with_upper theta hn hz hzy heightLo heightHi.le
    low high compat addr baseLive markLive analytic table marks pairs margin

end OppermannP2.FineD9
