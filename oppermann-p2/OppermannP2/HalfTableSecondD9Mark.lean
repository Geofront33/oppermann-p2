import OppermannP2.Analytic.AdaptiveFirstLedger

/-! Direct physical upper words for the marked blocks of the first D9 lane. -/

namespace OppermannP2.HalfTable.Packed.FirstD9
open Finset FineD9
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

/-- The packed checkpoint is reindexed to zero, so its bin is accessed by
sixteenth-bit score alone. The archived absolute axis starts at 10792. -/
noncomputable def physicalMarkWord (i : ℕ) : ℕ := markedBitWords (read output) 0 190 955 i

/-- Physical bound for any clipped binary prime block in the first D9 row. -/
theorem physical_mark_bound (theta : Theta4) (root : ThetaRoot) {n left i : ℕ}
    (hn : 2^48 ≤ n) (height : 2^1956 ≤ ((n+1)^2-1)^4) (hi : i ∈ Icc 47 238) :
    AdaptiveFirstLedger.MarkBlockBound n left (markedBitLo 190 i) (markedBitHi 955 i)
      (physicalMarkWord i) := by
  have table : Bounds 0 n left 3945 (quarterPrefix 190) (read output) :=
    replay_sound (n := n) (left := left) (a := 1956) (master := 7344)
      (K := 3945) (steps := 102) (first := 10792) theta root hn
      (by decide) height (by decide) (by decide) replay_checked
  exact markedBitWords_sound theta ((by decide : 2 ≤ (2:ℕ)^48).trans hn)
    (by decide) (by decide) hi (by decide) table

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- Four exact physical quarter prices for binary bit 48. -/
theorem second_mark_words :
    (List.range 4).map (fun j => markedQuarterWord (read output) 0 955 (192+j)) =
      [37073510969, 36839854874, 36608650521, 36379860703] := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem second_mark_word : physicalMarkWord 48 = 146901877067 := by decide +kernel

/-- The direct fallback for the score-48 marked block. -/
theorem second_mark_bound (theta : Theta4) (root : ThetaRoot) {n left : ℕ}
    (hn : 2^48 ≤ n) (height : 2^1956 ≤ ((n+1)^2-1)^4) :
    AdaptiveFirstLedger.MarkBlockBound n left 768 784 146901877067 := by
  have price := physical_mark_bound theta root (left := left) hn height (by decide : 48 ∈ Icc 47 238)
  rw [second_mark_word] at price
  exact price

end OppermannP2.HalfTable.Packed.FirstD9
