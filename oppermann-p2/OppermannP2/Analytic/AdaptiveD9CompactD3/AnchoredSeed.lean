import OppermannP2.Analytic.AdaptiveD9CompactD3.QuarterSeed

/-! Use the checked wide small-prime table at any supported height. -/

namespace OppermannP2.HalfTable.Packed.AdaptiveD9CompactD3.AnchoredSeed

open LegendreP2
open private read_suffix from OppermannP2.Analytic.AdaptiveD9CompactD3.QuarterSeed

set_option maxHeartbeats 0

def offset (height : ℕ) : ℕ := 2 * (14432 - height) + 16

private theorem wide_sound {a n A : ℕ} (hn : 2^48 ≤ n) (hm : a ≤ 14432)
    (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (offset a) n A 28913 (quarterPrefix 88) (read HighSmall352.output) := by
  have raw := seed_bounds (left:=A) hn hm height
    (by decide : 0+28913 ≤ 2*14432+49) (Nat.zero_le _) HighSeed.seedChecked
  have seeded : Bounds (offset a) n A 28913 (smallPrefix CompletePrimes.limit 56)
      (read HighSeed.seedRow) := by
    rw [smallPrefix_seed le_rfl (by decide : 12 ≤ CompletePrimes.limit)]
    simpa only [offset, Nat.sub_zero] using raw
  have base := runSmall_sound le_rfl seeded HighSmall352.through
  rwa [show 56+296=352 by decide, smallWide_join] at base

theorem sound {a count n A : ℕ} (hn : 2^48 ≤ n) (hm : a ≤ 14432)
    (height : 2^a ≤ ((n+1)^2-1)^4) (positive : 0 < count)
    (room : offset a + 4 * (count - 1) < 28913) :
    Bounds 0 n A (4 * (count - 1) + 1) (quarterPrefix 88)
      (expandQuarter (QuarterSeed.selectSuffix (offset a) count HighSmall352.output)) := by
  intro d s hd encoded inside
  let k := (s+3)/4
  have fit : k < count := by unfold k; omega
  have addr : s ≤ 4*k := by unfold k; omega
  have power := encoded.trans (Nat.pow_le_pow_right (by decide : 0 < 2) addr)
  have adjusted : d^16 * 2^(offset a) ≤ 2^(offset a+4*k) := by
    rw [Nat.add_comm (offset a), pow_add]
    exact Nat.mul_le_mul_right _ (by simpa only [pow_zero, mul_one] using power)
  have physical := wide_sound (A:=A) hn hm height d (offset a+4*k) hd adjusted (by omega)
  have readout (b : Bool) : expandQuarter
      (QuarterSeed.selectSuffix (offset a) count HighSmall352.output) b s =
        read HighSmall352.output b (offset a+4*k) := read_suffix _ _ _ _ fit b
  rw [readout false, readout true]
  exact physical

#print axioms sound

end OppermannP2.HalfTable.Packed.AdaptiveD9CompactD3.AnchoredSeed
