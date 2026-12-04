import OppermannP2.Analytic.AdaptiveD9CompactD3.AnchoredSeed

/-! A checked D3 suffix can serve all heights whose physical offset starts
inside it. Choose the suffix with the same residue modulo four to retain the
same read addresses as a table built separately for that height. -/

namespace OppermannP2.HalfTable.Packed.AdaptiveD9CompactD3.ShiftedSeed

open AnchoredSeed (offset)
open private AnchoredSeed.wide_sound from OppermannP2.Analytic.AdaptiveD9CompactD3.AnchoredSeed
open private QuarterSeed.read_suffix from OppermannP2.Analytic.AdaptiveD9CompactD3.QuarterSeed

set_option maxHeartbeats 0

theorem sound {a start count n A : ℕ} (hn : 2^48 ≤ n) (hm : a ≤ 14432)
    (height : 2^a ≤ ((n+1)^2-1)^4) (inside : start ≤ offset a) (positive : 0 < count)
    (room : start+4*(count-1) < 28913) :
    Bounds (offset a-start) n A (4*(count-1)+1) (quarterPrefix 88)
      (expandQuarter (QuarterSeed.selectSuffix start count HighSmall352.output)) := by
  intro d s hd encoded live
  let k := (s+3)/4
  have fit : k < count := by unfold k; omega
  have addr : s ≤ 4*k := by unfold k; omega
  have power := encoded.trans (Nat.pow_le_pow_right (by decide : 0 < 2) addr)
  have shifted := Nat.mul_le_mul_right (2^start) power
  have lhs : (d^16*2^(offset a-start))*2^start = d^16*2^offset a := by
    rw [mul_assoc, ←pow_add, Nat.sub_add_cancel inside]
  rw [lhs, ←pow_add, Nat.add_comm (4*k) start] at shifted
  have physical := AnchoredSeed.wide_sound (A:=A) hn hm height d (start+4*k) hd shifted (by omega)
  have readout (b : Bool) : expandQuarter (QuarterSeed.selectSuffix start count HighSmall352.output) b s =
      read HighSmall352.output b (start+4*k) := QuarterSeed.read_suffix _ _ _ _ fit b
  rw [readout false, readout true]
  exact physical

theorem translate {shift n A K : ℕ} {P : Finset ℕ} {table : Table}
    (bounds : Bounds shift n A K P table) :
    Bounds 0 n A (K-shift) P (fun b s => table b (shift+s)) := by
  intro d s hd encoded live
  have power : d^16 ≤ 2^s := by simpa only [pow_zero, mul_one] using encoded
  have adjusted : d^16*2^shift ≤ 2^(shift+s) := by
    rw [Nat.add_comm shift, pow_add]
    exact Nat.mul_le_mul_right _ power
  exact bounds d (shift+s) hd adjusted (by omega)

theorem parity_addresses {a J Y : ℕ} (inside : a+2 ≤ 14432) (trim : Y ≤ J) :
    offset (a+2)+4*(Y+1) = offset a+4*Y ∧
    offset (a+2)+4*((J+2)-(Y+1)) = offset a+4*(J-Y) := by
  unfold offset
  omega

#print axioms sound
#print axioms translate
#print axioms parity_addresses

end OppermannP2.HalfTable.Packed.AdaptiveD9CompactD3.ShiftedSeed
