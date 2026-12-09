import SharpCenteredRows
import CoupledPaidPacked

/-! Slice the same fee packets that supply the reciprocal-mass receipt. -/

namespace OppermannP2.CoupledLattice.Packed

open LegendreP2.FiniteSieve
open SimdWords Simd.Cache
open HalfTerminalQuadratic.SharpPacket (Prices)

private def packetWord (tape : Prices) (index : ℕ) : ℕ :=
  if index < 11 then tape.head[index]?.getD 0 else tape.word (index-11)

private theorem packetWord_digit {tape : Prices} {height k : ℕ}
    (first : 1792 ≤ k) (before : k < height) :
    digit (packetWord tape ((k-1792)/128)) ((k-1792)%128) = tape.fee height k := by
  unfold Prices.fee packetWord
  rw [ite_eq_left (show 1792 ≤ k ∧ k < height from ⟨first,before⟩)]
  by_cases head : k<3200
  · rw [ite_eq_left head, ite_eq_left (by omega : (k-1792)/128<11)]
  · rw [ite_eq_right head, ite_eq_right (by omega : ¬(k-1792)/128<11)]
    rw [show (k-1792)/128-11=(k-3200)/128 by omega,
        show (k-1792)%128=(k-3200)%128 by omega]

/-- Read up to 128 contiguous scores from one or two pricing packets.
The overlap word at the end of a centered packet is left to the
reciprocal-mass proof. -/
def feePage (tape : Prices) (start length : ℕ) : ℕ :=
  let pos := start-1792
  let block := pos/128
  let offset := pos%128
  let first := 128-offset
  let low := drop (packetWord tape block) offset
  let high := packetWord tape (block+1) <<< (SimdWords.width*first)
  blend length (blend first low high) 0

theorem feePage_digit {tape : Prices} {start length height i : ℕ}
    (first : 1792 ≤ start) (fits : length ≤ 128) (live : i < length) (before : start+i < height) :
    digit (feePage tape start length) i = tape.fee height (start+i) := by
  let pos := start-1792
  let block := pos/128
  let offset := pos%128
  let seam := 128-offset
  change digit (blend length (blend seam (drop (packetWord tape block) offset)
    (packetWord tape (block+1) <<< (SimdWords.width*seam))) 0) i = _
  simp only [blend_eq, mix_get, ite_eq_left live]
  have read := packetWord_digit (tape:=tape) (by omega : 1792 ≤ start+i) before
  by_cases low : i < seam
  · rw [ite_eq_left low, digit_drop]
    have idx : (start+i-1792)/128=block := by dsimp only [block,pos,offset,seam] at *; omega
    have lane : (start+i-1792)%128=offset+i := by dsimp only [block,pos,offset,seam] at *; omega
    rwa [idx,lane] at read
  · rw [ite_eq_right low]
    have shift : digit (packetWord tape (block+1) <<< (SimdWords.width*seam)) i =
        digit (packetWord tape (block+1)) (i-seam) := by
      nth_rewrite 1 [show i=seam+(i-seam) by omega]
      rw [←digit_drop]
      simp only [drop, Nat.shiftLeft_shiftRight]
    rw [shift]
    have idx : (start+i-1792)/128=block+1 := by dsimp only [block,pos,offset,seam] at *; omega
    have lane : (start+i-1792)%128=i-seam := by dsimp only [block,pos,offset,seam] at *; omega
    rwa [idx,lane] at read

theorem eitherPayment_feePage {tape : Prices} {start length height i : ℕ}
    {seed stopped : OfferColumns}
    (accepted : eitherPayment length height (feePage tape start length) seed stopped = some true)
    (first : 1792 ≤ start) (fits : length ≤ 128) (live : i < length) (before : start+i < height) :
    min (seed.atLane i) (stopped.atLane i) ≤ ((height*tape.fee height (start+i):ℕ):ℤ) := by
  simpa only [feePage_digit first fits live before] using eitherPayment_sound accepted live

#print axioms feePage_digit
#print axioms eitherPayment_feePage

end OppermannP2.CoupledLattice.Packed
