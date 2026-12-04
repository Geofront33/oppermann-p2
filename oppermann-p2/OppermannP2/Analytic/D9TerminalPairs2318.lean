import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH2318
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H2318

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (Table scale halfTableVolume)
open HalfTable.Packed (Rows expandQuarter lane)
open HalfTable.Packed
open HalfTable.Packed.HighReadout
open DyadicPrimeMass (boundary)
open LegendreP2.FiniteSieve.SimdWords (digit digit_drop drop)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 18000

noncomputable def bank (q : ℕ) : Rows :=
  if hi : (q-936)/8<25 then TerminalAlignedH2318.rows ⟨(q-936)/8,hi⟩ else (0,0)

private def lowerTails : Fin 25 → ℕ := ![
  packedLowerTail% HighQuarterStride984From664.row16, 4472,
  packedLowerTail% HighQuarterStride984From664.row24, 4472,
  packedLowerTail% HighQuarterStride984From664.row32, 4472,
  packedLowerTail% HighQuarterStride984From664.row40, 4472,
  packedLowerTail% HighQuarterStride984From664.row48, 4472,
  packedLowerTail% HighQuarterStride984From664.row56, 4472,
  packedLowerTail% HighQuarterStride984From664.output, 4472,
  packedLowerTail% HighQuarterStride1048From664.row8, 4472,
  packedLowerTail% HighQuarterStride1048From664.row16, 4472,
  packedLowerTail% HighQuarterStride1048From664.row24, 4472,
  packedLowerTail% HighQuarterStride1048From664.row32, 4472,
  packedLowerTail% HighQuarterStride1048From664.row40, 4472,
  packedLowerTail% HighQuarterStride1048From664.row48, 4472,
  packedLowerTail% HighQuarterStride1048From664.row56, 4472,
  packedLowerTail% HighQuarterStride1048From664.output, 4472,
  packedLowerTail% HighQuarterStride1112From664.row8, 4472,
  packedLowerTail% HighQuarterStride1112From664.row16, 4472,
  packedLowerTail% HighQuarterStride1112From664.row24, 4472,
  packedLowerTail% HighQuarterStride1112From664.row32, 4472,
  packedLowerTail% HighQuarterStride1112From664.row40, 4472,
  packedLowerTail% HighQuarterStride1112From664.row48, 4472,
  packedLowerTail% HighQuarterStride1112From664.row56, 4472,
  packedLowerTail% HighQuarterStride1112From664.output, 4472,
  packedLowerTail% HighQuarterStride1176From664.row8, 4472,
  packedLowerTail% HighQuarterStride1176From664.row16, 4472]

private theorem tails_checked (i : Fin 25) :
    drop (lane (TerminalAlignedH2318.rows i) false) 4472 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-936)/8<25 then lowerTails ⟨(q-936)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 4472 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-4472)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 936 32 2318 9276 4588 24 87 =
      D9Terminal.credit creditRead 936 32 2318 9276 4588 24 87 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 936 32 i j
  have room : 4472 ≤ (b.address (offset 2318)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 87).map fun j =>
  if knownBox 936 32 2318 9276 4588 (i,j) then
    let b := gridBox 936 32 i j
    b.credit (creditRead b.leftEnd) (offset 2318) 936 9276 4588
  else 0).sum

private theorem checked0 : rowCredit 0=14217278194 := by decide +kernel
private theorem checked1 : rowCredit 1=13095469010 := by decide +kernel
private theorem checked2 : rowCredit 2=12028762295 := by decide +kernel
private theorem checked3 : rowCredit 3=11015688040 := by decide +kernel
private theorem checked4 : rowCredit 4=10054845815 := by decide +kernel
private theorem checked5 : rowCredit 5=9144900233 := by decide +kernel
private theorem checked6 : rowCredit 6=8284580257 := by decide +kernel
private theorem checked7 : rowCredit 7=7472676423 := by decide +kernel
private theorem checked8 : rowCredit 8=6708037381 := by decide +kernel
private theorem checked9 : rowCredit 9=5989569142 := by decide +kernel
private theorem checked10 : rowCredit 10=5316232373 := by decide +kernel
private theorem checked11 : rowCredit 11=4687040632 := by decide +kernel
private theorem checked12 : rowCredit 12=4101059006 := by decide +kernel
private theorem checked13 : rowCredit 13=3557401599 := by decide +kernel
private theorem checked14 : rowCredit 14=3055231191 := by decide +kernel
private theorem checked15 : rowCredit 15=2593757241 := by decide +kernel
private theorem checked16 : rowCredit 16=2172234424 := by decide +kernel
private theorem checked17 : rowCredit 17=1789962138 := by decide +kernel
private theorem checked18 : rowCredit 18=1446282977 := by decide +kernel
private theorem checked19 : rowCredit 19=1140581982 := by decide +kernel
private theorem checked20 : rowCredit 20=872285824 := by decide +kernel
private theorem checked21 : rowCredit 21=640862044 := by decide +kernel
private theorem checked22 : rowCredit 22=445818516 := by decide +kernel
private theorem checked23 : rowCredit 23=286702887 := by decide +kernel

private def rowQuotes : Fin 24 → ℕ := ![14217278194, 13095469010, 12028762295, 11015688040, 10054845815, 9144900233, 8284580257, 7472676423, 6708037381, 5989569142, 5316232373, 4687040632, 4101059006, 3557401599, 3055231191, 2593757241, 2172234424, 1789962138, 1446282977, 1140581982, 872285824, 640862044, 445818516, 286702887]

private theorem row_eq (i : Fin 24) : rowCredit i.val=rowQuotes i := by
  fin_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23

private def rowQuote (i : ℕ) : ℕ :=
  if hi : i<24 then rowQuotes ⟨i,hi⟩ else 0

private theorem credit_exact :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 936 32 2318 9276 4588 24 87 = 130117259624 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 24) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^9272 ≤ ((n+1)^2-1)^4)
    (cap : 9276≤ J) : (130117259624:ℝ)*4588*halfTableVolume n 936 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 936),halfTent n A m*refund (J:ℝ) 4588 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=936) (step:=32) (height:=2318) (J₀:=9276) (Y:=4588)
    (rows:=24) (cols:=87) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 25 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 936 i=936+8*idx.val := by
        change endScore 936 i=936+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 936 i-936)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 936 i)=TerminalAlignedH2318.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH2318.table_sound (a:=9272) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H2318
