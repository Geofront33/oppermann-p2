import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH3427
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H3427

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
  if hi : (q-1384)/8<23 then TerminalAlignedH3427.rows ⟨(q-1384)/8,hi⟩ else (0,0)

private def lowerTails : Fin 23 → ℕ := ![
  packedLowerTail% HighQuarterStride1432From664.row16, 3150,
  packedLowerTail% HighQuarterStride1432From664.row24, 3150,
  packedLowerTail% HighQuarterStride1432From664.row32, 3150,
  packedLowerTail% HighQuarterStride1432From664.row40, 3150,
  packedLowerTail% HighQuarterStride1432From664.row48, 3150,
  packedLowerTail% HighQuarterStride1432From664.row56, 3150,
  packedLowerTail% HighQuarterStride1432From664.output, 3150,
  packedLowerTail% HighD3RefundPilot.output, 3150,
  packedLowerTail% TerminalStride1504.row8, 3150,
  packedLowerTail% TerminalStride1504.row16, 3150,
  packedLowerTail% TerminalStride1504.row24, 3150,
  packedLowerTail% TerminalStride1504.row32, 3150,
  packedLowerTail% TerminalStride1504.row40, 3150,
  packedLowerTail% TerminalStride1504.row48, 3150,
  packedLowerTail% TerminalStride1504.row56, 3150,
  packedLowerTail% TerminalStride1504.output, 3150,
  packedLowerTail% TerminalStride1560.row8, 3150,
  packedLowerTail% TerminalStride1560.row16, 3150,
  packedLowerTail% TerminalStride1560.row24, 3150,
  packedLowerTail% TerminalStride1560.row32, 3150,
  packedLowerTail% TerminalStride1560.row40, 3150,
  packedLowerTail% TerminalStride1560.row48, 3150,
  packedLowerTail% TerminalStride1560.output, 3150]

private theorem tails_checked (i : Fin 23) :
    drop (lane (TerminalAlignedH3427.rows i) false) 3150 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-1384)/8<23 then lowerTails ⟨(q-1384)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 3150 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-3150)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1385 32 3427 13712 6806 22 128 =
      D9Terminal.credit creditRead 1385 32 3427 13712 6806 22 128 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 1385 32 i j
  have room : 3150 ≤ (b.address (offset 3427)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 128).map fun j =>
  if knownBox 1385 32 3427 13712 6806 (i,j) then
    let b := gridBox 1385 32 i j
    b.credit (creditRead b.leftEnd) (offset 3427) 1385 13712 6806
  else 0).sum

private theorem checked0 : rowCredit 0=8495801738 := by decide +kernel
private theorem checked1 : rowCredit 1=9202464725 := by decide +kernel
private theorem checked2 : rowCredit 2=8700278674 := by decide +kernel
private theorem checked3 : rowCredit 3=8214959877 := by decide +kernel
private theorem checked4 : rowCredit 4=7746202395 := by decide +kernel
private theorem checked5 : rowCredit 5=7293710051 := by decide +kernel
private theorem checked6 : rowCredit 6=6857196256 := by decide +kernel
private theorem checked7 : rowCredit 7=6436383505 := by decide +kernel
private theorem checked8 : rowCredit 8=6031003443 := by decide +kernel
private theorem checked9 : rowCredit 9=5640796486 := by decide +kernel
private theorem checked10 : rowCredit 10=5265511445 := by decide +kernel
private theorem checked11 : rowCredit 11=4904905600 := by decide +kernel
private theorem checked12 : rowCredit 12=4558744274 := by decide +kernel
private theorem checked13 : rowCredit 13=4226800719 := by decide +kernel
private theorem checked14 : rowCredit 14=3908855931 := by decide +kernel
private theorem checked15 : rowCredit 15=3604698407 := by decide +kernel
private theorem checked16 : rowCredit 16=3314124081 := by decide +kernel
private theorem checked17 : rowCredit 17=3036936072 := by decide +kernel
private theorem checked18 : rowCredit 18=2772944533 := by decide +kernel
private theorem checked19 : rowCredit 19=2521966578 := by decide +kernel
private theorem checked20 : rowCredit 20=2283826058 := by decide +kernel
private theorem checked21 : rowCredit 21=2058353463 := by decide +kernel

private def rowQuotes : Fin 22 → ℕ := ![8495801738, 9202464725, 8700278674, 8214959877, 7746202395, 7293710051, 6857196256, 6436383505, 6031003443, 5640796486, 5265511445, 4904905600, 4558744274, 4226800719, 3908855931, 3604698407, 3314124081, 3036936072, 2772944533, 2521966578, 2283826058, 2058353463]

private theorem row_eq (i : Fin 22) : rowCredit i.val=rowQuotes i := by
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

private def rowQuote (i : ℕ) : ℕ :=
  if hi : i<22 then rowQuotes ⟨i,hi⟩ else 0

private theorem credit_exact :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1385 32 3427 13712 6806 22 128 = 117076464311 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 22) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^13708 ≤ ((n+1)^2-1)^4)
    (cap : 13712≤ J) : (117076464311:ℝ)*6806*halfTableVolume n 1385 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 1385),halfTent n A m*refund (J:ℝ) 6806 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=1385) (step:=32) (height:=3427) (J₀:=13712) (Y:=6806)
    (rows:=22) (cols:=128) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 23 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 1385 i=1384+8*idx.val := by
        change endScore 1385 i=1384+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 1385 i-1384)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 1385 i)=TerminalAlignedH3427.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH3427.table_sound (a:=13708) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H3427
