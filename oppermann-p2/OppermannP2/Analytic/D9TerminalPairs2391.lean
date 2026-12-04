import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH2391
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H2391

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
  if hi : (q-960)/8<26 then TerminalAlignedH2391.rows ⟨(q-960)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride984From664.row40, 4374,
  packedLowerTail% HighQuarterStride984From664.row48, 4374,
  packedLowerTail% HighQuarterStride984From664.row56, 4374,
  packedLowerTail% HighQuarterStride984From664.output, 4374,
  packedLowerTail% HighQuarterStride1048From664.row8, 4374,
  packedLowerTail% HighQuarterStride1048From664.row16, 4374,
  packedLowerTail% HighQuarterStride1048From664.row24, 4374,
  packedLowerTail% HighQuarterStride1048From664.row32, 4374,
  packedLowerTail% HighQuarterStride1048From664.row40, 4374,
  packedLowerTail% HighQuarterStride1048From664.row48, 4374,
  packedLowerTail% HighQuarterStride1048From664.row56, 4374,
  packedLowerTail% HighQuarterStride1048From664.output, 4374,
  packedLowerTail% HighQuarterStride1112From664.row8, 4374,
  packedLowerTail% HighQuarterStride1112From664.row16, 4374,
  packedLowerTail% HighQuarterStride1112From664.row24, 4374,
  packedLowerTail% HighQuarterStride1112From664.row32, 4374,
  packedLowerTail% HighQuarterStride1112From664.row40, 4374,
  packedLowerTail% HighQuarterStride1112From664.row48, 4374,
  packedLowerTail% HighQuarterStride1112From664.row56, 4374,
  packedLowerTail% HighQuarterStride1112From664.output, 4374,
  packedLowerTail% HighQuarterStride1176From664.row8, 4374,
  packedLowerTail% HighQuarterStride1176From664.row16, 4374,
  packedLowerTail% HighQuarterStride1176From664.row24, 4374,
  packedLowerTail% HighQuarterStride1176From664.row32, 4374,
  packedLowerTail% HighQuarterStride1176From664.row40, 4374,
  packedLowerTail% HighQuarterStride1176From664.row48, 4374]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH2391.rows i) false) 4374 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-960)/8<26 then lowerTails ⟨(q-960)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 4374 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-4374)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 966 32 2391 9568 4734 25 90 =
      D9Terminal.credit creditRead 966 32 2391 9568 4734 25 90 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 966 32 i j
  have room : 4374 ≤ (b.address (offset 2391)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 90).map fun j =>
  if knownBox 966 32 2391 9568 4734 (i,j) then
    let b := gridBox 966 32 i j
    b.credit (creditRead b.leftEnd) (offset 2391) 966 9568 4734
  else 0).sum

private theorem checked0 : rowCredit 0=3599282133 := by decide +kernel
private theorem checked1 : rowCredit 1=13463128225 := by decide +kernel
private theorem checked2 : rowCredit 2=12423025779 := by decide +kernel
private theorem checked3 : rowCredit 3=11432774418 := by decide +kernel
private theorem checked4 : rowCredit 4=10491091084 := by decide +kernel
private theorem checked5 : rowCredit 5=9596750150 := by decide +kernel
private theorem checked6 : rowCredit 6=8748583057 := by decide +kernel
private theorem checked7 : rowCredit 7=7945475232 := by decide +kernel
private theorem checked8 : rowCredit 8=7186364136 := by decide +kernel
private theorem checked9 : rowCredit 9=6470237992 := by decide +kernel
private theorem checked10 : rowCredit 10=5796132603 := by decide +kernel
private theorem checked11 : rowCredit 11=5163131468 := by decide +kernel
private theorem checked12 : rowCredit 12=4570363263 := by decide +kernel
private theorem checked13 : rowCredit 13=4017000048 := by decide +kernel
private theorem checked14 : rowCredit 14=3502257005 := by decide +kernel
private theorem checked15 : rowCredit 15=3025390331 := by decide +kernel
private theorem checked16 : rowCredit 16=2585696477 := by decide +kernel
private theorem checked17 : rowCredit 17=2182511008 := by decide +kernel
private theorem checked18 : rowCredit 18=1815219521 := by decide +kernel
private theorem checked19 : rowCredit 19=1483224937 := by decide +kernel
private theorem checked20 : rowCredit 20=1185970891 := by decide +kernel
private theorem checked21 : rowCredit 21=922940682 := by decide +kernel
private theorem checked22 : rowCredit 22=693652847 := by decide +kernel
private theorem checked23 : rowCredit 23=497660545 := by decide +kernel
private theorem checked24 : rowCredit 24=334551146 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![3599282133, 13463128225, 12423025779, 11432774418, 10491091084, 9596750150, 8748583057, 7945475232, 7186364136, 6470237992, 5796132603, 5163131468, 4570363263, 4017000048, 3502257005, 3025390331, 2585696477, 2182511008, 1815219521, 1483224937, 1185970891, 922940682, 693652847, 497660545, 334551146]

private theorem row_eq (i : Fin 25) : rowCredit i.val=rowQuotes i := by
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
  · exact checked24

private def rowQuote (i : ℕ) : ℕ :=
  if hi : i<25 then rowQuotes ⟨i,hi⟩ else 0

private theorem credit_exact :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 966 32 2391 9568 4734 25 90 = 129132414978 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^9564 ≤ ((n+1)^2-1)^4)
    (cap : 9568≤ J) : (129132414978:ℝ)*4734*halfTableVolume n 966 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 966),halfTent n A m*refund (J:ℝ) 4734 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=966) (step:=32) (height:=2391) (J₀:=9568) (Y:=4734)
    (rows:=25) (cols:=90) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 966 i=960+8*idx.val := by
        change endScore 966 i=960+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 966 i-960)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 966 i)=TerminalAlignedH2391.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH2391.table_sound (a:=9564) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H2391
