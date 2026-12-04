import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH2722
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H2722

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
  if hi : (q-1096)/8<26 then TerminalAlignedH2722.rows ⟨(q-1096)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride1112From664.row48, 3984,
  packedLowerTail% HighQuarterStride1112From664.row56, 3984,
  packedLowerTail% HighQuarterStride1112From664.output, 3984,
  packedLowerTail% HighQuarterStride1176From664.row8, 3984,
  packedLowerTail% HighQuarterStride1176From664.row16, 3984,
  packedLowerTail% HighQuarterStride1176From664.row24, 3984,
  packedLowerTail% HighQuarterStride1176From664.row32, 3984,
  packedLowerTail% HighQuarterStride1176From664.row40, 3984,
  packedLowerTail% HighQuarterStride1176From664.row48, 3984,
  packedLowerTail% HighQuarterStride1176From664.row56, 3984,
  packedLowerTail% HighQuarterStride1176From664.output, 3984,
  packedLowerTail% HighQuarterStride1240From664.row8, 3984,
  packedLowerTail% HighQuarterStride1240From664.row16, 3984,
  packedLowerTail% HighQuarterStride1240From664.row24, 3984,
  packedLowerTail% HighQuarterStride1240From664.row32, 3984,
  packedLowerTail% HighQuarterStride1240From664.row40, 3984,
  packedLowerTail% HighQuarterStride1240From664.row48, 3984,
  packedLowerTail% HighQuarterStride1240From664.row56, 3984,
  packedLowerTail% HighQuarterStride1240From664.output, 3984,
  packedLowerTail% HighQuarterStride1304From664.row8, 3984,
  packedLowerTail% HighQuarterStride1304From664.row16, 3984,
  packedLowerTail% HighQuarterStride1304From664.row24, 3984,
  packedLowerTail% HighQuarterStride1304From664.row32, 3984,
  packedLowerTail% HighQuarterStride1304From664.row40, 3984,
  packedLowerTail% HighQuarterStride1304From664.row48, 3984,
  packedLowerTail% HighQuarterStride1304From664.row56, 3984]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH2722.rows i) false) 3984 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-1096)/8<26 then lowerTails ⟨(q-1096)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 3984 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-3984)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1100 32 2722 10892 5396 25 102 =
      D9Terminal.credit creditRead 1100 32 2722 10892 5396 25 102 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 1100 32 i j
  have room : 3984 ≤ (b.address (offset 2722)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 102).map fun j =>
  if knownBox 1100 32 2722 10892 5396 (i,j) then
    let b := gridBox 1100 32 i j
    b.credit (creditRead b.leftEnd) (offset 2722) 1100 10892 5396
  else 0).sum

private theorem checked0 : rowCredit 0=6214850445 := by decide +kernel
private theorem checked1 : rowCredit 1=11677118985 := by decide +kernel
private theorem checked2 : rowCredit 2=10879411915 := by decide +kernel
private theorem checked3 : rowCredit 3=10115393591 := by decide +kernel
private theorem checked4 : rowCredit 4=9384299729 := by decide +kernel
private theorem checked5 : rowCredit 5=8685397278 := by decide +kernel
private theorem checked6 : rowCredit 6=8017982528 := by decide +kernel
private theorem checked7 : rowCredit 7=7381380229 := by decide +kernel
private theorem checked8 : rowCredit 8=6774943250 := by decide +kernel
private theorem checked9 : rowCredit 9=6198050819 := by decide +kernel
private theorem checked10 : rowCredit 10=5650108501 := by decide +kernel
private theorem checked11 : rowCredit 11=5130546696 := by decide +kernel
private theorem checked12 : rowCredit 12=4638820371 := by decide +kernel
private theorem checked13 : rowCredit 13=4174408282 := by decide +kernel
private theorem checked14 : rowCredit 14=3736811932 := by decide +kernel
private theorem checked15 : rowCredit 15=3325555510 := by decide +kernel
private theorem checked16 : rowCredit 16=2940184977 := by decide +kernel
private theorem checked17 : rowCredit 17=2580267429 := by decide +kernel
private theorem checked18 : rowCredit 18=2245390921 := by decide +kernel
private theorem checked19 : rowCredit 19=1935163713 := by decide +kernel
private theorem checked20 : rowCredit 20=1649213966 := by decide +kernel
private theorem checked21 : rowCredit 21=1387189321 := by decide +kernel
private theorem checked22 : rowCredit 22=1148756491 := by decide +kernel
private theorem checked23 : rowCredit 23=933601011 := by decide +kernel
private theorem checked24 : rowCredit 24=741426880 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![6214850445, 11677118985, 10879411915, 10115393591, 9384299729, 8685397278, 8017982528, 7381380229, 6774943250, 6198050819, 5650108501, 5130546696, 4638820371, 4174408282, 3736811932, 3325555510, 2940184977, 2580267429, 2245390921, 1935163713, 1649213966, 1387189321, 1148756491, 933601011, 741426880]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1100 32 2722 10892 5396 25 102 = 127546274770 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^10888 ≤ ((n+1)^2-1)^4)
    (cap : 10892≤ J) : (127546274770:ℝ)*5396*halfTableVolume n 1100 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 1100),halfTent n A m*refund (J:ℝ) 5396 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=1100) (step:=32) (height:=2722) (J₀:=10892) (Y:=5396)
    (rows:=25) (cols:=102) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 1100 i=1096+8*idx.val := by
        change endScore 1100 i=1096+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 1100 i-1096)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 1100 i)=TerminalAlignedH2722.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH2722.table_sound (a:=10888) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H2722
