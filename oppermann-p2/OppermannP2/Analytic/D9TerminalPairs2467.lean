import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH2467
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H2467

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
  if hi : (q-992)/8<26 then TerminalAlignedH2467.rows ⟨(q-992)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride1048From664.row8, 4286,
  packedLowerTail% HighQuarterStride1048From664.row16, 4286,
  packedLowerTail% HighQuarterStride1048From664.row24, 4286,
  packedLowerTail% HighQuarterStride1048From664.row32, 4286,
  packedLowerTail% HighQuarterStride1048From664.row40, 4286,
  packedLowerTail% HighQuarterStride1048From664.row48, 4286,
  packedLowerTail% HighQuarterStride1048From664.row56, 4286,
  packedLowerTail% HighQuarterStride1048From664.output, 4286,
  packedLowerTail% HighQuarterStride1112From664.row8, 4286,
  packedLowerTail% HighQuarterStride1112From664.row16, 4286,
  packedLowerTail% HighQuarterStride1112From664.row24, 4286,
  packedLowerTail% HighQuarterStride1112From664.row32, 4286,
  packedLowerTail% HighQuarterStride1112From664.row40, 4286,
  packedLowerTail% HighQuarterStride1112From664.row48, 4286,
  packedLowerTail% HighQuarterStride1112From664.row56, 4286,
  packedLowerTail% HighQuarterStride1112From664.output, 4286,
  packedLowerTail% HighQuarterStride1176From664.row8, 4286,
  packedLowerTail% HighQuarterStride1176From664.row16, 4286,
  packedLowerTail% HighQuarterStride1176From664.row24, 4286,
  packedLowerTail% HighQuarterStride1176From664.row32, 4286,
  packedLowerTail% HighQuarterStride1176From664.row40, 4286,
  packedLowerTail% HighQuarterStride1176From664.row48, 4286,
  packedLowerTail% HighQuarterStride1176From664.row56, 4286,
  packedLowerTail% HighQuarterStride1176From664.output, 4286,
  packedLowerTail% HighQuarterStride1240From664.row8, 4286,
  packedLowerTail% HighQuarterStride1240From664.row16, 4286]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH2467.rows i) false) 4286 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-992)/8<26 then lowerTails ⟨(q-992)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 4286 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-4286)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 997 32 2467 9872 4886 25 92 =
      D9Terminal.credit creditRead 997 32 2467 9872 4886 25 92 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 997 32 i j
  have room : 4286 ≤ (b.address (offset 2467)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 92).map fun j =>
  if knownBox 997 32 2467 9872 4886 (i,j) then
    let b := gridBox 997 32 i j
    b.credit (creditRead b.leftEnd) (offset 2467) 997 9872 4886
  else 0).sum

private theorem checked0 : rowCredit 0=5179026906 := by decide +kernel
private theorem checked1 : rowCredit 1=12915053630 := by decide +kernel
private theorem checked2 : rowCredit 2=11943751755 := by decide +kernel
private theorem checked3 : rowCredit 3=11017700095 := by decide +kernel
private theorem checked4 : rowCredit 4=10135770640 := by decide +kernel
private theorem checked5 : rowCredit 5=9296886002 := by decide +kernel
private theorem checked6 : rowCredit 6=8500015539 := by decide +kernel
private theorem checked7 : rowCredit 7=7744176092 := by decide +kernel
private theorem checked8 : rowCredit 8=7028428958 := by decide +kernel
private theorem checked9 : rowCredit 9=6351877729 := by decide +kernel
private theorem checked10 : rowCredit 10=5713668457 := by decide +kernel
private theorem checked11 : rowCredit 11=5112986985 := by decide +kernel
private theorem checked12 : rowCredit 12=4549058180 := by decide +kernel
private theorem checked13 : rowCredit 13=4021144665 := by decide +kernel
private theorem checked14 : rowCredit 14=3528545504 := by decide +kernel
private theorem checked15 : rowCredit 15=3070595580 := by decide +kernel
private theorem checked16 : rowCredit 16=2646664214 := by decide +kernel
private theorem checked17 : rowCredit 17=2256154395 := by decide +kernel
private theorem checked18 : rowCredit 18=1898502134 := by decide +kernel
private theorem checked19 : rowCredit 19=1573175497 := by decide +kernel
private theorem checked20 : rowCredit 20=1279673991 := by decide +kernel
private theorem checked21 : rowCredit 21=1017528055 := by decide +kernel
private theorem checked22 : rowCredit 22=786298355 := by decide +kernel
private theorem checked23 : rowCredit 23=585575462 := by decide +kernel
private theorem checked24 : rowCredit 24=414979339 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![5179026906, 12915053630, 11943751755, 11017700095, 10135770640, 9296886002, 8500015539, 7744176092, 7028428958, 6351877729, 5713668457, 5112986985, 4549058180, 4021144665, 3528545504, 3070595580, 2646664214, 2256154395, 1898502134, 1573175497, 1279673991, 1017528055, 786298355, 585575462, 414979339]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 997 32 2467 9872 4886 25 92 = 128567238159 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^9868 ≤ ((n+1)^2-1)^4)
    (cap : 9872≤ J) : (128567238159:ℝ)*4886*halfTableVolume n 997 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 997),halfTent n A m*refund (J:ℝ) 4886 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=997) (step:=32) (height:=2467) (J₀:=9872) (Y:=4886)
    (rows:=25) (cols:=92) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 997 i=992+8*idx.val := by
        change endScore 997 i=992+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 997 i-992)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 997 i)=TerminalAlignedH2467.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH2467.table_sound (a:=9868) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H2467
