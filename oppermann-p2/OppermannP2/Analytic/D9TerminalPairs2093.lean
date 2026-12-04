import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH2093
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H2093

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
  if hi : (q-840)/8<26 then TerminalAlignedH2093.rows ⟨(q-840)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride856From664.row48, 4730,
  packedLowerTail% HighQuarterStride856From664.row56, 4730,
  packedLowerTail% HighQuarterStride856From664.output, 4730,
  packedLowerTail% HighQuarterStride920From664.row8, 4730,
  packedLowerTail% HighQuarterStride920From664.row16, 4730,
  packedLowerTail% HighQuarterStride920From664.row24, 4730,
  packedLowerTail% HighQuarterStride920From664.row32, 4730,
  packedLowerTail% HighQuarterStride920From664.row40, 4730,
  packedLowerTail% HighQuarterStride920From664.row48, 4730,
  packedLowerTail% HighQuarterStride920From664.row56, 4730,
  packedLowerTail% HighQuarterStride920From664.output, 4730,
  packedLowerTail% HighQuarterStride984From664.row8, 4730,
  packedLowerTail% HighQuarterStride984From664.row16, 4730,
  packedLowerTail% HighQuarterStride984From664.row24, 4730,
  packedLowerTail% HighQuarterStride984From664.row32, 4730,
  packedLowerTail% HighQuarterStride984From664.row40, 4730,
  packedLowerTail% HighQuarterStride984From664.row48, 4730,
  packedLowerTail% HighQuarterStride984From664.row56, 4730,
  packedLowerTail% HighQuarterStride984From664.output, 4730,
  packedLowerTail% HighQuarterStride1048From664.row8, 4730,
  packedLowerTail% HighQuarterStride1048From664.row16, 4730,
  packedLowerTail% HighQuarterStride1048From664.row24, 4730,
  packedLowerTail% HighQuarterStride1048From664.row32, 4730,
  packedLowerTail% HighQuarterStride1048From664.row40, 4730,
  packedLowerTail% HighQuarterStride1048From664.row48, 4730,
  packedLowerTail% HighQuarterStride1048From664.row56, 4730]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH2093.rows i) false) 4730 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-840)/8<26 then lowerTails ⟨(q-840)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 4730 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-4730)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 846 32 2093 8376 4138 25 79 =
      D9Terminal.credit creditRead 846 32 2093 8376 4138 25 79 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 846 32 i j
  have room : 4730 ≤ (b.address (offset 2093)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 79).map fun j =>
  if knownBox 846 32 2093 8376 4138 (i,j) then
    let b := gridBox 846 32 i j
    b.credit (creditRead b.leftEnd) (offset 2093) 846 8376 4138
  else 0).sum

private theorem checked0 : rowCredit 0=4105117044 := by decide +kernel
private theorem checked1 : rowCredit 1=15204798111 := by decide +kernel
private theorem checked2 : rowCredit 2=13859777170 := by decide +kernel
private theorem checked3 : rowCredit 3=12588709665 := by decide +kernel
private theorem checked4 : rowCredit 4=11389441256 := by decide +kernel
private theorem checked5 : rowCredit 5=10259932294 := by decide +kernel
private theorem checked6 : rowCredit 6=9198249111 := by decide +kernel
private theorem checked7 : rowCredit 7=8202560191 := by decide +kernel
private theorem checked8 : rowCredit 8=7271134124 := by decide +kernel
private theorem checked9 : rowCredit 9=6402333187 := by decide +kernel
private theorem checked10 : rowCredit 10=5594610256 := by decide +kernel
private theorem checked11 : rowCredit 11=4846506806 := by decide +kernel
private theorem checked12 : rowCredit 12=4156647697 := by decide +kernel
private theorem checked13 : rowCredit 13=3523740287 := by decide +kernel
private theorem checked14 : rowCredit 14=2946570237 := by decide +kernel
private theorem checked15 : rowCredit 15=2424000122 := by decide +kernel
private theorem checked16 : rowCredit 16=1954967084 := by decide +kernel
private theorem checked17 : rowCredit 17=1538480514 := by decide +kernel
private theorem checked18 : rowCredit 18=1173620809 := by decide +kernel
private theorem checked19 : rowCredit 19=859537739 := by decide +kernel
private theorem checked20 : rowCredit 20=595449043 := by decide +kernel
private theorem checked21 : rowCredit 21=380639563 := by decide +kernel
private theorem checked22 : rowCredit 22=214460331 := by decide +kernel
private theorem checked23 : rowCredit 23=96327955 := by decide +kernel
private theorem checked24 : rowCredit 24=25724257 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![4105117044, 15204798111, 13859777170, 12588709665, 11389441256, 10259932294, 9198249111, 8202560191, 7271134124, 6402333187, 5594610256, 4846506806, 4156647697, 3523740287, 2946570237, 2424000122, 1954967084, 1538480514, 1173620809, 859537739, 595449043, 380639563, 214460331, 96327955, 25724257]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 846 32 2093 8376 4138 25 79 = 128813334853 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^8372 ≤ ((n+1)^2-1)^4)
    (cap : 8376≤ J) : (128813334853:ℝ)*4138*halfTableVolume n 846 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 846),halfTent n A m*refund (J:ℝ) 4138 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=846) (step:=32) (height:=2093) (J₀:=8376) (Y:=4138)
    (rows:=25) (cols:=79) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 846 i=840+8*idx.val := by
        change endScore 846 i=840+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 846 i-840)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 846 i)=TerminalAlignedH2093.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH2093.table_sound (a:=8372) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H2093
