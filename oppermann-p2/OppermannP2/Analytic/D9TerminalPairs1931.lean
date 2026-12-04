import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH1931
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H1931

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
  if hi : (q-776)/8<26 then TerminalAlignedH1931.rows ⟨(q-776)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride792From664.row48, 4926,
  packedLowerTail% HighQuarterStride792From664.row56, 4926,
  packedLowerTail% HighQuarterStride792From664.output, 4926,
  packedLowerTail% HighQuarterStride856From664.row8, 4926,
  packedLowerTail% HighQuarterStride856From664.row16, 4926,
  packedLowerTail% HighQuarterStride856From664.row24, 4926,
  packedLowerTail% HighQuarterStride856From664.row32, 4926,
  packedLowerTail% HighQuarterStride856From664.row40, 4926,
  packedLowerTail% HighQuarterStride856From664.row48, 4926,
  packedLowerTail% HighQuarterStride856From664.row56, 4926,
  packedLowerTail% HighQuarterStride856From664.output, 4926,
  packedLowerTail% HighQuarterStride920From664.row8, 4926,
  packedLowerTail% HighQuarterStride920From664.row16, 4926,
  packedLowerTail% HighQuarterStride920From664.row24, 4926,
  packedLowerTail% HighQuarterStride920From664.row32, 4926,
  packedLowerTail% HighQuarterStride920From664.row40, 4926,
  packedLowerTail% HighQuarterStride920From664.row48, 4926,
  packedLowerTail% HighQuarterStride920From664.row56, 4926,
  packedLowerTail% HighQuarterStride920From664.output, 4926,
  packedLowerTail% HighQuarterStride984From664.row8, 4926,
  packedLowerTail% HighQuarterStride984From664.row16, 4926,
  packedLowerTail% HighQuarterStride984From664.row24, 4926,
  packedLowerTail% HighQuarterStride984From664.row32, 4926,
  packedLowerTail% HighQuarterStride984From664.row40, 4926,
  packedLowerTail% HighQuarterStride984From664.row48, 4926,
  packedLowerTail% HighQuarterStride984From664.row56, 4926]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH1931.rows i) false) 4926 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-776)/8<26 then lowerTails ⟨(q-776)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 4926 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-4926)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 780 32 1931 7728 3814 25 72 =
      D9Terminal.credit creditRead 780 32 1931 7728 3814 25 72 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 780 32 i j
  have room : 4926 ≤ (b.address (offset 1931)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 72).map fun j =>
  if knownBox 780 32 1931 7728 3814 (i,j) then
    let b := gridBox 780 32 i j
    b.credit (creditRead b.leftEnd) (offset 1931) 780 7728 3814
  else 0).sum

private theorem checked0 : rowCredit 0=8788085569 := by decide +kernel
private theorem checked1 : rowCredit 1=16085153689 := by decide +kernel
private theorem checked2 : rowCredit 2=14530942520 := by decide +kernel
private theorem checked3 : rowCredit 3=13070034779 := by decide +kernel
private theorem checked4 : rowCredit 4=11699514024 := by decide +kernel
private theorem checked5 : rowCredit 5=10416634873 := by decide +kernel
private theorem checked6 : rowCredit 6=9218808002 := by decide +kernel
private theorem checked7 : rowCredit 7=8103590598 := by decide +kernel
private theorem checked8 : rowCredit 8=7068687351 := by decide +kernel
private theorem checked9 : rowCredit 9=6111938414 := by decide +kernel
private theorem checked10 : rowCredit 10=5231316148 := by decide +kernel
private theorem checked11 : rowCredit 11=4424919835 := by decide +kernel
private theorem checked12 : rowCredit 12=3690970319 := by decide +kernel
private theorem checked13 : rowCredit 13=3027807182 := by decide +kernel
private theorem checked14 : rowCredit 14=2433883628 := by decide +kernel
private theorem checked15 : rowCredit 15=1907763442 := by decide +kernel
private theorem checked16 : rowCredit 16=1448118511 := by decide +kernel
private theorem checked17 : rowCredit 17=1053725584 := by decide +kernel
private theorem checked18 : rowCredit 18=723464221 := by decide +kernel
private theorem checked19 : rowCredit 19=456315140 := by decide +kernel
private theorem checked20 : rowCredit 20=251358479 := by decide +kernel
private theorem checked21 : rowCredit 21=107772927 := by decide +kernel
private theorem checked22 : rowCredit 22=24834913 := by decide +kernel
private theorem checked23 : rowCredit 23=1918454 := by decide +kernel
private theorem checked24 : rowCredit 24=0 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![8788085569, 16085153689, 14530942520, 13070034779, 11699514024, 10416634873, 9218808002, 8103590598, 7068687351, 6111938414, 5231316148, 4424919835, 3690970319, 3027807182, 2433883628, 1907763442, 1448118511, 1053725584, 723464221, 456315140, 251358479, 107772927, 24834913, 1918454, 0]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 780 32 1931 7728 3814 25 72 = 129877558602 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^7724 ≤ ((n+1)^2-1)^4)
    (cap : 7728≤ J) : (129877558602:ℝ)*3814*halfTableVolume n 780 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 780),halfTent n A m*refund (J:ℝ) 3814 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=780) (step:=32) (height:=1931) (J₀:=7728) (Y:=3814)
    (rows:=25) (cols:=72) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 780 i=776+8*idx.val := by
        change endScore 780 i=776+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 780 i-776)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 780 i)=TerminalAlignedH1931.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH1931.table_sound (a:=7724) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H1931
