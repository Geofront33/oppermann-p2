import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH2184
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H2184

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
  if hi : (q-880)/8<26 then TerminalAlignedH2184.rows ⟨(q-880)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride920From664.row24, 4628,
  packedLowerTail% HighQuarterStride920From664.row32, 4628,
  packedLowerTail% HighQuarterStride920From664.row40, 4628,
  packedLowerTail% HighQuarterStride920From664.row48, 4628,
  packedLowerTail% HighQuarterStride920From664.row56, 4628,
  packedLowerTail% HighQuarterStride920From664.output, 4628,
  packedLowerTail% HighQuarterStride984From664.row8, 4628,
  packedLowerTail% HighQuarterStride984From664.row16, 4628,
  packedLowerTail% HighQuarterStride984From664.row24, 4628,
  packedLowerTail% HighQuarterStride984From664.row32, 4628,
  packedLowerTail% HighQuarterStride984From664.row40, 4628,
  packedLowerTail% HighQuarterStride984From664.row48, 4628,
  packedLowerTail% HighQuarterStride984From664.row56, 4628,
  packedLowerTail% HighQuarterStride984From664.output, 4628,
  packedLowerTail% HighQuarterStride1048From664.row8, 4628,
  packedLowerTail% HighQuarterStride1048From664.row16, 4628,
  packedLowerTail% HighQuarterStride1048From664.row24, 4628,
  packedLowerTail% HighQuarterStride1048From664.row32, 4628,
  packedLowerTail% HighQuarterStride1048From664.row40, 4628,
  packedLowerTail% HighQuarterStride1048From664.row48, 4628,
  packedLowerTail% HighQuarterStride1048From664.row56, 4628,
  packedLowerTail% HighQuarterStride1048From664.output, 4628,
  packedLowerTail% HighQuarterStride1112From664.row8, 4628,
  packedLowerTail% HighQuarterStride1112From664.row16, 4628,
  packedLowerTail% HighQuarterStride1112From664.row24, 4628,
  packedLowerTail% HighQuarterStride1112From664.row32, 4628]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH2184.rows i) false) 4628 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-880)/8<26 then lowerTails ⟨(q-880)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 4628 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-4628)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 882 32 2184 8740 4320 25 82 =
      D9Terminal.credit creditRead 882 32 2184 8740 4320 25 82 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 882 32 i j
  have room : 4628 ≤ (b.address (offset 2184)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 82).map fun j =>
  if knownBox 882 32 2184 8740 4320 (i,j) then
    let b := gridBox 882 32 i j
    b.credit (creditRead b.leftEnd) (offset 2184) 882 8740 4320
  else 0).sum

private theorem checked0 : rowCredit 0=11476873563 := by decide +kernel
private theorem checked1 : rowCredit 1=14087087058 := by decide +kernel
private theorem checked2 : rowCredit 2=12876490543 := by decide +kernel
private theorem checked3 : rowCredit 3=11730265956 := by decide +kernel
private theorem checked4 : rowCredit 4=10646627835 := by decide +kernel
private theorem checked5 : rowCredit 5=9623879569 := by decide +kernel
private theorem checked6 : rowCredit 6=8660412050 := by decide +kernel
private theorem checked7 : rowCredit 7=7754696651 := by decide +kernel
private theorem checked8 : rowCredit 8=6905285339 := by decide +kernel
private theorem checked9 : rowCredit 9=6110804855 := by decide +kernel
private theorem checked10 : rowCredit 10=5369955725 := by decide +kernel
private theorem checked11 : rowCredit 11=4681509311 := by decide +kernel
private theorem checked12 : rowCredit 12=4044304554 := by decide +kernel
private theorem checked13 : rowCredit 13=3457246738 := by decide +kernel
private theorem checked14 : rowCredit 14=2919305191 := by decide +kernel
private theorem checked15 : rowCredit 15=2429510987 := by decide +kernel
private theorem checked16 : rowCredit 16=1986955814 := by decide +kernel
private theorem checked17 : rowCredit 17=1590790164 := by decide +kernel
private theorem checked18 : rowCredit 18=1240222010 := by decide +kernel
private theorem checked19 : rowCredit 19=934515713 := by decide +kernel
private theorem checked20 : rowCredit 20=672990737 := by decide +kernel
private theorem checked21 : rowCredit 21=455021067 := by decide +kernel
private theorem checked22 : rowCredit 22=280034332 := by decide +kernel
private theorem checked23 : rowCredit 23=147511221 := by decide +kernel
private theorem checked24 : rowCredit 24=56985206 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![11476873563, 14087087058, 12876490543, 11730265956, 10646627835, 9623879569, 8660412050, 7754696651, 6905285339, 6110804855, 5369955725, 4681509311, 4044304554, 3457246738, 2919305191, 2429510987, 1986955814, 1590790164, 1240222010, 934515713, 672990737, 455021067, 280034332, 147511221, 56985206]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 882 32 2184 8740 4320 25 82 = 130139282189 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^8736 ≤ ((n+1)^2-1)^4)
    (cap : 8740≤ J) : (130139282189:ℝ)*4320*halfTableVolume n 882 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 882),halfTent n A m*refund (J:ℝ) 4320 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=882) (step:=32) (height:=2184) (J₀:=8740) (Y:=4320)
    (rows:=25) (cols:=82) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 882 i=880+8*idx.val := by
        change endScore 882 i=880+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 882 i-880)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 882 i)=TerminalAlignedH2184.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH2184.table_sound (a:=8736) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H2184
