import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH2816
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H2816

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
  if hi : (q-1136)/8<26 then TerminalAlignedH2816.rows ⟨(q-1136)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride1176From664.row24, 3876,
  packedLowerTail% HighQuarterStride1176From664.row32, 3876,
  packedLowerTail% HighQuarterStride1176From664.row40, 3876,
  packedLowerTail% HighQuarterStride1176From664.row48, 3876,
  packedLowerTail% HighQuarterStride1176From664.row56, 3876,
  packedLowerTail% HighQuarterStride1176From664.output, 3876,
  packedLowerTail% HighQuarterStride1240From664.row8, 3876,
  packedLowerTail% HighQuarterStride1240From664.row16, 3876,
  packedLowerTail% HighQuarterStride1240From664.row24, 3876,
  packedLowerTail% HighQuarterStride1240From664.row32, 3876,
  packedLowerTail% HighQuarterStride1240From664.row40, 3876,
  packedLowerTail% HighQuarterStride1240From664.row48, 3876,
  packedLowerTail% HighQuarterStride1240From664.row56, 3876,
  packedLowerTail% HighQuarterStride1240From664.output, 3876,
  packedLowerTail% HighQuarterStride1304From664.row8, 3876,
  packedLowerTail% HighQuarterStride1304From664.row16, 3876,
  packedLowerTail% HighQuarterStride1304From664.row24, 3876,
  packedLowerTail% HighQuarterStride1304From664.row32, 3876,
  packedLowerTail% HighQuarterStride1304From664.row40, 3876,
  packedLowerTail% HighQuarterStride1304From664.row48, 3876,
  packedLowerTail% HighQuarterStride1304From664.row56, 3876,
  packedLowerTail% HighQuarterStride1304From664.output, 3876,
  packedLowerTail% HighQuarterStride1368From664.row8, 3876,
  packedLowerTail% HighQuarterStride1368From664.row16, 3876,
  packedLowerTail% HighQuarterStride1368From664.row24, 3876,
  packedLowerTail% HighQuarterStride1368From664.row32, 3876]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH2816.rows i) false) 3876 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-1136)/8<26 then lowerTails ⟨(q-1136)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 3876 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-3876)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1138 32 2816 11268 5584 25 105 =
      D9Terminal.credit creditRead 1138 32 2816 11268 5584 25 105 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 1138 32 i j
  have room : 3876 ≤ (b.address (offset 2816)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 105).map fun j =>
  if knownBox 1138 32 2816 11268 5584 (i,j) then
    let b := gridBox 1138 32 i j
    b.credit (creditRead b.leftEnd) (offset 2816) 1138 11268 5584
  else 0).sum

private theorem checked0 : rowCredit 0=8891136756 := by decide +kernel
private theorem checked1 : rowCredit 1=11121699189 := by decide +kernel
private theorem checked2 : rowCredit 2=10382756578 := by decide +kernel
private theorem checked3 : rowCredit 3=9674100837 := by decide +kernel
private theorem checked4 : rowCredit 4=8995069276 := by decide +kernel
private theorem checked5 : rowCredit 5=8345025523 := by decide +kernel
private theorem checked6 : rowCredit 6=7723357645 := by decide +kernel
private theorem checked7 : rowCredit 7=7129478003 := by decide +kernel
private theorem checked8 : rowCredit 8=6562822441 := by decide +kernel
private theorem checked9 : rowCredit 9=6022848963 := by decide +kernel
private theorem checked10 : rowCredit 10=5509037869 := by decide +kernel
private theorem checked11 : rowCredit 11=5020890665 := by decide +kernel
private theorem checked12 : rowCredit 12=4557929236 := by decide +kernel
private theorem checked13 : rowCredit 13=4119695817 := by decide +kernel
private theorem checked14 : rowCredit 14=3705752017 := by decide +kernel
private theorem checked15 : rowCredit 15=3315678479 := by decide +kernel
private theorem checked16 : rowCredit 16=2949074366 := by decide +kernel
private theorem checked17 : rowCredit 17=2605556865 := by decide +kernel
private theorem checked18 : rowCredit 18=2284760882 := by decide +kernel
private theorem checked19 : rowCredit 19=1986338531 := by decide +kernel
private theorem checked20 : rowCredit 20=1709958791 := by decide +kernel
private theorem checked21 : rowCredit 21=1455307245 := by decide +kernel
private theorem checked22 : rowCredit 22=1222085687 := by decide +kernel
private theorem checked23 : rowCredit 23=1010011868 := by decide +kernel
private theorem checked24 : rowCredit 24=818819268 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![8891136756, 11121699189, 10382756578, 9674100837, 8995069276, 8345025523, 7723357645, 7129478003, 6562822441, 6022848963, 5509037869, 5020890665, 4557929236, 4119695817, 3705752017, 3315678479, 2949074366, 2605556865, 2284760882, 1986338531, 1709958791, 1455307245, 1222085687, 1010011868, 818819268]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1138 32 2816 11268 5584 25 105 = 127119192797 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^11264 ≤ ((n+1)^2-1)^4)
    (cap : 11268≤ J) : (127119192797:ℝ)*5584*halfTableVolume n 1138 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 1138),halfTent n A m*refund (J:ℝ) 5584 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=1138) (step:=32) (height:=2816) (J₀:=11268) (Y:=5584)
    (rows:=25) (cols:=105) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 1138 i=1136+8*idx.val := by
        change endScore 1138 i=1136+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 1138 i-1136)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 1138 i)=TerminalAlignedH2816.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH2816.table_sound (a:=11264) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H2816
