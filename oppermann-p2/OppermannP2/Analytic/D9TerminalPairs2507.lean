import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH2507
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H2507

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
  if hi : (q-1008)/8<26 then TerminalAlignedH2507.rows ⟨(q-1008)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride1048From664.row24, 4238,
  packedLowerTail% HighQuarterStride1048From664.row32, 4238,
  packedLowerTail% HighQuarterStride1048From664.row40, 4238,
  packedLowerTail% HighQuarterStride1048From664.row48, 4238,
  packedLowerTail% HighQuarterStride1048From664.row56, 4238,
  packedLowerTail% HighQuarterStride1048From664.output, 4238,
  packedLowerTail% HighQuarterStride1112From664.row8, 4238,
  packedLowerTail% HighQuarterStride1112From664.row16, 4238,
  packedLowerTail% HighQuarterStride1112From664.row24, 4238,
  packedLowerTail% HighQuarterStride1112From664.row32, 4238,
  packedLowerTail% HighQuarterStride1112From664.row40, 4238,
  packedLowerTail% HighQuarterStride1112From664.row48, 4238,
  packedLowerTail% HighQuarterStride1112From664.row56, 4238,
  packedLowerTail% HighQuarterStride1112From664.output, 4238,
  packedLowerTail% HighQuarterStride1176From664.row8, 4238,
  packedLowerTail% HighQuarterStride1176From664.row16, 4238,
  packedLowerTail% HighQuarterStride1176From664.row24, 4238,
  packedLowerTail% HighQuarterStride1176From664.row32, 4238,
  packedLowerTail% HighQuarterStride1176From664.row40, 4238,
  packedLowerTail% HighQuarterStride1176From664.row48, 4238,
  packedLowerTail% HighQuarterStride1176From664.row56, 4238,
  packedLowerTail% HighQuarterStride1176From664.output, 4238,
  packedLowerTail% HighQuarterStride1240From664.row8, 4238,
  packedLowerTail% HighQuarterStride1240From664.row16, 4238,
  packedLowerTail% HighQuarterStride1240From664.row24, 4238,
  packedLowerTail% HighQuarterStride1240From664.row32, 4238]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH2507.rows i) false) 4238 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-1008)/8<26 then lowerTails ⟨(q-1008)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 4238 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-4238)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1013 32 2507 10032 4966 25 94 =
      D9Terminal.credit creditRead 1013 32 2507 10032 4966 25 94 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 1013 32 i j
  have room : 4238 ≤ (b.address (offset 2507)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 94).map fun j =>
  if knownBox 1013 32 2507 10032 4966 (i,j) then
    let b := gridBox 1013 32 i j
    b.credit (creditRead b.leftEnd) (offset 2507) 1013 10032 4966
  else 0).sum

private theorem checked0 : rowCredit 0=5102889869 := by decide +kernel
private theorem checked1 : rowCredit 1=12739600501 := by decide +kernel
private theorem checked2 : rowCredit 2=11797498414 := by decide +kernel
private theorem checked3 : rowCredit 3=10898551682 := by decide +kernel
private theorem checked4 : rowCredit 4=10041699381 := by decide +kernel
private theorem checked5 : rowCredit 5=9225928199 := by decide +kernel
private theorem checked6 : rowCredit 6=8450269086 := by decide +kernel
private theorem checked7 : rowCredit 7=7713794913 := by decide +kernel
private theorem checked8 : rowCredit 8=7015620939 := by decide +kernel
private theorem checked9 : rowCredit 9=6354901813 := by decide +kernel
private theorem checked10 : rowCredit 10=5730830829 := by decide +kernel
private theorem checked11 : rowCredit 11=5142638631 := by decide +kernel
private theorem checked12 : rowCredit 12=4589591777 := by decide +kernel
private theorem checked13 : rowCredit 13=4070992129 := by decide +kernel
private theorem checked14 : rowCredit 14=3586175342 := by decide +kernel
private theorem checked15 : rowCredit 15=3134510022 := by decide +kernel
private theorem checked16 : rowCredit 16=2715397073 := by decide +kernel
private theorem checked17 : rowCredit 17=2328268584 := by decide +kernel
private theorem checked18 : rowCredit 18=1972587137 := by decide +kernel
private theorem checked19 : rowCredit 19=1647845262 := by decide +kernel
private theorem checked20 : rowCredit 20=1353564578 := by decide +kernel
private theorem checked21 : rowCredit 21=1089295431 := by decide +kernel
private theorem checked22 : rowCredit 22=854616198 := by decide +kernel
private theorem checked23 : rowCredit 23=649132970 := by decide +kernel
private theorem checked24 : rowCredit 24=472479120 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![5102889869, 12739600501, 11797498414, 10898551682, 10041699381, 9225928199, 8450269086, 7713794913, 7015620939, 6354901813, 5730830829, 5142638631, 4589591777, 4070992129, 3586175342, 3134510022, 2715397073, 2328268584, 1972587137, 1647845262, 1353564578, 1089295431, 854616198, 649132970, 472479120]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1013 32 2507 10032 4966 25 94 = 128678679880 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^10028 ≤ ((n+1)^2-1)^4)
    (cap : 10032≤ J) : (128678679880:ℝ)*4966*halfTableVolume n 1013 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 1013),halfTent n A m*refund (J:ℝ) 4966 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=1013) (step:=32) (height:=2507) (J₀:=10032) (Y:=4966)
    (rows:=25) (cols:=94) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 1013 i=1008+8*idx.val := by
        change endScore 1013 i=1008+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 1013 i-1008)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 1013 i)=TerminalAlignedH2507.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH2507.table_sound (a:=10028) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H2507
