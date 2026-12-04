import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH2153
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H2153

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
  if hi : (q-864)/8<26 then TerminalAlignedH2153.rows ⟨(q-864)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride920From664.row8, 4658,
  packedLowerTail% HighQuarterStride920From664.row16, 4658,
  packedLowerTail% HighQuarterStride920From664.row24, 4658,
  packedLowerTail% HighQuarterStride920From664.row32, 4658,
  packedLowerTail% HighQuarterStride920From664.row40, 4658,
  packedLowerTail% HighQuarterStride920From664.row48, 4658,
  packedLowerTail% HighQuarterStride920From664.row56, 4658,
  packedLowerTail% HighQuarterStride920From664.output, 4658,
  packedLowerTail% HighQuarterStride984From664.row8, 4658,
  packedLowerTail% HighQuarterStride984From664.row16, 4658,
  packedLowerTail% HighQuarterStride984From664.row24, 4658,
  packedLowerTail% HighQuarterStride984From664.row32, 4658,
  packedLowerTail% HighQuarterStride984From664.row40, 4658,
  packedLowerTail% HighQuarterStride984From664.row48, 4658,
  packedLowerTail% HighQuarterStride984From664.row56, 4658,
  packedLowerTail% HighQuarterStride984From664.output, 4658,
  packedLowerTail% HighQuarterStride1048From664.row8, 4658,
  packedLowerTail% HighQuarterStride1048From664.row16, 4658,
  packedLowerTail% HighQuarterStride1048From664.row24, 4658,
  packedLowerTail% HighQuarterStride1048From664.row32, 4658,
  packedLowerTail% HighQuarterStride1048From664.row40, 4658,
  packedLowerTail% HighQuarterStride1048From664.row48, 4658,
  packedLowerTail% HighQuarterStride1048From664.row56, 4658,
  packedLowerTail% HighQuarterStride1048From664.output, 4658,
  packedLowerTail% HighQuarterStride1112From664.row8, 4658,
  packedLowerTail% HighQuarterStride1112From664.row16, 4658]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH2153.rows i) false) 4658 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-864)/8<26 then lowerTails ⟨(q-864)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 4658 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-4658)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 870 32 2153 8616 4258 25 81 =
      D9Terminal.credit creditRead 870 32 2153 8616 4258 25 81 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 870 32 i j
  have room : 4658 ≤ (b.address (offset 2153)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 81).map fun j =>
  if knownBox 870 32 2153 8616 4258 (i,j) then
    let b := gridBox 870 32 i j
    b.credit (creditRead b.leftEnd) (offset 2153) 870 8616 4258
  else 0).sum

private theorem checked0 : rowCredit 0=3997890875 := by decide +kernel
private theorem checked1 : rowCredit 1=14841052814 := by decide +kernel
private theorem checked2 : rowCredit 2=13566194386 := by decide +kernel
private theorem checked3 : rowCredit 3=12359379055 := by decide +kernel
private theorem checked4 : rowCredit 4=11218674564 := by decide +kernel
private theorem checked5 : rowCredit 5=10142248636 := by decide +kernel
private theorem checked6 : rowCredit 6=9128361505 := by decide +kernel
private theorem checked7 : rowCredit 7=8175362645 := by decide +kernel
private theorem checked8 : rowCredit 8=7281689206 := by decide +kernel
private theorem checked9 : rowCredit 9=6445859566 := by decide +kernel
private theorem checked10 : rowCredit 10=5666473071 := by decide +kernel
private theorem checked11 : rowCredit 11=4942204786 := by decide +kernel
private theorem checked12 : rowCredit 12=4271804298 := by decide +kernel
private theorem checked13 : rowCredit 13=3654092954 := by decide +kernel
private theorem checked14 : rowCredit 14=3087960915 := by decide +kernel
private theorem checked15 : rowCredit 15=2572365848 := by decide +kernel
private theorem checked16 : rowCredit 16=2106330833 := by decide +kernel
private theorem checked17 : rowCredit 17=1688942340 := by decide +kernel
private theorem checked18 : rowCredit 18=1319349095 := by decide +kernel
private theorem checked19 : rowCredit 19=996760561 := by decide +kernel
private theorem checked20 : rowCredit 20=720445799 := by decide +kernel
private theorem checked21 : rowCredit 21=489732513 := by decide +kernel
private theorem checked22 : rowCredit 22=304006132 := by decide +kernel
private theorem checked23 : rowCredit 23=162709357 := by decide +kernel
private theorem checked24 : rowCredit 24=65341582 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![3997890875, 14841052814, 13566194386, 12359379055, 11218674564, 10142248636, 9128361505, 8175362645, 7281689206, 6445859566, 5666473071, 4942204786, 4271804298, 3654092954, 3087960915, 2572365848, 2106330833, 1688942340, 1319349095, 996760561, 720445799, 489732513, 304006132, 162709357, 65341582]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 870 32 2153 8616 4258 25 81 = 129205233336 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^8612 ≤ ((n+1)^2-1)^4)
    (cap : 8616≤ J) : (129205233336:ℝ)*4258*halfTableVolume n 870 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 870),halfTent n A m*refund (J:ℝ) 4258 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=870) (step:=32) (height:=2153) (J₀:=8616) (Y:=4258)
    (rows:=25) (cols:=81) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 870 i=864+8*idx.val := by
        change endScore 870 i=864+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 870 i-864)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 870 i)=TerminalAlignedH2153.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH2153.table_sound (a:=8612) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H2153
