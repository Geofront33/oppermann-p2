import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH2429
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H2429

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
  if hi : (q-976)/8<26 then TerminalAlignedH2429.rows ⟨(q-976)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride984From664.row56, 4330,
  packedLowerTail% HighQuarterStride984From664.output, 4330,
  packedLowerTail% HighQuarterStride1048From664.row8, 4330,
  packedLowerTail% HighQuarterStride1048From664.row16, 4330,
  packedLowerTail% HighQuarterStride1048From664.row24, 4330,
  packedLowerTail% HighQuarterStride1048From664.row32, 4330,
  packedLowerTail% HighQuarterStride1048From664.row40, 4330,
  packedLowerTail% HighQuarterStride1048From664.row48, 4330,
  packedLowerTail% HighQuarterStride1048From664.row56, 4330,
  packedLowerTail% HighQuarterStride1048From664.output, 4330,
  packedLowerTail% HighQuarterStride1112From664.row8, 4330,
  packedLowerTail% HighQuarterStride1112From664.row16, 4330,
  packedLowerTail% HighQuarterStride1112From664.row24, 4330,
  packedLowerTail% HighQuarterStride1112From664.row32, 4330,
  packedLowerTail% HighQuarterStride1112From664.row40, 4330,
  packedLowerTail% HighQuarterStride1112From664.row48, 4330,
  packedLowerTail% HighQuarterStride1112From664.row56, 4330,
  packedLowerTail% HighQuarterStride1112From664.output, 4330,
  packedLowerTail% HighQuarterStride1176From664.row8, 4330,
  packedLowerTail% HighQuarterStride1176From664.row16, 4330,
  packedLowerTail% HighQuarterStride1176From664.row24, 4330,
  packedLowerTail% HighQuarterStride1176From664.row32, 4330,
  packedLowerTail% HighQuarterStride1176From664.row40, 4330,
  packedLowerTail% HighQuarterStride1176From664.row48, 4330,
  packedLowerTail% HighQuarterStride1176From664.row56, 4330,
  packedLowerTail% HighQuarterStride1176From664.output, 4330]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH2429.rows i) false) 4330 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-976)/8<26 then lowerTails ⟨(q-976)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 4330 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-4330)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 981 32 2429 9720 4810 25 91 =
      D9Terminal.credit creditRead 981 32 2429 9720 4810 25 91 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 981 32 i j
  have room : 4330 ≤ (b.address (offset 2429)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 91).map fun j =>
  if knownBox 981 32 2429 9720 4810 (i,j) then
    let b := gridBox 981 32 i j
    b.credit (creditRead b.leftEnd) (offset 2429) 981 9720 4810
  else 0).sum

private theorem checked0 : rowCredit 0=5289571911 := by decide +kernel
private theorem checked1 : rowCredit 1=13178938711 := by decide +kernel
private theorem checked2 : rowCredit 2=12174620738 := by decide +kernel
private theorem checked3 : rowCredit 3=11217755477 := by decide +kernel
private theorem checked4 : rowCredit 4=10307141151 := by decide +kernel
private theorem checked5 : rowCredit 5=9441629807 := by decide +kernel
private theorem checked6 : rowCredit 6=8620125321 := by decide +kernel
private theorem checked7 : rowCredit 7=7841582164 := by decide +kernel
private theorem checked8 : rowCredit 8=7105001881 := by decide +kernel
private theorem checked9 : rowCredit 9=6409433503 := by decide +kernel
private theorem checked10 : rowCredit 10=5753970789 := by decide +kernel
private theorem checked11 : rowCredit 11=5137750217 := by decide +kernel
private theorem checked12 : rowCredit 12=4559950944 := by decide +kernel
private theorem checked13 : rowCredit 13=4019792425 := by decide +kernel
private theorem checked14 : rowCredit 14=3516533603 := by decide +kernel
private theorem checked15 : rowCredit 15=3049471737 := by decide +kernel
private theorem checked16 : rowCredit 16=2617941214 := by decide +kernel
private theorem checked17 : rowCredit 17=2221312872 := by decide +kernel
private theorem checked18 : rowCredit 18=1858992831 := by decide +kernel
private theorem checked19 : rowCredit 19=1530421752 := by decide +kernel
private theorem checked20 : rowCredit 20=1235074267 := by decide +kernel
private theorem checked21 : rowCredit 21=972458126 := by decide +kernel
private theorem checked22 : rowCredit 22=742113699 := by decide +kernel
private theorem checked23 : rowCredit 23=543613535 := by decide +kernel
private theorem checked24 : rowCredit 24=376561820 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![5289571911, 13178938711, 12174620738, 11217755477, 10307141151, 9441629807, 8620125321, 7841582164, 7105001881, 6409433503, 5753970789, 5137750217, 4559950944, 4019792425, 3516533603, 3049471737, 2617941214, 2221312872, 1858992831, 1530421752, 1235074267, 972458126, 742113699, 543613535, 376561820]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 981 32 2429 9720 4810 25 91 = 129721760495 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^9716 ≤ ((n+1)^2-1)^4)
    (cap : 9720≤ J) : (129721760495:ℝ)*4810*halfTableVolume n 981 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 981),halfTent n A m*refund (J:ℝ) 4810 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=981) (step:=32) (height:=2429) (J₀:=9720) (Y:=4810)
    (rows:=25) (cols:=91) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 981 i=976+8*idx.val := by
        change endScore 981 i=976+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 981 i-976)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 981 i)=TerminalAlignedH2429.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH2429.table_sound (a:=9716) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H2429
