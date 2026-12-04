import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH2216
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H2216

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
  if hi : (q-888)/8<26 then TerminalAlignedH2216.rows ⟨(q-888)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride920From664.row32, 4580,
  packedLowerTail% HighQuarterStride920From664.row40, 4580,
  packedLowerTail% HighQuarterStride920From664.row48, 4580,
  packedLowerTail% HighQuarterStride920From664.row56, 4580,
  packedLowerTail% HighQuarterStride920From664.output, 4580,
  packedLowerTail% HighQuarterStride984From664.row8, 4580,
  packedLowerTail% HighQuarterStride984From664.row16, 4580,
  packedLowerTail% HighQuarterStride984From664.row24, 4580,
  packedLowerTail% HighQuarterStride984From664.row32, 4580,
  packedLowerTail% HighQuarterStride984From664.row40, 4580,
  packedLowerTail% HighQuarterStride984From664.row48, 4580,
  packedLowerTail% HighQuarterStride984From664.row56, 4580,
  packedLowerTail% HighQuarterStride984From664.output, 4580,
  packedLowerTail% HighQuarterStride1048From664.row8, 4580,
  packedLowerTail% HighQuarterStride1048From664.row16, 4580,
  packedLowerTail% HighQuarterStride1048From664.row24, 4580,
  packedLowerTail% HighQuarterStride1048From664.row32, 4580,
  packedLowerTail% HighQuarterStride1048From664.row40, 4580,
  packedLowerTail% HighQuarterStride1048From664.row48, 4580,
  packedLowerTail% HighQuarterStride1048From664.row56, 4580,
  packedLowerTail% HighQuarterStride1048From664.output, 4580,
  packedLowerTail% HighQuarterStride1112From664.row8, 4580,
  packedLowerTail% HighQuarterStride1112From664.row16, 4580,
  packedLowerTail% HighQuarterStride1112From664.row24, 4580,
  packedLowerTail% HighQuarterStride1112From664.row32, 4580,
  packedLowerTail% HighQuarterStride1112From664.row40, 4580]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH2216.rows i) false) 4580 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-888)/8<26 then lowerTails ⟨(q-888)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 4580 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-4580)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 895 32 2216 8868 4384 25 83 =
      D9Terminal.credit creditRead 895 32 2216 8868 4384 25 83 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 895 32 i j
  have room : 4580 ≤ (b.address (offset 2216)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 83).map fun j =>
  if knownBox 895 32 2216 8868 4384 (i,j) then
    let b := gridBox 895 32 i j
    b.credit (creditRead b.leftEnd) (offset 2216) 895 8868 4384
  else 0).sum

private theorem checked0 : rowCredit 0=1965819321 := by decide +kernel
private theorem checked1 : rowCredit 1=14661843595 := by decide +kernel
private theorem checked2 : rowCredit 2=13445663554 := by decide +kernel
private theorem checked3 : rowCredit 3=12292232892 := by decide +kernel
private theorem checked4 : rowCredit 4=11199809954 := by decide +kernel
private theorem checked5 : rowCredit 5=10166740712 := by decide +kernel
private theorem checked6 : rowCredit 6=9191451061 := by decide +kernel
private theorem checked7 : rowCredit 7=8272447412 := by decide +kernel
private theorem checked8 : rowCredit 8=7408310267 := by decide +kernel
private theorem checked9 : rowCredit 9=6597693466 := by decide +kernel
private theorem checked10 : rowCredit 10=5839321054 := by decide +kernel
private theorem checked11 : rowCredit 11=5131983750 := by decide +kernel
private theorem checked12 : rowCredit 12=4474537777 := by decide +kernel
private theorem checked13 : rowCredit 13=3865902421 := by decide +kernel
private theorem checked14 : rowCredit 14=3305057437 := by decide +kernel
private theorem checked15 : rowCredit 15=2791041972 := by decide +kernel
private theorem checked16 : rowCredit 16=2322952485 := by decide +kernel
private theorem checked17 : rowCredit 17=1899941295 := by decide +kernel
private theorem checked18 : rowCredit 18=1521215363 := by decide +kernel
private theorem checked19 : rowCredit 19=1186034688 := by decide +kernel
private theorem checked20 : rowCredit 20=893711688 := by decide +kernel
private theorem checked21 : rowCredit 21=643610010 := by decide +kernel
private theorem checked22 : rowCredit 22=435143694 := by decide +kernel
private theorem checked23 : rowCredit 23=267776714 := by decide +kernel
private theorem checked24 : rowCredit 24=141022354 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![1965819321, 14661843595, 13445663554, 12292232892, 11199809954, 10166740712, 9191451061, 8272447412, 7408310267, 6597693466, 5839321054, 5131983750, 4474537777, 3865902421, 3305057437, 2791041972, 2322952485, 1899941295, 1521215363, 1186034688, 893711688, 643610010, 435143694, 267776714, 141022354]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 895 32 2216 8868 4384 25 83 = 129921264936 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^8864 ≤ ((n+1)^2-1)^4)
    (cap : 8868≤ J) : (129921264936:ℝ)*4384*halfTableVolume n 895 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 895),halfTent n A m*refund (J:ℝ) 4384 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=895) (step:=32) (height:=2216) (J₀:=8868) (Y:=4384)
    (rows:=25) (cols:=83) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 895 i=888+8*idx.val := by
        change endScore 895 i=888+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 895 i-888)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 895 i)=TerminalAlignedH2216.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH2216.table_sound (a:=8864) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H2216
