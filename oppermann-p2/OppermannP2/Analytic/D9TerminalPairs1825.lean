import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH1825
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H1825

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
  if hi : (q-736)/8<27 then TerminalAlignedH1825.rows ⟨(q-736)/8,hi⟩ else (0,0)

private def lowerTails : Fin 27 → ℕ := ![
  packedLowerTail% HighQuarterStride792From664.row8, 5058,
  packedLowerTail% HighQuarterStride792From664.row16, 5058,
  packedLowerTail% HighQuarterStride792From664.row24, 5058,
  packedLowerTail% HighQuarterStride792From664.row32, 5058,
  packedLowerTail% HighQuarterStride792From664.row40, 5058,
  packedLowerTail% HighQuarterStride792From664.row48, 5058,
  packedLowerTail% HighQuarterStride792From664.row56, 5058,
  packedLowerTail% HighQuarterStride792From664.output, 5058,
  packedLowerTail% HighQuarterStride856From664.row8, 5058,
  packedLowerTail% HighQuarterStride856From664.row16, 5058,
  packedLowerTail% HighQuarterStride856From664.row24, 5058,
  packedLowerTail% HighQuarterStride856From664.row32, 5058,
  packedLowerTail% HighQuarterStride856From664.row40, 5058,
  packedLowerTail% HighQuarterStride856From664.row48, 5058,
  packedLowerTail% HighQuarterStride856From664.row56, 5058,
  packedLowerTail% HighQuarterStride856From664.output, 5058,
  packedLowerTail% HighQuarterStride920From664.row8, 5058,
  packedLowerTail% HighQuarterStride920From664.row16, 5058,
  packedLowerTail% HighQuarterStride920From664.row24, 5058,
  packedLowerTail% HighQuarterStride920From664.row32, 5058,
  packedLowerTail% HighQuarterStride920From664.row40, 5058,
  packedLowerTail% HighQuarterStride920From664.row48, 5058,
  packedLowerTail% HighQuarterStride920From664.row56, 5058,
  packedLowerTail% HighQuarterStride920From664.output, 5058,
  packedLowerTail% HighQuarterStride984From664.row8, 5058,
  packedLowerTail% HighQuarterStride984From664.row16, 5058,
  packedLowerTail% HighQuarterStride984From664.row24, 5058]

private theorem tails_checked (i : Fin 27) :
    drop (lane (TerminalAlignedH1825.rows i) false) 5058 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-736)/8<27 then lowerTails ⟨(q-736)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 5058 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-5058)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 737 16 1825 7304 3610 26 136 =
      D9Terminal.credit creditRead 737 16 1825 7304 3610 26 136 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 737 16 i j
  have room : 5058 ≤ (b.address (offset 1825)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 136).map fun j =>
  if knownBox 737 16 1825 7304 3610 (i,j) then
    let b := gridBox 737 16 i j
    b.credit (creditRead b.leftEnd) (offset 1825) 737 7304 3610
  else 0).sum

private theorem checked0 : rowCredit 0=16001505161 := by decide +kernel
private theorem checked1 : rowCredit 1=16521452190 := by decide +kernel
private theorem checked2 : rowCredit 2=14823908278 := by decide +kernel
private theorem checked3 : rowCredit 3=13234682775 := by decide +kernel
private theorem checked4 : rowCredit 4=11750232268 := by decide +kernel
private theorem checked5 : rowCredit 5=10367231694 := by decide +kernel
private theorem checked6 : rowCredit 6=9082552442 := by decide +kernel
private theorem checked7 : rowCredit 7=7893260275 := by decide +kernel
private theorem checked8 : rowCredit 8=6796605416 := by decide +kernel
private theorem checked9 : rowCredit 9=5790009776 := by decide +kernel
private theorem checked10 : rowCredit 10=4871066602 := by decide +kernel
private theorem checked11 : rowCredit 11=4037529805 := by decide +kernel
private theorem checked12 : rowCredit 12=3287307148 := by decide +kernel
private theorem checked13 : rowCredit 13=2618458260 := by decide +kernel
private theorem checked14 : rowCredit 14=2029187105 := by decide +kernel
private theorem checked15 : rowCredit 15=1517838839 := by decide +kernel
private theorem checked16 : rowCredit 16=1082896043 := by decide +kernel
private theorem checked17 : rowCredit 17=722975421 := by decide +kernel
private theorem checked18 : rowCredit 18=436825639 := by decide +kernel
private theorem checked19 : rowCredit 19=223325014 := by decide +kernel
private theorem checked20 : rowCredit 20=81480225 := by decide +kernel
private theorem checked21 : rowCredit 21=10425546 := by decide +kernel
private theorem checked22 : rowCredit 22=0 := by decide +kernel
private theorem checked23 : rowCredit 23=0 := by decide +kernel
private theorem checked24 : rowCredit 24=0 := by decide +kernel
private theorem checked25 : rowCredit 25=0 := by decide +kernel

private def rowQuotes : Fin 26 → ℕ := ![16001505161, 16521452190, 14823908278, 13234682775, 11750232268, 10367231694, 9082552442, 7893260275, 6796605416, 5790009776, 4871066602, 4037529805, 3287307148, 2618458260, 2029187105, 1517838839, 1082896043, 722975421, 436825639, 223325014, 81480225, 10425546, 0, 0, 0, 0]

private theorem row_eq (i : Fin 26) : rowCredit i.val=rowQuotes i := by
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
  · exact checked25

private def rowQuote (i : ℕ) : ℕ :=
  if hi : i<26 then rowQuotes ⟨i,hi⟩ else 0

private theorem credit_exact :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 737 16 1825 7304 3610 26 136 = 133180755922 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 26) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^7300 ≤ ((n+1)^2-1)^4)
    (cap : 7304≤ J) : (133180755922:ℝ)*3610*halfTableVolume n 737 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 737),halfTent n A m*refund (J:ℝ) 3610 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=737) (step:=16) (height:=1825) (J₀:=7304) (Y:=3610)
    (rows:=26) (cols:=136) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 27 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 737 i=736+8*idx.val := by
        change endScore 737 i=736+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 737 i-736)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 737 i)=TerminalAlignedH1825.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH1825.table_sound (a:=7300) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H1825
