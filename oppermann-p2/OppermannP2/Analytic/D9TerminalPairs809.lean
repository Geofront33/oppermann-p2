import OppermannP2.Analytic.D9TerminalPairs824

/-! A fixed refund at height 809 from the first eleven rows of the existing cofactor bank. -/

namespace OppermannP2.D9Terminal.H809

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (Table scale halfTableVolume)
open HalfTable.Packed (expandQuarter)
open HalfTable.Packed
open DyadicPrimeMass (boundary)
open private readBank read_correct from OppermannP2.Analytic.D9TerminalPairs824

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 18000

private def rowCredit (i : ℕ) : ℕ :=
  ((List.range 478).map fun j =>
    if knownBox 333 2 809 3240 1599 (i,j) then
      let b := gridBox 333 2 i j
      b.credit (readBank b.leftEnd) (offset 809) 333 3240 1599
    else 0).sum

private theorem credit_eq :
    credit (fun q => expandQuarter (H829.bank q)) 333 2 809 3240 1599 11 478 =
      ∑ i∈range 11,rowCredit i := by
  have replace : credit (fun q => expandQuarter (H829.bank q)) 333 2 809 3240 1599 11 478 =
      credit readBank 333 2 809 3240 1599 11 478 := by
    apply credit_congr _ _ (by decide)
    intro i hi j _ _
    apply read_correct
    · rw [gridBox_end]
      unfold endScore
      omega
    · unfold QuarterRectangle.address gridBox offset endScore
      dsimp only
      omega
  rw [replace,credit_by_rows _ _ _ _ _ _ _ (by decide : 0<2)]
  rfl

private theorem row0 : rowCredit 0 = 14106171208 := by decide +kernel
private theorem row1 : rowCredit 1 = 30206379558 := by decide +kernel
private theorem row2 : rowCredit 2 = 22957503585 := by decide +kernel
private theorem row3 : rowCredit 3 = 16821568181 := by decide +kernel
private theorem row4 : rowCredit 4 = 11727483647 := by decide +kernel
private theorem row5 : rowCredit 5 = 7613574952 := by decide +kernel
private theorem row6 : rowCredit 6 = 4427414693 := by decide +kernel
private theorem row7 : rowCredit 7 = 2124739810 := by decide +kernel
private theorem row8 : rowCredit 8 = 669181467 := by decide +kernel
private theorem row9 : rowCredit 9 = 31841128 := by decide +kernel
private theorem row10 : rowCredit 10 = 0 := by decide +kernel

private def rowQuote (i : ℕ) : ℕ := (#[14106171208, 30206379558, 22957503585, 16821568181, 11727483647, 7613574952, 4427414693, 2124739810, 669181467, 31841128, 0][i]?).getD 0

private theorem row_eq (i : ℕ) (live : i ∈ range 11) : rowCredit i = rowQuote i := by
  have inside := mem_range.mp live
  interval_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10

private theorem quote : (∑ i∈range 11,rowCredit i) = 110685858229 := by
  rw [sum_congr rfl row_eq]
  decide +kernel

theorem refund_read {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^3236≤((n+1)^2-1)^4) (higher : 3240≤J) :
    (110685858229:ℝ)*1599*halfTableVolume n 333 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 333),halfTent n A m*refund (J:ℝ) 1599 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio :=
    SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have small : 2≤n := (by decide : 2≤2^48).trans hn
  have bound := credit_sound (z:=333) (step:=2) (height:=809) (J₀:=3240) (J:=J)
    (Y:=1599) (rows:=11) (cols:=478) theta ratio small hA (by decide) (by decide)
    (by decide) (by decide) higher (fun q => expandQuarter (H829.bank q)) (fun i hi => by
      let idx : Fin 64 := ⟨i,by omega⟩
      have scoreIdx : endScore 333 i=336+8*idx.val := by
        unfold endScore
        dsimp [idx]
        omega
      have index : (endScore 333 i-336)/8=idx.val := by rw [scoreIdx]; omega
      have read : H829.bank (endScore 333 i)=TerminalAlignedH829.rows idx := by
        simp only [H829.bank,index,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH829.table_sound (a:=3236) idx hn (by decide) height)
  rwa [credit_eq,quote] at bound

#print axioms refund_read

end OppermannP2.D9Terminal.H809
