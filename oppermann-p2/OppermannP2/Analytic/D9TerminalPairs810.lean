import OppermannP2.Analytic.D9TerminalPairs824

/-! A fixed refund at height 810 from the first eleven rows of the existing cofactor bank. -/

namespace OppermannP2.D9Terminal.H810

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
  ((List.range 240).map fun j =>
    if knownBox 333 4 810 3244 1599 (i,j) then
      let b := gridBox 333 4 i j
      b.credit (readBank b.leftEnd) (offset 810) 333 3244 1599
    else 0).sum

private theorem credit_eq :
    credit (fun q => expandQuarter (H829.bank q)) 333 4 810 3244 1599 11 240 =
      ∑ i∈range 11,rowCredit i := by
  have replace : credit (fun q => expandQuarter (H829.bank q)) 333 4 810 3244 1599 11 240 =
      credit readBank 333 4 810 3244 1599 11 240 := by
    apply credit_congr _ _ (by decide)
    intro i hi j _ _
    apply read_correct
    · rw [gridBox_end]
      unfold endScore
      omega
    · unfold QuarterRectangle.address gridBox offset endScore
      dsimp only
      omega
  rw [replace,credit_by_rows _ _ _ _ _ _ _ (by decide : 0<4)]
  rfl

private theorem quote : (∑ i∈range 11,rowCredit i) = 111929807584 := by
  decide +kernel

theorem refund_read {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^3240≤((n+1)^2-1)^4) (higher : 3244≤J) :
    (111929807584:ℝ)*1599*halfTableVolume n 333 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 333),halfTent n A m*refund (J:ℝ) 1599 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio :=
    SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have small : 2≤n := (by decide : 2≤2^48).trans hn
  have bound := credit_sound (z:=333) (step:=4) (height:=810) (J₀:=3244) (J:=J)
    (Y:=1599) (rows:=11) (cols:=240) theta ratio small hA (by decide) (by decide)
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
      exact TerminalAlignedH829.table_sound (a:=3240) idx hn (by decide) height)
  rwa [credit_eq,quote] at bound

#print axioms refund_read

end OppermannP2.D9Terminal.H810
