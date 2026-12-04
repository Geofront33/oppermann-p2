import OppermannP2.Analytic.D9TerminalPairs824

/-! Two refund readouts from the same eleven cofactor rows. -/

namespace OppermannP2.D9Terminal.H744

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale halfTableVolume)
open HalfTable.Packed
open DyadicPrimeMass (boundary)
open private readBank read_correct from OppermannP2.Analytic.D9TerminalPairs824

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 18000

private def rowCredit (h J cols i : ℕ) : ℕ :=
  ((List.range cols).map fun j =>
    if knownBox 333 8 h J 1454 (i,j) then
      let b := gridBox 333 8 i j
      b.credit (readBank b.leftEnd) (offset h) 333 J 1454
    else 0).sum

private theorem credit_eq {h J cols : ℕ} (last : h≤750) :
    credit (fun q => expandQuarter (H829.bank q)) 333 8 h J 1454 11 cols =
      ∑ i∈range 11,rowCredit h J cols i := by
  have replace : credit (fun q => expandQuarter (H829.bank q)) 333 8 h J 1454 11 cols =
      credit readBank 333 8 h J 1454 11 cols := by
    apply credit_congr _ _ (by decide)
    intro i hi j _ _
    apply read_correct
    · rw [gridBox_end]
      unfold endScore
      omega
    · unfold QuarterRectangle.address gridBox offset endScore
      dsimp only
      omega
  rw [replace,credit_by_rows _ _ _ _ _ _ _ (by decide : 0<8)]
  rfl

private theorem quote744 : (∑ i∈range 11,rowCredit 744 2980 104 i) = 25443398237 := by
  decide +kernel

private theorem quote750 : (∑ i∈range 11,rowCredit 750 3004 105 i) = 31319635407 := by
  decide +kernel

private theorem refund_from_read {n A h J₀ J cols F : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^(4*h)≤((n+1)^2-1)^4) (last : h≤750) (yh : 1454≤J₀) (higher : J₀≤J)
    (quote : (∑ i∈range 11,rowCredit h J₀ cols i)=F) :
    (F:ℝ)*1454*halfTableVolume n 333 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 333),halfTent n A m*refund (J:ℝ) 1454 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio :=
    SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have small : 2≤n := (by decide : 2≤2^48).trans hn
  have bound := credit_sound (z:=333) (step:=8) (height:=h) (J₀:=J₀) (J:=J)
    (Y:=1454) (rows:=11) (cols:=cols) theta ratio small hA (by decide) (by decide)
    (by decide) yh higher (fun q => expandQuarter (H829.bank q)) (fun i hi => by
      let idx : Fin 64 := ⟨i,by omega⟩
      have scoreIdx : endScore 333 i=336+8*idx.val := by
        unfold endScore
        dsimp [idx]
        omega
      have index : (endScore 333 i-336)/8=idx.val := by rw [scoreIdx]; omega
      have read : H829.bank (endScore 333 i)=TerminalAlignedH829.rows idx := by
        simp only [H829.bank,index,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH829.table_sound (a:=4*h) idx hn (by omega) height)
  rwa [credit_eq last,quote] at bound

theorem refund744 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2976≤((n+1)^2-1)^4) (higher : 2980≤J) :
    (25443398237:ℝ)*1454*halfTableVolume n 333 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 333),halfTent n A m*refund (J:ℝ) 1454 m :=
  refund_from_read (h:=744) hn hA height (by decide) (by decide) higher quote744

theorem refund750 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^3000≤((n+1)^2-1)^4) (higher : 3004≤J) :
    (31319635407:ℝ)*1454*halfTableVolume n 333 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 333),halfTent n A m*refund (J:ℝ) 1454 m :=
  refund_from_read (h:=750) hn hA height (by decide) (by decide) higher quote750

#print axioms refund744
#print axioms refund750

end OppermannP2.D9Terminal.H744
