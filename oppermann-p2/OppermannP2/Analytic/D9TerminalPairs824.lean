import OppermannP2.Analytic.D9TerminalPairsSmallBank829

/-! A fixed refund at height 824 from the first eleven rows of the existing cofactor bank. -/

namespace OppermannP2.D9Terminal.H824

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (Table scale halfTableVolume)
open HalfTable.Packed (expandQuarter)
open HalfTable.Packed
open DyadicPrimeMass (boundary)
open private firstTails firstTails_checked from OppermannP2.Analytic.D9TerminalPairsSmallBank829

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 18000

private def readBank (q : ℕ) : Table := fun _ s =>
  if h : (q-336)/8<12 then
    LegendreP2.FiniteSieve.SimdWords.digit (firstTails ⟨(q-336)/8,h⟩) ((s+3)/4-6200)
  else 0

private theorem read_correct {q s : ℕ} (within : (q-336)/8<12) (address : 6200≤(s+3)/4) :
    expandQuarter (H829.bank q) false s=readBank q false s := by
  unfold H829.bank readBank
  rw [dite_eq_left (show (q-336)/8<64 by omega),dite_eq_left within,← firstTails_checked]
  simp only [expandQuarter,HalfTable.Packed.read,LegendreP2.FiniteSieve.SimdWords.digit_drop,
    Nat.add_sub_of_le address]

private def rowCredit (i : ℕ) : ℕ :=
  ((List.range 247).map fun j =>
    if knownBox 333 4 824 3300 1614 (i,j) then
      let b := gridBox 333 4 i j
      b.credit (readBank b.leftEnd) (offset 824) 333 3300 1614
    else 0).sum

private theorem credit_eq :
    credit (fun q => expandQuarter (H829.bank q)) 333 4 824 3300 1614 11 247 =
      ∑ i∈range 11,rowCredit i := by
  have replace : credit (fun q => expandQuarter (H829.bank q)) 333 4 824 3300 1614 11 247 =
      credit readBank 333 4 824 3300 1614 11 247 := by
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

private theorem quote : (∑ i∈range 11,rowCredit i) = 141597032892 := by
  decide +kernel

theorem refund_read {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^3296≤((n+1)^2-1)^4) (higher : 3300≤J) :
    (141597032892:ℝ)*1614*halfTableVolume n 333 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 333),halfTent n A m*refund (J:ℝ) 1614 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio :=
    SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have small : 2≤n := (by decide : 2≤2^48).trans hn
  have bound := credit_sound (z:=333) (step:=4) (height:=824) (J₀:=3300) (J:=J)
    (Y:=1614) (rows:=11) (cols:=247) theta ratio small hA (by decide) (by decide)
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
      exact TerminalAlignedH829.table_sound (a:=3296) idx hn (by decide) height)
  rwa [credit_eq,quote] at bound

#print axioms refund_read

end OppermannP2.D9Terminal.H824
