import OppermannP2.Analytic.D9TerminalPairs926
import OppermannP2.Analytic.D9TerminalSpatial

/-! Read the first twenty-two rows of the checked height-926 pair bank from address 5800. -/

namespace OppermannP2.D9Terminal.SharedZ374

open Finset LegendreP2 FineD9 SievePointwise
open H926 (bank)
open HalfTable (Table scale halfTableVolume)
open HalfTable.Packed (Rows expandQuarter lane)
open HalfTable.Packed
open HalfTable.Packed.HighReadout
open DyadicPrimeMass (boundary)
open LegendreP2.FiniteSieve.SimdWords (digit digit_drop drop)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 18000

private def firstTails : Fin 23 → ℕ := ![
  packedLowerTail% MiddleQuarter344.row24, 5800,
  packedLowerTail% MiddleQuarter344.row32, 5800,
  packedLowerTail% MiddleQuarter344.row40, 5800,
  packedLowerTail% MiddleQuarter344.row48, 5800,
  packedLowerTail% MiddleQuarter344.row56, 5800,
  packedLowerTail% MiddleQuarter408.Seed.output, 5800,
  packedLowerTail% MiddleQuarter408.row8, 5800,
  packedLowerTail% MiddleQuarter408.row16, 5800,
  packedLowerTail% MiddleQuarter408.row24, 5800,
  packedLowerTail% MiddleQuarter408.row32, 5800,
  packedLowerTail% MiddleQuarter408.row40, 5800,
  packedLowerTail% MiddleQuarter408.row48, 5800,
  packedLowerTail% MiddleQuarter408.row56, 5800,
  packedLowerTail% MiddleQuarter472.Seed.output, 5800,
  packedLowerTail% MiddleQuarter472.row8, 5800,
  packedLowerTail% MiddleQuarter472.row16, 5800,
  packedLowerTail% MiddleQuarter472.row24, 5800,
  packedLowerTail% MiddleQuarter472.row32, 5800,
  packedLowerTail% MiddleQuarter472.row40, 5800,
  packedLowerTail% MiddleQuarter472.row48, 5800,
  packedLowerTail% MiddleQuarter472.row56, 5800,
  packedLowerTail% MiddleQuarter536.Seed.output, 5800,
  packedLowerTail% MiddleQuarter536.row8, 5800]

private theorem firstTails_checked (i : Fin 23) :
    drop (lane (TerminalAlignedH926.rows ⟨i.val,by omega⟩) false) 5800=firstTails i := by
  fin_cases i <;> rfl

private def shortRead (q : ℕ) : Table := fun _ s =>
  if h : (q-368)/8<23 then digit (firstTails ⟨(q-368)/8,h⟩) ((s+3)/4-5800) else 0

private theorem for_rows {z i : ℕ} (cutoff : z/8=46) :
    endScore z i=368+8*(i+1) := by unfold endScore; omega

private theorem shortRead_correct {q s : ℕ} (within : (q-368)/8<23) (address : 5800≤(s+3)/4) :
    expandQuarter (bank q) false s=shortRead q false s := by
  unfold bank shortRead
  rw [dite_eq_left (show (q-368)/8<31 by omega),dite_eq_left within,← firstTails_checked]
  simp only [expandQuarter,HalfTable.Packed.read,digit_drop,Nat.add_sub_of_le address]

def shortPairRow (z h J Y cols i : ℕ) : ℕ :=
  ((List.range cols).map fun j =>
    if knownBox z 8 h J Y (i,j) then
      let b := gridBox z 8 i j
      b.credit (shortRead b.leftEnd) (offset h) z J Y
    else 0).sum

theorem shortPair_credit_eq {z h J Y rows cols : ℕ} (cutoff : z/8=46) (bounded : rows≤22)
    (address : ∀ i<rows, ∀ j<cols, knownBox z 8 h J Y (i,j) →
      5800≤((gridBox z 8 i j).address (offset h)+3)/4) :
    credit (fun q => expandQuarter (bank q)) z 8 h J Y rows cols =
      ∑ i∈range rows, shortPairRow z h J Y cols i := by
  have replace : credit (fun q => expandQuarter (bank q)) z 8 h J Y rows cols =
      credit shortRead z 8 h J Y rows cols := by
    apply credit_congr _ _ (by decide)
    intro i hi j hj fit
    apply shortRead_correct _ (address i hi j hj fit)
    rw [gridBox_end,for_rows cutoff]
    omega
  rw [replace,credit_by_rows _ _ _ _ _ _ _ (by decide : 0<8)]
  rfl

theorem shortPair_refund_read {n A z h J₀ J Y rows cols F : ℕ}
    (hn : 2^48≤n) (hA : 1≤A) (hz : 160≤z) (yh : 0<Y) (yj : Y≤J₀) (j : J₀≤J)
    (hfit : 4*h≤14432) (height : (2:ℕ)^(4*h)≤((n+1)^2-1)^4)
    (cutoff : z/8=46) (bounded : rows≤22)
    (address : ∀ i<rows, ∀ j<cols, knownBox z 8 h J₀ Y (i,j) →
      5800≤((gridBox z 8 i j).address (offset h)+3)/4)
    (quotes : F≤∑ i∈range rows, shortPairRow z h J₀ Y cols i) :
    (F:ℝ)*Y*halfTableVolume n z≤(scale:ℝ)*
      ∑ m∈halfSupport n A (boundary z),halfTent n A m*refund (J:ℝ) Y m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have small : 2≤n := (by decide : 2≤2^48).trans hn
  have actual := credit_sound (z:=z) (step:=8) (height:=h) (J₀:=J₀) (J:=J)
    (Y:=Y) (rows:=rows) (cols:=cols) theta ratio small hA hz (by decide) yh yj j
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 31 := ⟨i+1,by omega⟩
      have scoreIdx : endScore z i=368+8*idx.val := for_rows cutoff
      have index : (endScore z i-368)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore z i)=TerminalAlignedH926.rows idx := by
        simp only [bank,index,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH926.table_sound (a:=4*h) idx hn hfit height)
  rw [shortPair_credit_eq cutoff bounded address] at actual
  have volume := D9Terminal.volume_nonneg ⟨h,z,Y⟩ n
  have quote : (F:ℝ)≤((∑ i∈range rows, shortPairRow z h J₀ Y cols i:ℕ):ℝ) := by exact_mod_cast quotes
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right quote (Nat.cast_nonneg Y)) volume).trans actual

#print axioms shortPair_credit_eq
#print axioms shortPair_refund_read

end OppermannP2.D9Terminal.SharedZ374
