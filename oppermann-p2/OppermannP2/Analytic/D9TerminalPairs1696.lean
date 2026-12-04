import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH1696
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H1696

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
  if hi : (q-680)/8<31 then TerminalAlignedH1696.rows ⟨(q-680)/8,hi⟩ else (0,0)

private def lowerTails : Fin 31 → ℕ := ![
  packedLowerTail% HighQuarterStride728From664.row16, 5204,
  packedLowerTail% HighQuarterStride728From664.row24, 5204,
  packedLowerTail% HighQuarterStride728From664.row32, 5204,
  packedLowerTail% HighQuarterStride728From664.row40, 5204,
  packedLowerTail% HighQuarterStride728From664.row48, 5204,
  packedLowerTail% HighQuarterStride728From664.row56, 5204,
  packedLowerTail% HighQuarterStride728From664.output, 5204,
  packedLowerTail% HighQuarterStride792From664.row8, 5204,
  packedLowerTail% HighQuarterStride792From664.row16, 5204,
  packedLowerTail% HighQuarterStride792From664.row24, 5204,
  packedLowerTail% HighQuarterStride792From664.row32, 5204,
  packedLowerTail% HighQuarterStride792From664.row40, 5204,
  packedLowerTail% HighQuarterStride792From664.row48, 5204,
  packedLowerTail% HighQuarterStride792From664.row56, 5204,
  packedLowerTail% HighQuarterStride792From664.output, 5204,
  packedLowerTail% HighQuarterStride856From664.row8, 5204,
  packedLowerTail% HighQuarterStride856From664.row16, 5204,
  packedLowerTail% HighQuarterStride856From664.row24, 5204,
  packedLowerTail% HighQuarterStride856From664.row32, 5204,
  packedLowerTail% HighQuarterStride856From664.row40, 5204,
  packedLowerTail% HighQuarterStride856From664.row48, 5204,
  packedLowerTail% HighQuarterStride856From664.row56, 5204,
  packedLowerTail% HighQuarterStride856From664.output, 5204,
  packedLowerTail% HighQuarterStride920From664.row8, 5204,
  packedLowerTail% HighQuarterStride920From664.row16, 5204,
  packedLowerTail% HighQuarterStride920From664.row24, 5204,
  packedLowerTail% HighQuarterStride920From664.row32, 5204,
  packedLowerTail% HighQuarterStride920From664.row40, 5204,
  packedLowerTail% HighQuarterStride920From664.row48, 5204,
  packedLowerTail% HighQuarterStride920From664.row56, 5204,
  packedLowerTail% HighQuarterStride920From664.output, 5204]

private theorem tails_checked (i : Fin 31) :
    drop (lane (TerminalAlignedH1696.rows i) false) 5204 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-680)/8<31 then lowerTails ⟨(q-680)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 5204 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-5204)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 685 16 1696 6788 3360 30 127 =
      D9Terminal.credit creditRead 685 16 1696 6788 3360 30 127 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 685 16 i j
  have room : 5204 ≤ (b.address (offset 1696)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 127).map fun j =>
  if knownBox 685 16 1696 6788 3360 (i,j) then
    let b := gridBox 685 16 i j
    b.credit (creditRead b.leftEnd) (offset 1696) 685 6788 3360
  else 0).sum

private theorem checked0 : rowCredit 0=7640419016 := by decide +kernel
private theorem checked1 : rowCredit 1=18488776387 := by decide +kernel
private theorem checked2 : rowCredit 2=16484145897 := by decide +kernel
private theorem checked3 : rowCredit 3=14615387528 := by decide +kernel
private theorem checked4 : rowCredit 4=12877691175 := by decide +kernel
private theorem checked5 : rowCredit 5=11266549663 := by decide +kernel
private theorem checked6 : rowCredit 6=9777745807 := by decide +kernel
private theorem checked7 : rowCredit 7=8407345071 := by decide +kernel
private theorem checked8 : rowCredit 8=7151673345 := by decide +kernel
private theorem checked9 : rowCredit 9=6007306820 := by decide +kernel
private theorem checked10 : rowCredit 10=4971064955 := by decide +kernel
private theorem checked11 : rowCredit 11=4039994035 := by decide +kernel
private theorem checked12 : rowCredit 12=3211363842 := by decide +kernel
private theorem checked13 : rowCredit 13=2482655267 := by decide +kernel
private theorem checked14 : rowCredit 14=1851555928 := by decide +kernel
private theorem checked15 : rowCredit 15=1315953409 := by decide +kernel
private theorem checked16 : rowCredit 16=873929054 := by decide +kernel
private theorem checked17 : rowCredit 17=523755232 := by decide +kernel
private theorem checked18 : rowCredit 18=263891056 := by decide +kernel
private theorem checked19 : rowCredit 19=92980100 := by decide +kernel
private theorem checked20 : rowCredit 20=9849220 := by decide +kernel
private theorem checked21 : rowCredit 21=0 := by decide +kernel
private theorem checked22 : rowCredit 22=0 := by decide +kernel
private theorem checked23 : rowCredit 23=0 := by decide +kernel
private theorem checked24 : rowCredit 24=0 := by decide +kernel
private theorem checked25 : rowCredit 25=0 := by decide +kernel
private theorem checked26 : rowCredit 26=0 := by decide +kernel
private theorem checked27 : rowCredit 27=0 := by decide +kernel
private theorem checked28 : rowCredit 28=0 := by decide +kernel
private theorem checked29 : rowCredit 29=0 := by decide +kernel

private def rowQuotes : Fin 30 → ℕ := ![7640419016, 18488776387, 16484145897, 14615387528, 12877691175, 11266549663, 9777745807, 8407345071, 7151673345, 6007306820, 4971064955, 4039994035, 3211363842, 2482655267, 1851555928, 1315953409, 873929054, 523755232, 263891056, 92980100, 9849220, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem row_eq (i : Fin 30) : rowCredit i.val=rowQuotes i := by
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
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29

private def rowQuote (i : ℕ) : ℕ :=
  if hi : i<30 then rowQuotes ⟨i,hi⟩ else 0

private theorem credit_exact :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 685 16 1696 6788 3360 30 127 = 132354032807 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 30) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^6784 ≤ ((n+1)^2-1)^4)
    (cap : 6788≤ J) : (132354032807:ℝ)*3360*halfTableVolume n 685 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 685),halfTent n A m*refund (J:ℝ) 3360 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=685) (step:=16) (height:=1696) (J₀:=6788) (Y:=3360)
    (rows:=30) (cols:=127) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 31 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 685 i=680+8*idx.val := by
        change endScore 685 i=680+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 685 i-680)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 685 i)=TerminalAlignedH1696.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH1696.table_sound (a:=6784) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H1696
