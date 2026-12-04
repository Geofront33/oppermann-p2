import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH1742
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H1742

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
  if hi : (q-688)/8<31 then TerminalAlignedH1742.rows ⟨(q-688)/8,hi⟩ else (0,0)

private def lowerTails : Fin 31 → ℕ := ![
  packedLowerTail% HighQuarterStride728From664.row24, 5128,
  packedLowerTail% HighQuarterStride728From664.row32, 5128,
  packedLowerTail% HighQuarterStride728From664.row40, 5128,
  packedLowerTail% HighQuarterStride728From664.row48, 5128,
  packedLowerTail% HighQuarterStride728From664.row56, 5128,
  packedLowerTail% HighQuarterStride728From664.output, 5128,
  packedLowerTail% HighQuarterStride792From664.row8, 5128,
  packedLowerTail% HighQuarterStride792From664.row16, 5128,
  packedLowerTail% HighQuarterStride792From664.row24, 5128,
  packedLowerTail% HighQuarterStride792From664.row32, 5128,
  packedLowerTail% HighQuarterStride792From664.row40, 5128,
  packedLowerTail% HighQuarterStride792From664.row48, 5128,
  packedLowerTail% HighQuarterStride792From664.row56, 5128,
  packedLowerTail% HighQuarterStride792From664.output, 5128,
  packedLowerTail% HighQuarterStride856From664.row8, 5128,
  packedLowerTail% HighQuarterStride856From664.row16, 5128,
  packedLowerTail% HighQuarterStride856From664.row24, 5128,
  packedLowerTail% HighQuarterStride856From664.row32, 5128,
  packedLowerTail% HighQuarterStride856From664.row40, 5128,
  packedLowerTail% HighQuarterStride856From664.row48, 5128,
  packedLowerTail% HighQuarterStride856From664.row56, 5128,
  packedLowerTail% HighQuarterStride856From664.output, 5128,
  packedLowerTail% HighQuarterStride920From664.row8, 5128,
  packedLowerTail% HighQuarterStride920From664.row16, 5128,
  packedLowerTail% HighQuarterStride920From664.row24, 5128,
  packedLowerTail% HighQuarterStride920From664.row32, 5128,
  packedLowerTail% HighQuarterStride920From664.row40, 5128,
  packedLowerTail% HighQuarterStride920From664.row48, 5128,
  packedLowerTail% HighQuarterStride920From664.row56, 5128,
  packedLowerTail% HighQuarterStride920From664.output, 5128,
  packedLowerTail% HighQuarterStride984From664.row8, 5128]

private theorem tails_checked (i : Fin 31) :
    drop (lane (TerminalAlignedH1742.rows i) false) 5128 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-688)/8<31 then lowerTails ⟨(q-688)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 5128 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-5128)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 695 16 1742 6972 3410 30 132 =
      D9Terminal.credit creditRead 695 16 1742 6972 3410 30 132 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 695 16 i j
  have room : 5128 ≤ (b.address (offset 1742)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 132).map fun j =>
  if knownBox 695 16 1742 6972 3410 (i,j) then
    let b := gridBox 695 16 i j
    b.credit (creditRead b.leftEnd) (offset 1742) 695 6972 3410
  else 0).sum

private theorem checked0 : rowCredit 0=2886632694 := by decide +kernel
private theorem checked1 : rowCredit 1=21220426818 := by decide +kernel
private theorem checked2 : rowCredit 2=19097887518 := by decide +kernel
private theorem checked3 : rowCredit 3=17109809218 := by decide +kernel
private theorem checked4 : rowCredit 4=15251383868 := by decide +kernel
private theorem checked5 : rowCredit 5=13518097279 := by decide +kernel
private theorem checked6 : rowCredit 6=11905723552 := by decide +kernel
private theorem checked7 : rowCredit 7=10410298791 := by decide +kernel
private theorem checked8 : rowCredit 8=9028110450 := by decide +kernel
private theorem checked9 : rowCredit 9=7755691260 := by decide +kernel
private theorem checked10 : rowCredit 10=6589798671 := by decide +kernel
private theorem checked11 : rowCredit 11=5527413280 := by decide +kernel
private theorem checked12 : rowCredit 12=4565722795 := by decide +kernel
private theorem checked13 : rowCredit 13=3702117973 := by decide +kernel
private theorem checked14 : rowCredit 14=2934184325 := by decide +kernel
private theorem checked15 : rowCredit 15=2259693332 := by decide +kernel
private theorem checked16 : rowCredit 16=1676599813 := by decide +kernel
private theorem checked17 : rowCredit 17=1183035032 := by decide +kernel
private theorem checked18 : rowCredit 18=777302368 := by decide +kernel
private theorem checked19 : rowCredit 19=457874976 := by decide +kernel
private theorem checked20 : rowCredit 20=223392296 := by decide +kernel
private theorem checked21 : rowCredit 21=72658494 := by decide +kernel
private theorem checked22 : rowCredit 22=4641426 := by decide +kernel
private theorem checked23 : rowCredit 23=0 := by decide +kernel
private theorem checked24 : rowCredit 24=0 := by decide +kernel
private theorem checked25 : rowCredit 25=0 := by decide +kernel
private theorem checked26 : rowCredit 26=0 := by decide +kernel
private theorem checked27 : rowCredit 27=0 := by decide +kernel
private theorem checked28 : rowCredit 28=0 := by decide +kernel
private theorem checked29 : rowCredit 29=0 := by decide +kernel

private def rowQuotes : Fin 30 → ℕ := ![2886632694, 21220426818, 19097887518, 17109809218, 15251383868, 13518097279, 11905723552, 10410298791, 9028110450, 7755691260, 6589798671, 5527413280, 4565722795, 3702117973, 2934184325, 2259693332, 1676599813, 1183035032, 777302368, 457874976, 223392296, 72658494, 4641426, 0, 0, 0, 0, 0, 0, 0]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 695 16 1742 6972 3410 30 132 = 158158496229 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 30) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^6968 ≤ ((n+1)^2-1)^4)
    (cap : 6972≤ J) : (158158496229:ℝ)*3410*halfTableVolume n 695 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 695),halfTent n A m*refund (J:ℝ) 3410 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=695) (step:=16) (height:=1742) (J₀:=6972) (Y:=3410)
    (rows:=30) (cols:=132) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 31 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 695 i=688+8*idx.val := by
        change endScore 695 i=688+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 695 i-688)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 695 i)=TerminalAlignedH1742.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH1742.table_sound (a:=6968) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H1742
