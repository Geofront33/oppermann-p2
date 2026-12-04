import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH1721
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H1721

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
  if hi : (q-688)/8<31 then TerminalAlignedH1721.rows ⟨(q-688)/8,hi⟩ else (0,0)

private def lowerTails : Fin 31 → ℕ := ![
  packedLowerTail% HighQuarterStride728From664.row24, 5170,
  packedLowerTail% HighQuarterStride728From664.row32, 5170,
  packedLowerTail% HighQuarterStride728From664.row40, 5170,
  packedLowerTail% HighQuarterStride728From664.row48, 5170,
  packedLowerTail% HighQuarterStride728From664.row56, 5170,
  packedLowerTail% HighQuarterStride728From664.output, 5170,
  packedLowerTail% HighQuarterStride792From664.row8, 5170,
  packedLowerTail% HighQuarterStride792From664.row16, 5170,
  packedLowerTail% HighQuarterStride792From664.row24, 5170,
  packedLowerTail% HighQuarterStride792From664.row32, 5170,
  packedLowerTail% HighQuarterStride792From664.row40, 5170,
  packedLowerTail% HighQuarterStride792From664.row48, 5170,
  packedLowerTail% HighQuarterStride792From664.row56, 5170,
  packedLowerTail% HighQuarterStride792From664.output, 5170,
  packedLowerTail% HighQuarterStride856From664.row8, 5170,
  packedLowerTail% HighQuarterStride856From664.row16, 5170,
  packedLowerTail% HighQuarterStride856From664.row24, 5170,
  packedLowerTail% HighQuarterStride856From664.row32, 5170,
  packedLowerTail% HighQuarterStride856From664.row40, 5170,
  packedLowerTail% HighQuarterStride856From664.row48, 5170,
  packedLowerTail% HighQuarterStride856From664.row56, 5170,
  packedLowerTail% HighQuarterStride856From664.output, 5170,
  packedLowerTail% HighQuarterStride920From664.row8, 5170,
  packedLowerTail% HighQuarterStride920From664.row16, 5170,
  packedLowerTail% HighQuarterStride920From664.row24, 5170,
  packedLowerTail% HighQuarterStride920From664.row32, 5170,
  packedLowerTail% HighQuarterStride920From664.row40, 5170,
  packedLowerTail% HighQuarterStride920From664.row48, 5170,
  packedLowerTail% HighQuarterStride920From664.row56, 5170,
  packedLowerTail% HighQuarterStride920From664.output, 5170,
  packedLowerTail% HighQuarterStride984From664.row8, 5170]

private theorem tails_checked (i : Fin 31) :
    drop (lane (TerminalAlignedH1721.rows i) false) 5170 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-688)/8<31 then lowerTails ⟨(q-688)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 5170 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-5170)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 695 16 1721 6888 3410 30 129 =
      D9Terminal.credit creditRead 695 16 1721 6888 3410 30 129 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 695 16 i j
  have room : 5170 ≤ (b.address (offset 1721)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 129).map fun j =>
  if knownBox 695 16 1721 6888 3410 (i,j) then
    let b := gridBox 695 16 i j
    b.credit (creditRead b.leftEnd) (offset 1721) 695 6888 3410
  else 0).sum

private theorem checked0 : rowCredit 0=2566639298 := by decide +kernel
private theorem checked1 : rowCredit 1=18773012669 := by decide +kernel
private theorem checked2 : rowCredit 2=16789291128 := by decide +kernel
private theorem checked3 : rowCredit 3=14936940639 := by decide +kernel
private theorem checked4 : rowCredit 4=13211332589 := by decide +kernel
private theorem checked5 : rowCredit 5=11608127117 := by decide +kernel
private theorem checked6 : rowCredit 6=10123266769 := by decide +kernel
private theorem checked7 : rowCredit 7=8752952391 := by decide +kernel
private theorem checked8 : rowCredit 8=7493632682 := by decide +kernel
private theorem checked9 : rowCredit 9=6341997691 := by decide +kernel
private theorem checked10 : rowCredit 10=5294960461 := by decide +kernel
private theorem checked11 : rowCredit 11=4349654367 := by decide +kernel
private theorem checked12 : rowCredit 12=3503419022 := by decide +kernel
private theorem checked13 : rowCredit 13=2753796021 := by decide +kernel
private theorem checked14 : rowCredit 14=2098521265 := by decide +kernel
private theorem checked15 : rowCredit 15=1535517478 := by decide +kernel
private theorem checked16 : rowCredit 16=1062891398 := by decide +kernel
private theorem checked17 : rowCredit 17=678928008 := by decide +kernel
private theorem checked18 : rowCredit 18=382087147 := by decide +kernel
private theorem checked19 : rowCredit 19=171001539 := by decide +kernel
private theorem checked20 : rowCredit 20=44474473 := by decide +kernel
private theorem checked21 : rowCredit 21=1479148 := by decide +kernel
private theorem checked22 : rowCredit 22=0 := by decide +kernel
private theorem checked23 : rowCredit 23=0 := by decide +kernel
private theorem checked24 : rowCredit 24=0 := by decide +kernel
private theorem checked25 : rowCredit 25=0 := by decide +kernel
private theorem checked26 : rowCredit 26=0 := by decide +kernel
private theorem checked27 : rowCredit 27=0 := by decide +kernel
private theorem checked28 : rowCredit 28=0 := by decide +kernel
private theorem checked29 : rowCredit 29=0 := by decide +kernel

private def rowQuotes : Fin 30 → ℕ := ![2566639298, 18773012669, 16789291128, 14936940639, 13211332589, 11608127117, 10123266769, 8752952391, 7493632682, 6341997691, 5294960461, 4349654367, 3503419022, 2753796021, 2098521265, 1535517478, 1062891398, 678928008, 382087147, 171001539, 44474473, 1479148, 0, 0, 0, 0, 0, 0, 0, 0]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 695 16 1721 6888 3410 30 129 = 132473923300 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 30) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^6884 ≤ ((n+1)^2-1)^4)
    (cap : 6888≤ J) : (132473923300:ℝ)*3410*halfTableVolume n 695 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 695),halfTent n A m*refund (J:ℝ) 3410 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=695) (step:=16) (height:=1721) (J₀:=6888) (Y:=3410)
    (rows:=30) (cols:=129) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 31 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 695 i=688+8*idx.val := by
        change endScore 695 i=688+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 695 i-688)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 695 i)=TerminalAlignedH1721.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH1721.table_sound (a:=6884) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H1721
