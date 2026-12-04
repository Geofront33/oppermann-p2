import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH1668
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H1668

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
  if hi : (q-664)/8<31 then TerminalAlignedH1668.rows ⟨(q-664)/8,hi⟩ else (0,0)

private def lowerTails : Fin 31 → ℕ := ![
  packedLowerTail% HighQuarterSeed664.output, 5228,
  packedLowerTail% HighQuarterStride728From664.row8, 5228,
  packedLowerTail% HighQuarterStride728From664.row16, 5228,
  packedLowerTail% HighQuarterStride728From664.row24, 5228,
  packedLowerTail% HighQuarterStride728From664.row32, 5228,
  packedLowerTail% HighQuarterStride728From664.row40, 5228,
  packedLowerTail% HighQuarterStride728From664.row48, 5228,
  packedLowerTail% HighQuarterStride728From664.row56, 5228,
  packedLowerTail% HighQuarterStride728From664.output, 5228,
  packedLowerTail% HighQuarterStride792From664.row8, 5228,
  packedLowerTail% HighQuarterStride792From664.row16, 5228,
  packedLowerTail% HighQuarterStride792From664.row24, 5228,
  packedLowerTail% HighQuarterStride792From664.row32, 5228,
  packedLowerTail% HighQuarterStride792From664.row40, 5228,
  packedLowerTail% HighQuarterStride792From664.row48, 5228,
  packedLowerTail% HighQuarterStride792From664.row56, 5228,
  packedLowerTail% HighQuarterStride792From664.output, 5228,
  packedLowerTail% HighQuarterStride856From664.row8, 5228,
  packedLowerTail% HighQuarterStride856From664.row16, 5228,
  packedLowerTail% HighQuarterStride856From664.row24, 5228,
  packedLowerTail% HighQuarterStride856From664.row32, 5228,
  packedLowerTail% HighQuarterStride856From664.row40, 5228,
  packedLowerTail% HighQuarterStride856From664.row48, 5228,
  packedLowerTail% HighQuarterStride856From664.row56, 5228,
  packedLowerTail% HighQuarterStride856From664.output, 5228,
  packedLowerTail% HighQuarterStride920From664.row8, 5228,
  packedLowerTail% HighQuarterStride920From664.row16, 5228,
  packedLowerTail% HighQuarterStride920From664.row24, 5228,
  packedLowerTail% HighQuarterStride920From664.row32, 5228,
  packedLowerTail% HighQuarterStride920From664.row40, 5228,
  packedLowerTail% HighQuarterStride920From664.row48, 5228]

private theorem tails_checked (i : Fin 31) :
    drop (lane (TerminalAlignedH1668.rows i) false) 5228 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-664)/8<31 then lowerTails ⟨(q-664)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 5228 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-5228)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 666 16 1668 6676 3264 30 126 =
      D9Terminal.credit creditRead 666 16 1668 6676 3264 30 126 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 666 16 i j
  have room : 5228 ≤ (b.address (offset 1668)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 126).map fun j =>
  if knownBox 666 16 1668 6676 3264 (i,j) then
    let b := gridBox 666 16 i j
    b.credit (creditRead b.leftEnd) (offset 1668) 666 6676 3264
  else 0).sum

private theorem checked0 : rowCredit 0=17069846189 := by decide +kernel
private theorem checked1 : rowCredit 1=20516592029 := by decide +kernel
private theorem checked2 : rowCredit 2=18312380203 := by decide +kernel
private theorem checked3 : rowCredit 3=16257131403 := by decide +kernel
private theorem checked4 : rowCredit 4=14345411349 := by decide +kernel
private theorem checked5 : rowCredit 5=12572132838 := by decide +kernel
private theorem checked6 : rowCredit 6=10932549983 := by decide +kernel
private theorem checked7 : rowCredit 7=9422227935 := by decide +kernel
private theorem checked8 : rowCredit 8=8037029807 := by decide +kernel
private theorem checked9 : rowCredit 9=6773108440 := by decide +kernel
private theorem checked10 : rowCredit 10=5626886021 := by decide +kernel
private theorem checked11 : rowCredit 11=4595044043 := by decide +kernel
private theorem checked12 : rowCredit 12=3674515935 := by decide +kernel
private theorem checked13 : rowCredit 13=2862472698 := by decide +kernel
private theorem checked14 : rowCredit 14=2156318766 := by decide +kernel
private theorem checked15 : rowCredit 15=1553681584 := by decide +kernel
private theorem checked16 : rowCredit 16=1052407419 := by decide +kernel
private theorem checked17 : rowCredit 17=650555602 := by decide +kernel
private theorem checked18 : rowCredit 18=346393990 := by decide +kernel
private theorem checked19 : rowCredit 19=138396845 := by decide +kernel
private theorem checked20 : rowCredit 20=25242338 := by decide +kernel
private theorem checked21 : rowCredit 21=0 := by decide +kernel
private theorem checked22 : rowCredit 22=0 := by decide +kernel
private theorem checked23 : rowCredit 23=0 := by decide +kernel
private theorem checked24 : rowCredit 24=0 := by decide +kernel
private theorem checked25 : rowCredit 25=0 := by decide +kernel
private theorem checked26 : rowCredit 26=0 := by decide +kernel
private theorem checked27 : rowCredit 27=0 := by decide +kernel
private theorem checked28 : rowCredit 28=0 := by decide +kernel
private theorem checked29 : rowCredit 29=0 := by decide +kernel

private def rowQuotes : Fin 30 → ℕ := ![17069846189, 20516592029, 18312380203, 16257131403, 14345411349, 12572132838, 10932549983, 9422227935, 8037029807, 6773108440, 5626886021, 4595044043, 3674515935, 2862472698, 2156318766, 1553681584, 1052407419, 650555602, 346393990, 138396845, 25242338, 0, 0, 0, 0, 0, 0, 0, 0, 0]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 666 16 1668 6676 3264 30 126 = 156920325417 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 30) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^6672 ≤ ((n+1)^2-1)^4)
    (cap : 6676≤ J) : (156920325417:ℝ)*3264*halfTableVolume n 666 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 666),halfTent n A m*refund (J:ℝ) 3264 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=666) (step:=16) (height:=1668) (J₀:=6676) (Y:=3264)
    (rows:=30) (cols:=126) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 31 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 666 i=664+8*idx.val := by
        change endScore 666 i=664+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 666 i-664)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 666 i)=TerminalAlignedH1668.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH1668.table_sound (a:=6672) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H1668
