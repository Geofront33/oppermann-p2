import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH1318
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H1318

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
  if hi : (q-528)/8<31 then TerminalAlignedH1318.rows ⟨(q-528)/8,hi⟩ else (0,0)

private def lowerTails : Fin 31 → ℕ := ![
  packedLowerTail% MiddleQuarter472.row56, 5656,
  packedLowerTail% MiddleQuarter536.Seed.output, 5656,
  packedLowerTail% MiddleQuarter536.row8, 5656,
  packedLowerTail% MiddleQuarter536.row16, 5656,
  packedLowerTail% MiddleQuarter536.row24, 5656,
  packedLowerTail% MiddleQuarter536.row32, 5656,
  packedLowerTail% MiddleQuarter536.row40, 5656,
  packedLowerTail% MiddleQuarter536.row48, 5656,
  packedLowerTail% MiddleQuarter536.row56, 5656,
  packedLowerTail% MiddleQuarter600.Seed.output, 5656,
  packedLowerTail% MiddleQuarter600.row8, 5656,
  packedLowerTail% MiddleQuarter600.row16, 5656,
  packedLowerTail% MiddleQuarter600.row24, 5656,
  packedLowerTail% MiddleQuarter600.row32, 5656,
  packedLowerTail% MiddleQuarter600.row40, 5656,
  packedLowerTail% MiddleQuarter600.row48, 5656,
  packedLowerTail% MiddleQuarter600.row56, 5656,
  packedLowerTail% HighQuarterSeed664.output, 5656,
  packedLowerTail% HighQuarterStride728From664.row8, 5656,
  packedLowerTail% HighQuarterStride728From664.row16, 5656,
  packedLowerTail% HighQuarterStride728From664.row24, 5656,
  packedLowerTail% HighQuarterStride728From664.row32, 5656,
  packedLowerTail% HighQuarterStride728From664.row40, 5656,
  packedLowerTail% HighQuarterStride728From664.row48, 5656,
  packedLowerTail% HighQuarterStride728From664.row56, 5656,
  packedLowerTail% HighQuarterStride728From664.output, 5656,
  packedLowerTail% HighQuarterStride792From664.row8, 5656,
  packedLowerTail% HighQuarterStride792From664.row16, 5656,
  packedLowerTail% HighQuarterStride792From664.row24, 5656,
  packedLowerTail% HighQuarterStride792From664.row32, 5656,
  packedLowerTail% HighQuarterStride792From664.row40, 5656]

private theorem tails_checked (i : Fin 31) :
    drop (lane (TerminalAlignedH1318.rows i) false) 5656 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-528)/8<31 then lowerTails ⟨(q-528)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 5656 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-5656)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 530 16 1318 5276 2594 30 99 =
      D9Terminal.credit creditRead 530 16 1318 5276 2594 30 99 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 530 16 i j
  have room : 5656 ≤ (b.address (offset 1318)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 99).map fun j =>
  if knownBox 530 16 1318 5276 2594 (i,j) then
    let b := gridBox 530 16 i j
    b.credit (creditRead b.leftEnd) (offset 1318) 530 5276 2594
  else 0).sum

private theorem checked0 : rowCredit 0=19849798897 := by decide +kernel
private theorem checked1 : rowCredit 1=23101707508 := by decide +kernel
private theorem checked2 : rowCredit 2=19862449173 := by decide +kernel
private theorem checked3 : rowCredit 3=16908718369 := by decide +kernel
private theorem checked4 : rowCredit 4=14227886078 := by decide +kernel
private theorem checked5 : rowCredit 5=11808374018 := by decide +kernel
private theorem checked6 : rowCredit 6=9639555743 := by decide +kernel
private theorem checked7 : rowCredit 7=7711734375 := by decide +kernel
private theorem checked8 : rowCredit 8=6016078880 := by decide +kernel
private theorem checked9 : rowCredit 9=4544563863 := by decide +kernel
private theorem checked10 : rowCredit 10=3289946972 := by decide +kernel
private theorem checked11 : rowCredit 11=2245725443 := by decide +kernel
private theorem checked12 : rowCredit 12=1406108604 := by decide +kernel
private theorem checked13 : rowCredit 13=765995602 := by decide +kernel
private theorem checked14 : rowCredit 14=320954439 := by decide +kernel
private theorem checked15 : rowCredit 15=67212909 := by decide +kernel
private theorem checked16 : rowCredit 16=0 := by decide +kernel
private theorem checked17 : rowCredit 17=0 := by decide +kernel
private theorem checked18 : rowCredit 18=0 := by decide +kernel
private theorem checked19 : rowCredit 19=0 := by decide +kernel
private theorem checked20 : rowCredit 20=0 := by decide +kernel
private theorem checked21 : rowCredit 21=0 := by decide +kernel
private theorem checked22 : rowCredit 22=0 := by decide +kernel
private theorem checked23 : rowCredit 23=0 := by decide +kernel
private theorem checked24 : rowCredit 24=0 := by decide +kernel
private theorem checked25 : rowCredit 25=0 := by decide +kernel
private theorem checked26 : rowCredit 26=0 := by decide +kernel
private theorem checked27 : rowCredit 27=0 := by decide +kernel
private theorem checked28 : rowCredit 28=0 := by decide +kernel
private theorem checked29 : rowCredit 29=0 := by decide +kernel

private def rowQuotes : Fin 30 → ℕ := ![19849798897, 23101707508, 19862449173, 16908718369, 14227886078, 11808374018, 9639555743, 7711734375, 6016078880, 4544563863, 3289946972, 2245725443, 1406108604, 765995602, 320954439, 67212909, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 530 16 1318 5276 2594 30 99 = 141766810873 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 30) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^5272 ≤ ((n+1)^2-1)^4)
    (cap : 5276≤ J) : (141766810873:ℝ)*2594*halfTableVolume n 530 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 530),halfTent n A m*refund (J:ℝ) 2594 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=530) (step:=16) (height:=1318) (J₀:=5276) (Y:=2594)
    (rows:=30) (cols:=99) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 31 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 530 i=528+8*idx.val := by
        change endScore 530 i=528+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 530 i-528)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 530 i)=TerminalAlignedH1318.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH1318.table_sound (a:=5272) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H1318
