import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH1883
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H1883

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
  if hi : (q-760)/8<26 then TerminalAlignedH1883.rows ⟨(q-760)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride792From664.row32, 4990,
  packedLowerTail% HighQuarterStride792From664.row40, 4990,
  packedLowerTail% HighQuarterStride792From664.row48, 4990,
  packedLowerTail% HighQuarterStride792From664.row56, 4990,
  packedLowerTail% HighQuarterStride792From664.output, 4990,
  packedLowerTail% HighQuarterStride856From664.row8, 4990,
  packedLowerTail% HighQuarterStride856From664.row16, 4990,
  packedLowerTail% HighQuarterStride856From664.row24, 4990,
  packedLowerTail% HighQuarterStride856From664.row32, 4990,
  packedLowerTail% HighQuarterStride856From664.row40, 4990,
  packedLowerTail% HighQuarterStride856From664.row48, 4990,
  packedLowerTail% HighQuarterStride856From664.row56, 4990,
  packedLowerTail% HighQuarterStride856From664.output, 4990,
  packedLowerTail% HighQuarterStride920From664.row8, 4990,
  packedLowerTail% HighQuarterStride920From664.row16, 4990,
  packedLowerTail% HighQuarterStride920From664.row24, 4990,
  packedLowerTail% HighQuarterStride920From664.row32, 4990,
  packedLowerTail% HighQuarterStride920From664.row40, 4990,
  packedLowerTail% HighQuarterStride920From664.row48, 4990,
  packedLowerTail% HighQuarterStride920From664.row56, 4990,
  packedLowerTail% HighQuarterStride920From664.output, 4990,
  packedLowerTail% HighQuarterStride984From664.row8, 4990,
  packedLowerTail% HighQuarterStride984From664.row16, 4990,
  packedLowerTail% HighQuarterStride984From664.row24, 4990,
  packedLowerTail% HighQuarterStride984From664.row32, 4990,
  packedLowerTail% HighQuarterStride984From664.row40, 4990]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH1883.rows i) false) 4990 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-760)/8<26 then lowerTails ⟨(q-760)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 4990 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-4990)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 761 32 1883 7536 3718 25 70 =
      D9Terminal.credit creditRead 761 32 1883 7536 3718 25 70 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 761 32 i j
  have room : 4990 ≤ (b.address (offset 1883)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 70).map fun j =>
  if knownBox 761 32 1883 7536 3718 (i,j) then
    let b := gridBox 761 32 i j
    b.credit (creditRead b.leftEnd) (offset 1883) 761 7536 3718
  else 0).sum

private theorem checked0 : rowCredit 0=15235233593 := by decide +kernel
private theorem checked1 : rowCredit 1=15760890200 := by decide +kernel
private theorem checked2 : rowCredit 2=14171756054 := by decide +kernel
private theorem checked3 : rowCredit 3=12681801067 := by decide +kernel
private theorem checked4 : rowCredit 4=11287893710 := by decide +kernel
private theorem checked5 : rowCredit 5=9987086842 := by decide +kernel
private theorem checked6 : rowCredit 6=8776602052 := by decide +kernel
private theorem checked7 : rowCredit 7=7653831797 := by decide +kernel
private theorem checked8 : rowCredit 8=6616326386 := by decide +kernel
private theorem checked9 : rowCredit 9=5661785645 := by decide +kernel
private theorem checked10 : rowCredit 10=4788058289 := by decide +kernel
private theorem checked11 : rowCredit 11=3993131987 := by decide +kernel
private theorem checked12 : rowCredit 12=3275129961 := by decide +kernel
private theorem checked13 : rowCredit 13=2632306271 := by decide +kernel
private theorem checked14 : rowCredit 14=2063041315 := by decide +kernel
private theorem checked15 : rowCredit 15=1565839024 := by decide +kernel
private theorem checked16 : rowCredit 16=1139322945 := by decide +kernel
private theorem checked17 : rowCredit 17=782233806 := by decide +kernel
private theorem checked18 : rowCredit 18=493427518 := by decide +kernel
private theorem checked19 : rowCredit 19=271873121 := by decide +kernel
private theorem checked20 : rowCredit 20=116651590 := by decide +kernel
private theorem checked21 : rowCredit 21=26955047 := by decide +kernel
private theorem checked22 : rowCredit 22=2086390 := by decide +kernel
private theorem checked23 : rowCredit 23=0 := by decide +kernel
private theorem checked24 : rowCredit 24=0 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![15235233593, 15760890200, 14171756054, 12681801067, 11287893710, 9987086842, 8776602052, 7653831797, 6616326386, 5661785645, 4788058289, 3993131987, 3275129961, 2632306271, 2063041315, 1565839024, 1139322945, 782233806, 493427518, 271873121, 116651590, 26955047, 2086390, 0, 0]

private theorem row_eq (i : Fin 25) : rowCredit i.val=rowQuotes i := by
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

private def rowQuote (i : ℕ) : ℕ :=
  if hi : i<25 then rowQuotes ⟨i,hi⟩ else 0

private theorem credit_exact :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 761 32 1883 7536 3718 25 70 = 128983264610 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^7532 ≤ ((n+1)^2-1)^4)
    (cap : 7536≤ J) : (128983264610:ℝ)*3718*halfTableVolume n 761 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 761),halfTent n A m*refund (J:ℝ) 3718 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=761) (step:=32) (height:=1883) (J₀:=7536) (Y:=3718)
    (rows:=25) (cols:=70) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 761 i=760+8*idx.val := by
        change endScore 761 i=760+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 761 i-760)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 761 i)=TerminalAlignedH1883.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH1883.table_sound (a:=7532) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H1883
