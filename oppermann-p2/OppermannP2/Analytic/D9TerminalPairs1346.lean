import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH1346
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H1346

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
  if hi : (q-544)/8<30 then TerminalAlignedH1346.rows ⟨(q-544)/8,hi⟩ else (0,0)

private def lowerTails : Fin 30 → ℕ := ![
  packedLowerTail% MiddleQuarter536.row8, 5632,
  packedLowerTail% MiddleQuarter536.row16, 5632,
  packedLowerTail% MiddleQuarter536.row24, 5632,
  packedLowerTail% MiddleQuarter536.row32, 5632,
  packedLowerTail% MiddleQuarter536.row40, 5632,
  packedLowerTail% MiddleQuarter536.row48, 5632,
  packedLowerTail% MiddleQuarter536.row56, 5632,
  packedLowerTail% MiddleQuarter600.Seed.output, 5632,
  packedLowerTail% MiddleQuarter600.row8, 5632,
  packedLowerTail% MiddleQuarter600.row16, 5632,
  packedLowerTail% MiddleQuarter600.row24, 5632,
  packedLowerTail% MiddleQuarter600.row32, 5632,
  packedLowerTail% MiddleQuarter600.row40, 5632,
  packedLowerTail% MiddleQuarter600.row48, 5632,
  packedLowerTail% MiddleQuarter600.row56, 5632,
  packedLowerTail% HighQuarterSeed664.output, 5632,
  packedLowerTail% HighQuarterStride728From664.row8, 5632,
  packedLowerTail% HighQuarterStride728From664.row16, 5632,
  packedLowerTail% HighQuarterStride728From664.row24, 5632,
  packedLowerTail% HighQuarterStride728From664.row32, 5632,
  packedLowerTail% HighQuarterStride728From664.row40, 5632,
  packedLowerTail% HighQuarterStride728From664.row48, 5632,
  packedLowerTail% HighQuarterStride728From664.row56, 5632,
  packedLowerTail% HighQuarterStride728From664.output, 5632,
  packedLowerTail% HighQuarterStride792From664.row8, 5632,
  packedLowerTail% HighQuarterStride792From664.row16, 5632,
  packedLowerTail% HighQuarterStride792From664.row24, 5632,
  packedLowerTail% HighQuarterStride792From664.row32, 5632,
  packedLowerTail% HighQuarterStride792From664.row40, 5632,
  packedLowerTail% HighQuarterStride792From664.row48, 5632]

private theorem tails_checked (i : Fin 30) :
    drop (lane (TerminalAlignedH1346.rows i) false) 5632 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-544)/8<30 then lowerTails ⟨(q-544)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 5632 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-5632)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 544 16 1346 5388 2660 29 100 =
      D9Terminal.credit creditRead 544 16 1346 5388 2660 29 100 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 544 16 i j
  have room : 5632 ≤ (b.address (offset 1346)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 100).map fun j =>
  if knownBox 544 16 1346 5388 2660 (i,j) then
    let b := gridBox 544 16 i j
    b.credit (creditRead b.leftEnd) (offset 1346) 544 5388 2660
  else 0).sum

private theorem checked0 : rowCredit 0=23911971287 := by decide +kernel
private theorem checked1 : rowCredit 1=20702155997 := by decide +kernel
private theorem checked2 : rowCredit 2=17764522202 := by decide +kernel
private theorem checked3 : rowCredit 3=15087064624 := by decide +kernel
private theorem checked4 : rowCredit 4=12658713528 := by decide +kernel
private theorem checked5 : rowCredit 5=10469318514 := by decide +kernel
private theorem checked6 : rowCredit 6=8509580254 := by decide +kernel
private theorem checked7 : rowCredit 7=6770982051 := by decide +kernel
private theorem checked8 : rowCredit 8=5245769825 := by decide +kernel
private theorem checked9 : rowCredit 9=3926901728 := by decide +kernel
private theorem checked10 : rowCredit 10=2808016944 := by decide +kernel
private theorem checked11 : rowCredit 11=1883409776 := by decide +kernel
private theorem checked12 : rowCredit 12=1148000141 := by decide +kernel
private theorem checked13 : rowCredit 13=597321953 := by decide +kernel
private theorem checked14 : rowCredit 14=227503730 := by decide +kernel
private theorem checked15 : rowCredit 15=35260360 := by decide +kernel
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

private def rowQuotes : Fin 29 → ℕ := ![23911971287, 20702155997, 17764522202, 15087064624, 12658713528, 10469318514, 8509580254, 6770982051, 5245769825, 3926901728, 2808016944, 1883409776, 1148000141, 597321953, 227503730, 35260360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem row_eq (i : Fin 29) : rowCredit i.val=rowQuotes i := by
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

private def rowQuote (i : ℕ) : ℕ :=
  if hi : i<29 then rowQuotes ⟨i,hi⟩ else 0

private theorem credit_exact :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 544 16 1346 5388 2660 29 100 = 131746492914 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 29) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^5384 ≤ ((n+1)^2-1)^4)
    (cap : 5388≤ J) : (131746492914:ℝ)*2660*halfTableVolume n 544 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 544),halfTent n A m*refund (J:ℝ) 2660 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=544) (step:=16) (height:=1346) (J₀:=5388) (Y:=2660)
    (rows:=29) (cols:=100) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 30 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 544 i=544+8*idx.val := by
        change endScore 544 i=544+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 544 i-544)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 544 i)=TerminalAlignedH1346.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH1346.table_sound (a:=5384) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H1346
