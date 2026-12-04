import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH1573
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H1573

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
  if hi : (q-624)/8<31 then TerminalAlignedH1573.rows ⟨(q-624)/8,hi⟩ else (0,0)

private def lowerTails : Fin 31 → ℕ := ![
  packedLowerTail% MiddleQuarter600.row24, 5338,
  packedLowerTail% MiddleQuarter600.row32, 5338,
  packedLowerTail% MiddleQuarter600.row40, 5338,
  packedLowerTail% MiddleQuarter600.row48, 5338,
  packedLowerTail% MiddleQuarter600.row56, 5338,
  packedLowerTail% HighQuarterSeed664.output, 5338,
  packedLowerTail% HighQuarterStride728From664.row8, 5338,
  packedLowerTail% HighQuarterStride728From664.row16, 5338,
  packedLowerTail% HighQuarterStride728From664.row24, 5338,
  packedLowerTail% HighQuarterStride728From664.row32, 5338,
  packedLowerTail% HighQuarterStride728From664.row40, 5338,
  packedLowerTail% HighQuarterStride728From664.row48, 5338,
  packedLowerTail% HighQuarterStride728From664.row56, 5338,
  packedLowerTail% HighQuarterStride728From664.output, 5338,
  packedLowerTail% HighQuarterStride792From664.row8, 5338,
  packedLowerTail% HighQuarterStride792From664.row16, 5338,
  packedLowerTail% HighQuarterStride792From664.row24, 5338,
  packedLowerTail% HighQuarterStride792From664.row32, 5338,
  packedLowerTail% HighQuarterStride792From664.row40, 5338,
  packedLowerTail% HighQuarterStride792From664.row48, 5338,
  packedLowerTail% HighQuarterStride792From664.row56, 5338,
  packedLowerTail% HighQuarterStride792From664.output, 5338,
  packedLowerTail% HighQuarterStride856From664.row8, 5338,
  packedLowerTail% HighQuarterStride856From664.row16, 5338,
  packedLowerTail% HighQuarterStride856From664.row24, 5338,
  packedLowerTail% HighQuarterStride856From664.row32, 5338,
  packedLowerTail% HighQuarterStride856From664.row40, 5338,
  packedLowerTail% HighQuarterStride856From664.row48, 5338,
  packedLowerTail% HighQuarterStride856From664.row56, 5338,
  packedLowerTail% HighQuarterStride856From664.output, 5338,
  packedLowerTail% HighQuarterStride920From664.row8, 5338]

private theorem tails_checked (i : Fin 31) :
    drop (lane (TerminalAlignedH1573.rows i) false) 5338 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-624)/8<31 then lowerTails ⟨(q-624)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 5338 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-5338)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 629 16 1573 6296 3084 30 119 =
      D9Terminal.credit creditRead 629 16 1573 6296 3084 30 119 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 629 16 i j
  have room : 5338 ≤ (b.address (offset 1573)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 119).map fun j =>
  if knownBox 629 16 1573 6296 3084 (i,j) then
    let b := gridBox 629 16 i j
    b.credit (creditRead b.leftEnd) (offset 1573) 629 6296 3084
  else 0).sum

private theorem checked0 : rowCredit 0=9183789687 := by decide +kernel
private theorem checked1 : rowCredit 1=22138601526 := by decide +kernel
private theorem checked2 : rowCredit 2=19642515032 := by decide +kernel
private theorem checked3 : rowCredit 3=17324198955 := by decide +kernel
private theorem checked4 : rowCredit 4=15176762852 := by decide +kernel
private theorem checked5 : rowCredit 5=13193770823 := by decide +kernel
private theorem checked6 : rowCredit 6=11369253129 := by decide +kernel
private theorem checked7 : rowCredit 7=9697650340 := by decide +kernel
private theorem checked8 : rowCredit 8=8173802944 := by decide +kernel
private theorem checked9 : rowCredit 9=6792929737 := by decide +kernel
private theorem checked10 : rowCredit 10=5550606298 := by decide +kernel
private theorem checked11 : rowCredit 11=4442755107 := by decide +kernel
private theorem checked12 : rowCredit 12=3465624725 := by decide +kernel
private theorem checked13 : rowCredit 13=2615778813 := by decide +kernel
private theorem checked14 : rowCredit 14=1890087191 := by decide +kernel
private theorem checked15 : rowCredit 15=1285713522 := by decide +kernel
private theorem checked16 : rowCredit 16=800108339 := by decide +kernel
private theorem checked17 : rowCredit 17=431003374 := by decide +kernel
private theorem checked18 : rowCredit 18=176405735 := by decide +kernel
private theorem checked19 : rowCredit 19=34595475 := by decide +kernel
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

private def rowQuotes : Fin 30 → ℕ := ![9183789687, 22138601526, 19642515032, 17324198955, 15176762852, 13193770823, 11369253129, 9697650340, 8173802944, 6792929737, 5550606298, 4442755107, 3465624725, 2615778813, 1890087191, 1285713522, 800108339, 431003374, 176405735, 34595475, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 629 16 1573 6296 3084 30 119 = 153385953604 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 30) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^6292 ≤ ((n+1)^2-1)^4)
    (cap : 6296≤ J) : (153385953604:ℝ)*3084*halfTableVolume n 629 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 629),halfTent n A m*refund (J:ℝ) 3084 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=629) (step:=16) (height:=1573) (J₀:=6296) (Y:=3084)
    (rows:=30) (cols:=119) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 31 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 629 i=624+8*idx.val := by
        change endScore 629 i=624+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 629 i-624)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 629 i)=TerminalAlignedH1573.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH1573.table_sound (a:=6292) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H1573
