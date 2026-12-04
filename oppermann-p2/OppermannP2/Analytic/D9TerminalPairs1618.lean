import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH1618
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H1618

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
  if hi : (q-640)/8<31 then TerminalAlignedH1618.rows ⟨(q-640)/8,hi⟩ else (0,0)

private def lowerTails : Fin 31 → ℕ := ![
  packedLowerTail% MiddleQuarter600.row40, 5280,
  packedLowerTail% MiddleQuarter600.row48, 5280,
  packedLowerTail% MiddleQuarter600.row56, 5280,
  packedLowerTail% HighQuarterSeed664.output, 5280,
  packedLowerTail% HighQuarterStride728From664.row8, 5280,
  packedLowerTail% HighQuarterStride728From664.row16, 5280,
  packedLowerTail% HighQuarterStride728From664.row24, 5280,
  packedLowerTail% HighQuarterStride728From664.row32, 5280,
  packedLowerTail% HighQuarterStride728From664.row40, 5280,
  packedLowerTail% HighQuarterStride728From664.row48, 5280,
  packedLowerTail% HighQuarterStride728From664.row56, 5280,
  packedLowerTail% HighQuarterStride728From664.output, 5280,
  packedLowerTail% HighQuarterStride792From664.row8, 5280,
  packedLowerTail% HighQuarterStride792From664.row16, 5280,
  packedLowerTail% HighQuarterStride792From664.row24, 5280,
  packedLowerTail% HighQuarterStride792From664.row32, 5280,
  packedLowerTail% HighQuarterStride792From664.row40, 5280,
  packedLowerTail% HighQuarterStride792From664.row48, 5280,
  packedLowerTail% HighQuarterStride792From664.row56, 5280,
  packedLowerTail% HighQuarterStride792From664.output, 5280,
  packedLowerTail% HighQuarterStride856From664.row8, 5280,
  packedLowerTail% HighQuarterStride856From664.row16, 5280,
  packedLowerTail% HighQuarterStride856From664.row24, 5280,
  packedLowerTail% HighQuarterStride856From664.row32, 5280,
  packedLowerTail% HighQuarterStride856From664.row40, 5280,
  packedLowerTail% HighQuarterStride856From664.row48, 5280,
  packedLowerTail% HighQuarterStride856From664.row56, 5280,
  packedLowerTail% HighQuarterStride856From664.output, 5280,
  packedLowerTail% HighQuarterStride920From664.row8, 5280,
  packedLowerTail% HighQuarterStride920From664.row16, 5280,
  packedLowerTail% HighQuarterStride920From664.row24, 5280]

private theorem tails_checked (i : Fin 31) :
    drop (lane (TerminalAlignedH1618.rows i) false) 5280 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-640)/8<31 then lowerTails ⟨(q-640)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 5280 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-5280)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 647 16 1618 6476 3172 30 122 =
      D9Terminal.credit creditRead 647 16 1618 6476 3172 30 122 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 647 16 i j
  have room : 5280 ≤ (b.address (offset 1618)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 122).map fun j =>
  if knownBox 647 16 1618 6476 3172 (i,j) then
    let b := gridBox 647 16 i j
    b.credit (creditRead b.leftEnd) (offset 1618) 647 6476 3172
  else 0).sum

private theorem checked0 : rowCredit 0=3043740710 := by decide +kernel
private theorem checked1 : rowCredit 1=22213256326 := by decide +kernel
private theorem checked2 : rowCredit 2=19804324056 := by decide +kernel
private theorem checked3 : rowCredit 3=17560779279 := by decide +kernel
private theorem checked4 : rowCredit 4=15476333700 := by decide +kernel
private theorem checked5 : rowCredit 5=13545104663 := by decide +kernel
private theorem checked6 : rowCredit 6=11761607059 := by decide +kernel
private theorem checked7 : rowCredit 7=10120730005 := by decide +kernel
private theorem checked8 : rowCredit 8=8617712354 := by decide +kernel
private theorem checked9 : rowCredit 9=7248134330 := by decide +kernel
private theorem checked10 : rowCredit 10=6007892180 := by decide +kernel
private theorem checked11 : rowCredit 11=4893185950 := by decide +kernel
private theorem checked12 : rowCredit 12=3900510412 := by decide +kernel
private theorem checked13 : rowCredit 13=3026638692 := by decide +kernel
private theorem checked14 : rowCredit 14=2268613514 := by decide +kernel
private theorem checked15 : rowCredit 15=1623740035 := by decide +kernel
private theorem checked16 : rowCredit 16=1089575714 := by decide +kernel
private theorem checked17 : rowCredit 17=663926154 := by decide +kernel
private theorem checked18 : rowCredit 18=344838878 := by decide +kernel
private theorem checked19 : rowCredit 19=130600451 := by decide +kernel
private theorem checked20 : rowCredit 20=19733944 := by decide +kernel
private theorem checked21 : rowCredit 21=0 := by decide +kernel
private theorem checked22 : rowCredit 22=0 := by decide +kernel
private theorem checked23 : rowCredit 23=0 := by decide +kernel
private theorem checked24 : rowCredit 24=0 := by decide +kernel
private theorem checked25 : rowCredit 25=0 := by decide +kernel
private theorem checked26 : rowCredit 26=0 := by decide +kernel
private theorem checked27 : rowCredit 27=0 := by decide +kernel
private theorem checked28 : rowCredit 28=0 := by decide +kernel
private theorem checked29 : rowCredit 29=0 := by decide +kernel

private def rowQuotes : Fin 30 → ℕ := ![3043740710, 22213256326, 19804324056, 17560779279, 15476333700, 13545104663, 11761607059, 10120730005, 8617712354, 7248134330, 6007892180, 4893185950, 3900510412, 3026638692, 2268613514, 1623740035, 1089575714, 663926154, 344838878, 130600451, 19733944, 0, 0, 0, 0, 0, 0, 0, 0, 0]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 647 16 1618 6476 3172 30 122 = 153360978406 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 30) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^6472 ≤ ((n+1)^2-1)^4)
    (cap : 6476≤ J) : (153360978406:ℝ)*3172*halfTableVolume n 647 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 647),halfTent n A m*refund (J:ℝ) 3172 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=647) (step:=16) (height:=1618) (J₀:=6476) (Y:=3172)
    (rows:=30) (cols:=122) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 31 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 647 i=640+8*idx.val := by
        change endScore 647 i=640+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 647 i-640)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 647 i)=TerminalAlignedH1618.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH1618.table_sound (a:=6472) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H1618
