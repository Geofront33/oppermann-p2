import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH1625
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H1625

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
  if hi : (q-656)/8<31 then TerminalAlignedH1625.rows ⟨(q-656)/8,hi⟩ else (0,0)

private def lowerTails : Fin 31 → ℕ := ![
  packedLowerTail% MiddleQuarter600.row56, 5298,
  packedLowerTail% HighQuarterSeed664.output, 5298,
  packedLowerTail% HighQuarterStride728From664.row8, 5298,
  packedLowerTail% HighQuarterStride728From664.row16, 5298,
  packedLowerTail% HighQuarterStride728From664.row24, 5298,
  packedLowerTail% HighQuarterStride728From664.row32, 5298,
  packedLowerTail% HighQuarterStride728From664.row40, 5298,
  packedLowerTail% HighQuarterStride728From664.row48, 5298,
  packedLowerTail% HighQuarterStride728From664.row56, 5298,
  packedLowerTail% HighQuarterStride728From664.output, 5298,
  packedLowerTail% HighQuarterStride792From664.row8, 5298,
  packedLowerTail% HighQuarterStride792From664.row16, 5298,
  packedLowerTail% HighQuarterStride792From664.row24, 5298,
  packedLowerTail% HighQuarterStride792From664.row32, 5298,
  packedLowerTail% HighQuarterStride792From664.row40, 5298,
  packedLowerTail% HighQuarterStride792From664.row48, 5298,
  packedLowerTail% HighQuarterStride792From664.row56, 5298,
  packedLowerTail% HighQuarterStride792From664.output, 5298,
  packedLowerTail% HighQuarterStride856From664.row8, 5298,
  packedLowerTail% HighQuarterStride856From664.row16, 5298,
  packedLowerTail% HighQuarterStride856From664.row24, 5298,
  packedLowerTail% HighQuarterStride856From664.row32, 5298,
  packedLowerTail% HighQuarterStride856From664.row40, 5298,
  packedLowerTail% HighQuarterStride856From664.row48, 5298,
  packedLowerTail% HighQuarterStride856From664.row56, 5298,
  packedLowerTail% HighQuarterStride856From664.output, 5298,
  packedLowerTail% HighQuarterStride920From664.row8, 5298,
  packedLowerTail% HighQuarterStride920From664.row16, 5298,
  packedLowerTail% HighQuarterStride920From664.row24, 5298,
  packedLowerTail% HighQuarterStride920From664.row32, 5298,
  packedLowerTail% HighQuarterStride920From664.row40, 5298]

private theorem tails_checked (i : Fin 31) :
    drop (lane (TerminalAlignedH1625.rows i) false) 5298 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-656)/8<31 then lowerTails ⟨(q-656)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 5298 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-5298)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 657 16 1625 6504 3218 30 121 =
      D9Terminal.credit creditRead 657 16 1625 6504 3218 30 121 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 657 16 i j
  have room : 5298 ≤ (b.address (offset 1625)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 121).map fun j =>
  if knownBox 657 16 1625 6504 3218 (i,j) then
    let b := gridBox 657 16 i j
    b.credit (creditRead b.leftEnd) (offset 1625) 657 6504 3218
  else 0).sum

private theorem checked0 : rowCredit 0=17627406549 := by decide +kernel
private theorem checked1 : rowCredit 1=17955803011 := by decide +kernel
private theorem checked2 : rowCredit 2=15868475664 := by decide +kernel
private theorem checked3 : rowCredit 3=13932037752 := by decide +kernel
private theorem checked4 : rowCredit 4=12141030959 := by decide +kernel
private theorem checked5 : rowCredit 5=10490365355 := by decide +kernel
private theorem checked6 : rowCredit 6=8975294784 := by decide +kernel
private theorem checked7 : rowCredit 7=7591408826 := by decide +kernel
private theorem checked8 : rowCredit 8=6334607202 := by decide +kernel
private theorem checked9 : rowCredit 9=5201087527 := by decide +kernel
private theorem checked10 : rowCredit 10=4187336315 := by decide +kernel
private theorem checked11 : rowCredit 11=3290112377 := by decide +kernel
private theorem checked12 : rowCredit 12=2506437881 := by decide +kernel
private theorem checked13 : rowCredit 13=1833591083 := by decide +kernel
private theorem checked14 : rowCredit 14=1269095833 := by decide +kernel
private theorem checked15 : rowCredit 15=810717252 := by decide +kernel
private theorem checked16 : rowCredit 16=456454911 := by decide +kernel
private theorem checked17 : rowCredit 17=204539737 := by decide +kernel
private theorem checked18 : rowCredit 18=53430869 := by decide +kernel
private theorem checked19 : rowCredit 19=1814184 := by decide +kernel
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

private def rowQuotes : Fin 30 → ℕ := ![17627406549, 17955803011, 15868475664, 13932037752, 12141030959, 10490365355, 8975294784, 7591408826, 6334607202, 5201087527, 4187336315, 3290112377, 2506437881, 1833591083, 1269095833, 810717252, 456454911, 204539737, 53430869, 1814184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 657 16 1625 6504 3218 30 121 = 130731048071 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 30) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^6500 ≤ ((n+1)^2-1)^4)
    (cap : 6504≤ J) : (130731048071:ℝ)*3218*halfTableVolume n 657 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 657),halfTent n A m*refund (J:ℝ) 3218 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=657) (step:=16) (height:=1625) (J₀:=6504) (Y:=3218)
    (rows:=30) (cols:=121) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 31 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 657 i=656+8*idx.val := by
        change endScore 657 i=656+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 657 i-656)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 657 i)=TerminalAlignedH1625.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH1625.table_sound (a:=6500) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H1625
