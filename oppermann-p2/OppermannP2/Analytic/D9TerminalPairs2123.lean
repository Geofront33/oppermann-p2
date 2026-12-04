import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH2123
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H2123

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
  if hi : (q-856)/8<26 then TerminalAlignedH2123.rows ⟨(q-856)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride856From664.output, 4702,
  packedLowerTail% HighQuarterStride920From664.row8, 4702,
  packedLowerTail% HighQuarterStride920From664.row16, 4702,
  packedLowerTail% HighQuarterStride920From664.row24, 4702,
  packedLowerTail% HighQuarterStride920From664.row32, 4702,
  packedLowerTail% HighQuarterStride920From664.row40, 4702,
  packedLowerTail% HighQuarterStride920From664.row48, 4702,
  packedLowerTail% HighQuarterStride920From664.row56, 4702,
  packedLowerTail% HighQuarterStride920From664.output, 4702,
  packedLowerTail% HighQuarterStride984From664.row8, 4702,
  packedLowerTail% HighQuarterStride984From664.row16, 4702,
  packedLowerTail% HighQuarterStride984From664.row24, 4702,
  packedLowerTail% HighQuarterStride984From664.row32, 4702,
  packedLowerTail% HighQuarterStride984From664.row40, 4702,
  packedLowerTail% HighQuarterStride984From664.row48, 4702,
  packedLowerTail% HighQuarterStride984From664.row56, 4702,
  packedLowerTail% HighQuarterStride984From664.output, 4702,
  packedLowerTail% HighQuarterStride1048From664.row8, 4702,
  packedLowerTail% HighQuarterStride1048From664.row16, 4702,
  packedLowerTail% HighQuarterStride1048From664.row24, 4702,
  packedLowerTail% HighQuarterStride1048From664.row32, 4702,
  packedLowerTail% HighQuarterStride1048From664.row40, 4702,
  packedLowerTail% HighQuarterStride1048From664.row48, 4702,
  packedLowerTail% HighQuarterStride1048From664.row56, 4702,
  packedLowerTail% HighQuarterStride1048From664.output, 4702,
  packedLowerTail% HighQuarterStride1112From664.row8, 4702]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH2123.rows i) false) 4702 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-856)/8<26 then lowerTails ⟨(q-856)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 4702 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-4702)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 858 32 2123 8496 4198 25 79 =
      D9Terminal.credit creditRead 858 32 2123 8496 4198 25 79 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 858 32 i j
  have room : 4702 ≤ (b.address (offset 2123)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 79).map fun j =>
  if knownBox 858 32 2123 8496 4198 (i,j) then
    let b := gridBox 858 32 i j
    b.credit (creditRead b.leftEnd) (offset 2123) 858 8496 4198
  else 0).sum

private theorem checked0 : rowCredit 0=11728677802 := by decide +kernel
private theorem checked1 : rowCredit 1=14357476748 := by decide +kernel
private theorem checked2 : rowCredit 2=13083957653 := by decide +kernel
private theorem checked3 : rowCredit 3=11880322389 := by decide +kernel
private theorem checked4 : rowCredit 4=10744585375 := by decide +kernel
private theorem checked5 : rowCredit 5=9674862737 := by decide +kernel
private theorem checked6 : rowCredit 6=8669370517 := by decide +kernel
private theorem checked7 : rowCredit 7=7726417757 := by decide +kernel
private theorem checked8 : rowCredit 8=6844403308 := by decide +kernel
private theorem checked9 : rowCredit 9=6021813987 := by decide +kernel
private theorem checked10 : rowCredit 10=5257218806 := by decide +kernel
private theorem checked11 : rowCredit 11=4549268333 := by decide +kernel
private theorem checked12 : rowCredit 12=3896689967 := by decide +kernel
private theorem checked13 : rowCredit 13=3298286660 := by decide +kernel
private theorem checked14 : rowCredit 14=2752934306 := by decide +kernel
private theorem checked15 : rowCredit 15=2259579107 := by decide +kernel
private theorem checked16 : rowCredit 16=1817236292 := by decide +kernel
private theorem checked17 : rowCredit 17=1424988202 := by decide +kernel
private theorem checked18 : rowCredit 18=1081982566 := by decide +kernel
private theorem checked19 : rowCredit 19=787431489 := by decide +kernel
private theorem checked20 : rowCredit 20=540610174 := by decide +kernel
private theorem checked21 : rowCredit 21=340856024 := by decide +kernel
private theorem checked22 : rowCredit 22=187567964 := by decide +kernel
private theorem checked23 : rowCredit 23=80205835 := by decide +kernel
private theorem checked24 : rowCredit 24=18290170 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![11728677802, 14357476748, 13083957653, 11880322389, 10744585375, 9674862737, 8669370517, 7726417757, 6844403308, 6021813987, 5257218806, 4549268333, 3896689967, 3298286660, 2752934306, 2259579107, 1817236292, 1424988202, 1081982566, 787431489, 540610174, 340856024, 187567964, 80205835, 18290170]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 858 32 2123 8496 4198 25 79 = 129025034168 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^8492 ≤ ((n+1)^2-1)^4)
    (cap : 8496≤ J) : (129025034168:ℝ)*4198*halfTableVolume n 858 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 858),halfTent n A m*refund (J:ℝ) 4198 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=858) (step:=32) (height:=2123) (J₀:=8496) (Y:=4198)
    (rows:=25) (cols:=79) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 858 i=856+8*idx.val := by
        change endScore 858 i=856+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 858 i-856)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 858 i)=TerminalAlignedH2123.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH2123.table_sound (a:=8492) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H2123
