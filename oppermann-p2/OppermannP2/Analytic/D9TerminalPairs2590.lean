import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH2590
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H2590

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
  if hi : (q-1040)/8<26 then TerminalAlignedH2590.rows ⟨(q-1040)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride1048From664.row56, 4136,
  packedLowerTail% HighQuarterStride1048From664.output, 4136,
  packedLowerTail% HighQuarterStride1112From664.row8, 4136,
  packedLowerTail% HighQuarterStride1112From664.row16, 4136,
  packedLowerTail% HighQuarterStride1112From664.row24, 4136,
  packedLowerTail% HighQuarterStride1112From664.row32, 4136,
  packedLowerTail% HighQuarterStride1112From664.row40, 4136,
  packedLowerTail% HighQuarterStride1112From664.row48, 4136,
  packedLowerTail% HighQuarterStride1112From664.row56, 4136,
  packedLowerTail% HighQuarterStride1112From664.output, 4136,
  packedLowerTail% HighQuarterStride1176From664.row8, 4136,
  packedLowerTail% HighQuarterStride1176From664.row16, 4136,
  packedLowerTail% HighQuarterStride1176From664.row24, 4136,
  packedLowerTail% HighQuarterStride1176From664.row32, 4136,
  packedLowerTail% HighQuarterStride1176From664.row40, 4136,
  packedLowerTail% HighQuarterStride1176From664.row48, 4136,
  packedLowerTail% HighQuarterStride1176From664.row56, 4136,
  packedLowerTail% HighQuarterStride1176From664.output, 4136,
  packedLowerTail% HighQuarterStride1240From664.row8, 4136,
  packedLowerTail% HighQuarterStride1240From664.row16, 4136,
  packedLowerTail% HighQuarterStride1240From664.row24, 4136,
  packedLowerTail% HighQuarterStride1240From664.row32, 4136,
  packedLowerTail% HighQuarterStride1240From664.row40, 4136,
  packedLowerTail% HighQuarterStride1240From664.row48, 4136,
  packedLowerTail% HighQuarterStride1240From664.row56, 4136,
  packedLowerTail% HighQuarterStride1240From664.output, 4136]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH2590.rows i) false) 4136 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-1040)/8<26 then lowerTails ⟨(q-1040)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 4136 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-4136)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1046 32 2590 10364 5132 25 97 =
      D9Terminal.credit creditRead 1046 32 2590 10364 5132 25 97 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 1046 32 i j
  have room : 4136 ≤ (b.address (offset 2590)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 97).map fun j =>
  if knownBox 1046 32 2590 10364 5132 (i,j) then
    let b := gridBox 1046 32 i j
    b.credit (creditRead b.leftEnd) (offset 2590) 1046 10364 5132
  else 0).sum

private theorem checked0 : rowCredit 0=3330496266 := by decide +kernel
private theorem checked1 : rowCredit 1=12524402065 := by decide +kernel
private theorem checked2 : rowCredit 2=11633069697 := by decide +kernel
private theorem checked3 : rowCredit 3=10781075695 := by decide +kernel
private theorem checked4 : rowCredit 4=9967480099 := by decide +kernel
private theorem checked5 : rowCredit 5=9191381872 := by decide +kernel
private theorem checked6 : rowCredit 6=8451918291 := by decide +kernel
private theorem checked7 : rowCredit 7=7748263549 := by decide +kernel
private theorem checked8 : rowCredit 8=7079627106 := by decide +kernel
private theorem checked9 : rowCredit 9=6445253215 := by decide +kernel
private theorem checked10 : rowCredit 10=5844419098 := by decide +kernel
private theorem checked11 : rowCredit 11=5276434010 := by decide +kernel
private theorem checked12 : rowCredit 12=4740638646 := by decide +kernel
private theorem checked13 : rowCredit 13=4236403749 := by decide +kernel
private theorem checked14 : rowCredit 14=3763129301 := by decide +kernel
private theorem checked15 : rowCredit 15=3320244009 := by decide +kernel
private theorem checked16 : rowCredit 16=2907204089 := by decide +kernel
private theorem checked17 : rowCredit 17=2523492969 := by decide +kernel
private theorem checked18 : rowCredit 18=2168620278 := by decide +kernel
private theorem checked19 : rowCredit 19=1842121472 := by decide +kernel
private theorem checked20 : rowCredit 20=1543557225 := by decide +kernel
private theorem checked21 : rowCredit 21=1272512786 := by decide +kernel
private theorem checked22 : rowCredit 22=1028597712 := by decide +kernel
private theorem checked23 : rowCredit 23=811445360 := by decide +kernel
private theorem checked24 : rowCredit 24=620712467 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![3330496266, 12524402065, 11633069697, 10781075695, 9967480099, 9191381872, 8451918291, 7748263549, 7079627106, 6445253215, 5844419098, 5276434010, 4740638646, 4236403749, 3763129301, 3320244009, 2907204089, 2523492969, 2168620278, 1842121472, 1543557225, 1272512786, 1028597712, 811445360, 620712467]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1046 32 2590 10364 5132 25 97 = 129052501026 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^10360 ≤ ((n+1)^2-1)^4)
    (cap : 10364≤ J) : (129052501026:ℝ)*5132*halfTableVolume n 1046 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 1046),halfTent n A m*refund (J:ℝ) 5132 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=1046) (step:=32) (height:=2590) (J₀:=10364) (Y:=5132)
    (rows:=25) (cols:=97) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 1046 i=1040+8*idx.val := by
        change endScore 1046 i=1040+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 1046 i-1040)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 1046 i)=TerminalAlignedH2590.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH2590.table_sound (a:=10360) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H2590
