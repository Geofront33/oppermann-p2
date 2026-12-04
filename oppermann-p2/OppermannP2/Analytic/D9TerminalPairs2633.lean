import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH2633
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H2633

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
  if hi : (q-1064)/8<25 then TerminalAlignedH2633.rows ⟨(q-1064)/8,hi⟩ else (0,0)

private def lowerTails : Fin 25 → ℕ := ![
  packedLowerTail% HighQuarterStride1112From664.row16, 4098,
  packedLowerTail% HighQuarterStride1112From664.row24, 4098,
  packedLowerTail% HighQuarterStride1112From664.row32, 4098,
  packedLowerTail% HighQuarterStride1112From664.row40, 4098,
  packedLowerTail% HighQuarterStride1112From664.row48, 4098,
  packedLowerTail% HighQuarterStride1112From664.row56, 4098,
  packedLowerTail% HighQuarterStride1112From664.output, 4098,
  packedLowerTail% HighQuarterStride1176From664.row8, 4098,
  packedLowerTail% HighQuarterStride1176From664.row16, 4098,
  packedLowerTail% HighQuarterStride1176From664.row24, 4098,
  packedLowerTail% HighQuarterStride1176From664.row32, 4098,
  packedLowerTail% HighQuarterStride1176From664.row40, 4098,
  packedLowerTail% HighQuarterStride1176From664.row48, 4098,
  packedLowerTail% HighQuarterStride1176From664.row56, 4098,
  packedLowerTail% HighQuarterStride1176From664.output, 4098,
  packedLowerTail% HighQuarterStride1240From664.row8, 4098,
  packedLowerTail% HighQuarterStride1240From664.row16, 4098,
  packedLowerTail% HighQuarterStride1240From664.row24, 4098,
  packedLowerTail% HighQuarterStride1240From664.row32, 4098,
  packedLowerTail% HighQuarterStride1240From664.row40, 4098,
  packedLowerTail% HighQuarterStride1240From664.row48, 4098,
  packedLowerTail% HighQuarterStride1240From664.row56, 4098,
  packedLowerTail% HighQuarterStride1240From664.output, 4098,
  packedLowerTail% HighQuarterStride1304From664.row8, 4098,
  packedLowerTail% HighQuarterStride1304From664.row16, 4098]

private theorem tails_checked (i : Fin 25) :
    drop (lane (TerminalAlignedH2633.rows i) false) 4098 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-1064)/8<25 then lowerTails ⟨(q-1064)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 4098 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-4098)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1064 32 2633 10536 5218 24 98 =
      D9Terminal.credit creditRead 1064 32 2633 10536 5218 24 98 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 1064 32 i j
  have room : 4098 ≤ (b.address (offset 2633)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 98).map fun j =>
  if knownBox 1064 32 2633 10536 5218 (i,j) then
    let b := gridBox 1064 32 i j
    b.credit (creditRead b.leftEnd) (offset 2633) 1064 10536 5218
  else 0).sum

private theorem checked0 : rowCredit 0=12486995001 := by decide +kernel
private theorem checked1 : rowCredit 1=11616911170 := by decide +kernel
private theorem checked2 : rowCredit 2=10784462360 := by decide +kernel
private theorem checked3 : rowCredit 3=9988759872 := by decide +kernel
private theorem checked4 : rowCredit 4=9228951906 := by decide +kernel
private theorem checked5 : rowCredit 5=8504221758 := by decide +kernel
private theorem checked6 : rowCredit 6=7813787509 := by decide +kernel
private theorem checked7 : rowCredit 7=7156900007 := by decide +kernel
private theorem checked8 : rowCredit 8=6532841885 := by decide +kernel
private theorem checked9 : rowCredit 9=5940927049 := by decide +kernel
private theorem checked10 : rowCredit 10=5380499132 := by decide +kernel
private theorem checked11 : rowCredit 11=4850930643 := by decide +kernel
private theorem checked12 : rowCredit 12=4351622490 := by decide +kernel
private theorem checked13 : rowCredit 13=3882002603 := by decide +kernel
private theorem checked14 : rowCredit 14=3441525688 := by decide +kernel
private theorem checked15 : rowCredit 15=3029672080 := by decide +kernel
private theorem checked16 : rowCredit 16=2645947363 := by decide +kernel
private theorem checked17 : rowCredit 17=2289881701 := by decide +kernel
private theorem checked18 : rowCredit 18=1961029073 := by decide +kernel
private theorem checked19 : rowCredit 19=1658967026 := by decide +kernel
private theorem checked20 : rowCredit 20=1383296036 := by decide +kernel
private theorem checked21 : rowCredit 21=1133639008 := by decide +kernel
private theorem checked22 : rowCredit 22=909641065 := by decide +kernel
private theorem checked23 : rowCredit 23=710969034 := by decide +kernel

private def rowQuotes : Fin 24 → ℕ := ![12486995001, 11616911170, 10784462360, 9988759872, 9228951906, 8504221758, 7813787509, 7156900007, 6532841885, 5940927049, 5380499132, 4850930643, 4351622490, 3882002603, 3441525688, 3029672080, 2645947363, 2289881701, 1961029073, 1658967026, 1383296036, 1133639008, 909641065, 710969034]

private theorem row_eq (i : Fin 24) : rowCredit i.val=rowQuotes i := by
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

private def rowQuote (i : ℕ) : ℕ :=
  if hi : i<24 then rowQuotes ⟨i,hi⟩ else 0

private theorem credit_exact :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1064 32 2633 10536 5218 24 98 = 127684381459 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 24) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^10532 ≤ ((n+1)^2-1)^4)
    (cap : 10536≤ J) : (127684381459:ℝ)*5218*halfTableVolume n 1064 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 1064),halfTent n A m*refund (J:ℝ) 5218 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=1064) (step:=32) (height:=2633) (J₀:=10536) (Y:=5218)
    (rows:=24) (cols:=98) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 25 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 1064 i=1064+8*idx.val := by
        change endScore 1064 i=1064+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 1064 i-1064)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 1064 i)=TerminalAlignedH2633.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH2633.table_sound (a:=10532) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H2633
