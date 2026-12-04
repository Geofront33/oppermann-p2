import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH3185
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H3185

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
  if hi : (q-1280)/8<26 then TerminalAlignedH3185.rows ⟨(q-1280)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride1304From664.row40, 3426,
  packedLowerTail% HighQuarterStride1304From664.row48, 3426,
  packedLowerTail% HighQuarterStride1304From664.row56, 3426,
  packedLowerTail% HighQuarterStride1304From664.output, 3426,
  packedLowerTail% HighQuarterStride1368From664.row8, 3426,
  packedLowerTail% HighQuarterStride1368From664.row16, 3426,
  packedLowerTail% HighQuarterStride1368From664.row24, 3426,
  packedLowerTail% HighQuarterStride1368From664.row32, 3426,
  packedLowerTail% HighQuarterStride1368From664.row40, 3426,
  packedLowerTail% HighQuarterStride1368From664.row48, 3426,
  packedLowerTail% HighQuarterStride1368From664.row56, 3426,
  packedLowerTail% HighQuarterStride1368From664.output, 3426,
  packedLowerTail% HighQuarterStride1432From664.row8, 3426,
  packedLowerTail% HighQuarterStride1432From664.row16, 3426,
  packedLowerTail% HighQuarterStride1432From664.row24, 3426,
  packedLowerTail% HighQuarterStride1432From664.row32, 3426,
  packedLowerTail% HighQuarterStride1432From664.row40, 3426,
  packedLowerTail% HighQuarterStride1432From664.row48, 3426,
  packedLowerTail% HighQuarterStride1432From664.row56, 3426,
  packedLowerTail% HighQuarterStride1432From664.output, 3426,
  packedLowerTail% HighD3RefundPilot.output, 3426,
  packedLowerTail% TerminalStride1504.row8, 3426,
  packedLowerTail% TerminalStride1504.row16, 3426,
  packedLowerTail% TerminalStride1504.row24, 3426,
  packedLowerTail% TerminalStride1504.row32, 3426,
  packedLowerTail% TerminalStride1504.row40, 3426]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH3185.rows i) false) 3426 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-1280)/8<26 then lowerTails ⟨(q-1280)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 3426 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-3426)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1287 32 3185 12744 6322 25 119 =
      D9Terminal.credit creditRead 1287 32 3185 12744 6322 25 119 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 1287 32 i j
  have room : 3426 ≤ (b.address (offset 3185)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 119).map fun j =>
  if knownBox 1287 32 3185 12744 6322 (i,j) then
    let b := gridBox 1287 32 i j
    b.credit (creditRead b.leftEnd) (offset 3185) 1287 12744 6322
  else 0).sum

private theorem checked0 : rowCredit 0=1352794142 := by decide +kernel
private theorem checked1 : rowCredit 1=10308290837 := by decide +kernel
private theorem checked2 : rowCredit 2=9712881388 := by decide +kernel
private theorem checked3 : rowCredit 3=9138756596 := by decide +kernel
private theorem checked4 : rowCredit 4=8585497885 := by decide +kernel
private theorem checked5 : rowCredit 5=8052700949 := by decide +kernel
private theorem checked6 : rowCredit 6=7539975630 := by decide +kernel
private theorem checked7 : rowCredit 7=7046945031 := by decide +kernel
private theorem checked8 : rowCredit 8=6573245581 := by decide +kernel
private theorem checked9 : rowCredit 9=6118526291 := by decide +kernel
private theorem checked10 : rowCredit 10=5682448628 := by decide +kernel
private theorem checked11 : rowCredit 11=5264686153 := by decide +kernel
private theorem checked12 : rowCredit 12=4864924044 := by decide +kernel
private theorem checked13 : rowCredit 13=4482858962 := by decide +kernel
private theorem checked14 : rowCredit 14=4118198732 := by decide +kernel
private theorem checked15 : rowCredit 15=3770661927 := by decide +kernel
private theorem checked16 : rowCredit 16=3439977779 := by decide +kernel
private theorem checked17 : rowCredit 17=3125885843 := by decide +kernel
private theorem checked18 : rowCredit 18=2828135741 := by decide +kernel
private theorem checked19 : rowCredit 19=2546487042 := by decide +kernel
private theorem checked20 : rowCredit 20=2280708882 := by decide +kernel
private theorem checked21 : rowCredit 21=2030579952 := by decide +kernel
private theorem checked22 : rowCredit 22=1795888202 := by decide +kernel
private theorem checked23 : rowCredit 23=1576430655 := by decide +kernel
private theorem checked24 : rowCredit 24=1372013334 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![1352794142, 10308290837, 9712881388, 9138756596, 8585497885, 8052700949, 7539975630, 7046945031, 6573245581, 6118526291, 5682448628, 5264686153, 4864924044, 4482858962, 4118198732, 3770661927, 3439977779, 3125885843, 2828135741, 2546487042, 2280708882, 2030579952, 1795888202, 1576430655, 1372013334]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1287 32 3185 12744 6322 25 119 = 123609500206 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^12740 ≤ ((n+1)^2-1)^4)
    (cap : 12744≤ J) : (123609500206:ℝ)*6322*halfTableVolume n 1287 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 1287),halfTent n A m*refund (J:ℝ) 6322 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=1287) (step:=32) (height:=3185) (J₀:=12744) (Y:=6322)
    (rows:=25) (cols:=119) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 1287 i=1280+8*idx.val := by
        change endScore 1287 i=1280+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 1287 i-1280)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 1287 i)=TerminalAlignedH3185.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH3185.table_sound (a:=12740) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H3185
