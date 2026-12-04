import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH3128
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H3128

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
  if hi : (q-1264)/8<25 then TerminalAlignedH3128.rows ⟨(q-1264)/8,hi⟩ else (0,0)

private def lowerTails : Fin 25 → ℕ := ![
  packedLowerTail% HighQuarterStride1304From664.row24, 3508,
  packedLowerTail% HighQuarterStride1304From664.row32, 3508,
  packedLowerTail% HighQuarterStride1304From664.row40, 3508,
  packedLowerTail% HighQuarterStride1304From664.row48, 3508,
  packedLowerTail% HighQuarterStride1304From664.row56, 3508,
  packedLowerTail% HighQuarterStride1304From664.output, 3508,
  packedLowerTail% HighQuarterStride1368From664.row8, 3508,
  packedLowerTail% HighQuarterStride1368From664.row16, 3508,
  packedLowerTail% HighQuarterStride1368From664.row24, 3508,
  packedLowerTail% HighQuarterStride1368From664.row32, 3508,
  packedLowerTail% HighQuarterStride1368From664.row40, 3508,
  packedLowerTail% HighQuarterStride1368From664.row48, 3508,
  packedLowerTail% HighQuarterStride1368From664.row56, 3508,
  packedLowerTail% HighQuarterStride1368From664.output, 3508,
  packedLowerTail% HighQuarterStride1432From664.row8, 3508,
  packedLowerTail% HighQuarterStride1432From664.row16, 3508,
  packedLowerTail% HighQuarterStride1432From664.row24, 3508,
  packedLowerTail% HighQuarterStride1432From664.row32, 3508,
  packedLowerTail% HighQuarterStride1432From664.row40, 3508,
  packedLowerTail% HighQuarterStride1432From664.row48, 3508,
  packedLowerTail% HighQuarterStride1432From664.row56, 3508,
  packedLowerTail% HighQuarterStride1432From664.output, 3508,
  packedLowerTail% HighD3RefundPilot.output, 3508,
  packedLowerTail% TerminalStride1504.row8, 3508,
  packedLowerTail% TerminalStride1504.row16, 3508]

private theorem tails_checked (i : Fin 25) :
    drop (lane (TerminalAlignedH3128.rows i) false) 3508 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-1264)/8<25 then lowerTails ⟨(q-1264)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 3508 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-3508)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1264 32 3128 12516 6208 24 117 =
      D9Terminal.credit creditRead 1264 32 3128 12516 6208 24 117 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 1264 32 i j
  have room : 3508 ≤ (b.address (offset 3128)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 117).map fun j =>
  if knownBox 1264 32 3128 12516 6208 (i,j) then
    let b := gridBox 1264 32 i j
    b.credit (creditRead b.leftEnd) (offset 3128) 1264 12516 6208
  else 0).sum

private theorem checked0 : rowCredit 0=10564914241 := by decide +kernel
private theorem checked1 : rowCredit 1=9945195501 := by decide +kernel
private theorem checked2 : rowCredit 2=9347994433 := by decide +kernel
private theorem checked3 : rowCredit 3=8772859713 := by decide +kernel
private theorem checked4 : rowCredit 4=8219355642 := by decide +kernel
private theorem checked5 : rowCredit 5=7687062005 := by decide +kernel
private theorem checked6 : rowCredit 6=7175573279 := by decide +kernel
private theorem checked7 : rowCredit 7=6684498231 := by decide +kernel
private theorem checked8 : rowCredit 8=6213459764 := by decide +kernel
private theorem checked9 : rowCredit 9=5762094140 := by decide +kernel
private theorem checked10 : rowCredit 10=5330050980 := by decide +kernel
private theorem checked11 : rowCredit 11=4916992569 := by decide +kernel
private theorem checked12 : rowCredit 12=4522593743 := by decide +kernel
private theorem checked13 : rowCredit 13=4146541523 := by decide +kernel
private theorem checked14 : rowCredit 14=3788534691 := by decide +kernel
private theorem checked15 : rowCredit 15=3448283629 := by decide +kernel
private theorem checked16 : rowCredit 16=3125510026 := by decide +kernel
private theorem checked17 : rowCredit 17=2819946518 := by decide +kernel
private theorem checked18 : rowCredit 18=2531336560 := by decide +kernel
private theorem checked19 : rowCredit 19=2259434135 := by decide +kernel
private theorem checked20 : rowCredit 20=2004003538 := by decide +kernel
private theorem checked21 : rowCredit 21=1764819210 := by decide +kernel
private theorem checked22 : rowCredit 22=1541665470 := by decide +kernel
private theorem checked23 : rowCredit 23=1334336429 := by decide +kernel

private def rowQuotes : Fin 24 → ℕ := ![10564914241, 9945195501, 9347994433, 8772859713, 8219355642, 7687062005, 7175573279, 6684498231, 6213459764, 5762094140, 5330050980, 4916992569, 4522593743, 4146541523, 3788534691, 3448283629, 3125510026, 2819946518, 2531336560, 2259434135, 2004003538, 1764819210, 1541665470, 1334336429]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1264 32 3128 12516 6208 24 117 = 123907055970 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 24) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^12512 ≤ ((n+1)^2-1)^4)
    (cap : 12516≤ J) : (123907055970:ℝ)*6208*halfTableVolume n 1264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 1264),halfTent n A m*refund (J:ℝ) 6208 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=1264) (step:=32) (height:=3128) (J₀:=12516) (Y:=6208)
    (rows:=24) (cols:=117) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 25 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 1264 i=1264+8*idx.val := by
        change endScore 1264 i=1264+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 1264 i-1264)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 1264 i)=TerminalAlignedH3128.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH3128.table_sound (a:=12512) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H3128
