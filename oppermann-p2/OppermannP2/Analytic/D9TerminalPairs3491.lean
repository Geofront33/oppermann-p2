import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH3491
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H3491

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
  if hi : (q-1408)/8<20 then TerminalAlignedH3491.rows ⟨(q-1408)/8,hi⟩ else (0,0)

private def lowerTails : Fin 20 → ℕ := ![
  packedLowerTail% HighQuarterStride1432From664.row40, 3070,
  packedLowerTail% HighQuarterStride1432From664.row48, 3070,
  packedLowerTail% HighQuarterStride1432From664.row56, 3070,
  packedLowerTail% HighQuarterStride1432From664.output, 3070,
  packedLowerTail% HighD3RefundPilot.output, 3070,
  packedLowerTail% TerminalStride1504.row8, 3070,
  packedLowerTail% TerminalStride1504.row16, 3070,
  packedLowerTail% TerminalStride1504.row24, 3070,
  packedLowerTail% TerminalStride1504.row32, 3070,
  packedLowerTail% TerminalStride1504.row40, 3070,
  packedLowerTail% TerminalStride1504.row48, 3070,
  packedLowerTail% TerminalStride1504.row56, 3070,
  packedLowerTail% TerminalStride1504.output, 3070,
  packedLowerTail% TerminalStride1560.row8, 3070,
  packedLowerTail% TerminalStride1560.row16, 3070,
  packedLowerTail% TerminalStride1560.row24, 3070,
  packedLowerTail% TerminalStride1560.row32, 3070,
  packedLowerTail% TerminalStride1560.row40, 3070,
  packedLowerTail% TerminalStride1560.row48, 3070,
  packedLowerTail% TerminalStride1560.output, 3070]

private theorem tails_checked (i : Fin 20) :
    drop (lane (TerminalAlignedH3491.rows i) false) 3070 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-1408)/8<20 then lowerTails ⟨(q-1408)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 3070 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-3070)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1410 32 3491 13968 6934 19 130 =
      D9Terminal.credit creditRead 1410 32 3491 13968 6934 19 130 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 1410 32 i j
  have room : 3070 ≤ (b.address (offset 3491)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 130).map fun j =>
  if knownBox 1410 32 3491 13968 6934 (i,j) then
    let b := gridBox 1410 32 i j
    b.credit (creditRead b.leftEnd) (offset 3491) 1410 13968 6934
  else 0).sum

private theorem checked0 : rowCredit 0=7226874834 := by decide +kernel
private theorem checked1 : rowCredit 1=9155610692 := by decide +kernel
private theorem checked2 : rowCredit 2=8667715948 := by decide +kernel
private theorem checked3 : rowCredit 3=8195844647 := by decide +kernel
private theorem checked4 : rowCredit 4=7739710155 := by decide +kernel
private theorem checked5 : rowCredit 5=7299035025 := by decide +kernel
private theorem checked6 : rowCredit 6=6873550532 := by decide +kernel
private theorem checked7 : rowCredit 7=6462996303 := by decide +kernel
private theorem checked8 : rowCredit 8=6067120405 := by decide +kernel
private theorem checked9 : rowCredit 9=5685678874 := by decide +kernel
private theorem checked10 : rowCredit 10=5318435639 := by decide +kernel
private theorem checked11 : rowCredit 11=4965162283 := by decide +kernel
private theorem checked12 : rowCredit 12=4625637815 := by decide +kernel
private theorem checked13 : rowCredit 13=4299648607 := by decide +kernel
private theorem checked14 : rowCredit 14=3986988100 := by decide +kernel
private theorem checked15 : rowCredit 15=3687456677 := by decide +kernel
private theorem checked16 : rowCredit 16=3400861555 := by decide +kernel
private theorem checked17 : rowCredit 17=3127016573 := by decide +kernel
private theorem checked18 : rowCredit 18=2865742057 := by decide +kernel

private def rowQuotes : Fin 19 → ℕ := ![7226874834, 9155610692, 8667715948, 8195844647, 7739710155, 7299035025, 6873550532, 6462996303, 6067120405, 5685678874, 5318435639, 4965162283, 4625637815, 4299648607, 3986988100, 3687456677, 3400861555, 3127016573, 2865742057]

private theorem row_eq (i : Fin 19) : rowCredit i.val=rowQuotes i := by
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

private def rowQuote (i : ℕ) : ℕ :=
  if hi : i<19 then rowQuotes ⟨i,hi⟩ else 0

private theorem credit_exact :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1410 32 3491 13968 6934 19 130 = 109651086721 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 19) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^13964 ≤ ((n+1)^2-1)^4)
    (cap : 13968≤ J) : (109651086721:ℝ)*6934*halfTableVolume n 1410 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 1410),halfTent n A m*refund (J:ℝ) 6934 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=1410) (step:=32) (height:=3491) (J₀:=13968) (Y:=6934)
    (rows:=19) (cols:=130) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 20 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 1410 i=1408+8*idx.val := by
        change endScore 1410 i=1408+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 1410 i-1408)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 1410 i)=TerminalAlignedH3491.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH3491.table_sound (a:=13964) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H3491
