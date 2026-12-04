import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH2865
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H2865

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
  if hi : (q-1152)/8<26 then TerminalAlignedH2865.rows ⟨(q-1152)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride1176From664.row40, 3810,
  packedLowerTail% HighQuarterStride1176From664.row48, 3810,
  packedLowerTail% HighQuarterStride1176From664.row56, 3810,
  packedLowerTail% HighQuarterStride1176From664.output, 3810,
  packedLowerTail% HighQuarterStride1240From664.row8, 3810,
  packedLowerTail% HighQuarterStride1240From664.row16, 3810,
  packedLowerTail% HighQuarterStride1240From664.row24, 3810,
  packedLowerTail% HighQuarterStride1240From664.row32, 3810,
  packedLowerTail% HighQuarterStride1240From664.row40, 3810,
  packedLowerTail% HighQuarterStride1240From664.row48, 3810,
  packedLowerTail% HighQuarterStride1240From664.row56, 3810,
  packedLowerTail% HighQuarterStride1240From664.output, 3810,
  packedLowerTail% HighQuarterStride1304From664.row8, 3810,
  packedLowerTail% HighQuarterStride1304From664.row16, 3810,
  packedLowerTail% HighQuarterStride1304From664.row24, 3810,
  packedLowerTail% HighQuarterStride1304From664.row32, 3810,
  packedLowerTail% HighQuarterStride1304From664.row40, 3810,
  packedLowerTail% HighQuarterStride1304From664.row48, 3810,
  packedLowerTail% HighQuarterStride1304From664.row56, 3810,
  packedLowerTail% HighQuarterStride1304From664.output, 3810,
  packedLowerTail% HighQuarterStride1368From664.row8, 3810,
  packedLowerTail% HighQuarterStride1368From664.row16, 3810,
  packedLowerTail% HighQuarterStride1368From664.row24, 3810,
  packedLowerTail% HighQuarterStride1368From664.row32, 3810,
  packedLowerTail% HighQuarterStride1368From664.row40, 3810,
  packedLowerTail% HighQuarterStride1368From664.row48, 3810]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH2865.rows i) false) 3810 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-1152)/8<26 then lowerTails ⟨(q-1152)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 3810 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-3810)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1157 32 2865 11464 5682 25 107 =
      D9Terminal.credit creditRead 1157 32 2865 11464 5682 25 107 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 1157 32 i j
  have room : 3810 ≤ (b.address (offset 2865)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 107).map fun j =>
  if knownBox 1157 32 2865 11464 5682 (i,j) then
    let b := gridBox 1157 32 i j
    b.credit (creditRead b.leftEnd) (offset 2865) 1157 11464 5682
  else 0).sum

private theorem checked0 : rowCredit 0=4483396384 := by decide +kernel
private theorem checked1 : rowCredit 1=11288592550 := by decide +kernel
private theorem checked2 : rowCredit 2=10560559293 := by decide +kernel
private theorem checked3 : rowCredit 3=9861585071 := by decide +kernel
private theorem checked4 : rowCredit 4=9191039290 := by decide +kernel
private theorem checked5 : rowCredit 5=8548315664 := by decide +kernel
private theorem checked6 : rowCredit 6=7932831318 := by decide +kernel
private theorem checked7 : rowCredit 7=7344025340 := by decide +kernel
private theorem checked8 : rowCredit 8=6781359068 := by decide +kernel
private theorem checked9 : rowCredit 9=6244314873 := by decide +kernel
private theorem checked10 : rowCredit 10=5732395261 := by decide +kernel
private theorem checked11 : rowCredit 11=5245122952 := by decide +kernel
private theorem checked12 : rowCredit 12=4782039769 := by decide +kernel
private theorem checked13 : rowCredit 13=4342706278 := by decide +kernel
private theorem checked14 : rowCredit 14=3926701316 := by decide +kernel
private theorem checked15 : rowCredit 15=3533621359 := by decide +kernel
private theorem checked16 : rowCredit 16=3163080284 := by decide +kernel
private theorem checked17 : rowCredit 17=2814708767 := by decide +kernel
private theorem checked18 : rowCredit 18=2488153907 := by decide +kernel
private theorem checked19 : rowCredit 19=2183078954 := by decide +kernel
private theorem checked20 : rowCredit 20=1899162852 := by decide +kernel
private theorem checked21 : rowCredit 21=1636099949 := by decide +kernel
private theorem checked22 : rowCredit 22=1393599742 := by decide +kernel
private theorem checked23 : rowCredit 23=1171386528 := by decide +kernel
private theorem checked24 : rowCredit 24=969199233 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![4483396384, 11288592550, 10560559293, 9861585071, 9191039290, 8548315664, 7932831318, 7344025340, 6781359068, 6244314873, 5732395261, 5245122952, 4782039769, 4342706278, 3926701316, 3533621359, 3163080284, 2814708767, 2488153907, 2183078954, 1899162852, 1636099949, 1393599742, 1171386528, 969199233]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1157 32 2865 11464 5682 25 107 = 127517076002 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^11460 ≤ ((n+1)^2-1)^4)
    (cap : 11464≤ J) : (127517076002:ℝ)*5682*halfTableVolume n 1157 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 1157),halfTent n A m*refund (J:ℝ) 5682 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=1157) (step:=32) (height:=2865) (J₀:=11464) (Y:=5682)
    (rows:=25) (cols:=107) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 1157 i=1152+8*idx.val := by
        change endScore 1157 i=1152+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 1157 i-1152)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 1157 i)=TerminalAlignedH2865.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH2865.table_sound (a:=11460) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H2865
