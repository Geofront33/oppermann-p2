import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH3019
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H3019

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
  if hi : (q-1216)/8<26 then TerminalAlignedH3019.rows ⟨(q-1216)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride1240From664.row40, 3630,
  packedLowerTail% HighQuarterStride1240From664.row48, 3630,
  packedLowerTail% HighQuarterStride1240From664.row56, 3630,
  packedLowerTail% HighQuarterStride1240From664.output, 3630,
  packedLowerTail% HighQuarterStride1304From664.row8, 3630,
  packedLowerTail% HighQuarterStride1304From664.row16, 3630,
  packedLowerTail% HighQuarterStride1304From664.row24, 3630,
  packedLowerTail% HighQuarterStride1304From664.row32, 3630,
  packedLowerTail% HighQuarterStride1304From664.row40, 3630,
  packedLowerTail% HighQuarterStride1304From664.row48, 3630,
  packedLowerTail% HighQuarterStride1304From664.row56, 3630,
  packedLowerTail% HighQuarterStride1304From664.output, 3630,
  packedLowerTail% HighQuarterStride1368From664.row8, 3630,
  packedLowerTail% HighQuarterStride1368From664.row16, 3630,
  packedLowerTail% HighQuarterStride1368From664.row24, 3630,
  packedLowerTail% HighQuarterStride1368From664.row32, 3630,
  packedLowerTail% HighQuarterStride1368From664.row40, 3630,
  packedLowerTail% HighQuarterStride1368From664.row48, 3630,
  packedLowerTail% HighQuarterStride1368From664.row56, 3630,
  packedLowerTail% HighQuarterStride1368From664.output, 3630,
  packedLowerTail% HighQuarterStride1432From664.row8, 3630,
  packedLowerTail% HighQuarterStride1432From664.row16, 3630,
  packedLowerTail% HighQuarterStride1432From664.row24, 3630,
  packedLowerTail% HighQuarterStride1432From664.row32, 3630,
  packedLowerTail% HighQuarterStride1432From664.row40, 3630,
  packedLowerTail% HighQuarterStride1432From664.row48, 3630]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH3019.rows i) false) 3630 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-1216)/8<26 then lowerTails ⟨(q-1216)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 3630 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-3630)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1220 32 3019 12080 5990 25 113 =
      D9Terminal.credit creditRead 1220 32 3019 12080 5990 25 113 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 1220 32 i j
  have room : 3630 ≤ (b.address (offset 3019)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 113).map fun j =>
  if knownBox 1220 32 3019 12080 5990 (i,j) then
    let b := gridBox 1220 32 i j
    b.credit (creditRead b.leftEnd) (offset 3019) 1220 12080 5990
  else 0).sum

private theorem checked0 : rowCredit 0=5605279935 := by decide +kernel
private theorem checked1 : rowCredit 1=10597970517 := by decide +kernel
private theorem checked2 : rowCredit 2=9946045128 := by decide +kernel
private theorem checked3 : rowCredit 3=9318886717 := by decide +kernel
private theorem checked4 : rowCredit 4=8715985777 := by decide +kernel
private theorem checked5 : rowCredit 5=8136851315 := by decide +kernel
private theorem checked6 : rowCredit 6=7581010243 := by decide +kernel
private theorem checked7 : rowCredit 7=7048006665 := by decide +kernel
private theorem checked8 : rowCredit 8=6537401690 := by decide +kernel
private theorem checked9 : rowCredit 9=6048772629 := by decide +kernel
private theorem checked10 : rowCredit 10=5581712541 := by decide +kernel
private theorem checked11 : rowCredit 11=5135830046 := by decide +kernel
private theorem checked12 : rowCredit 12=4710748612 := by decide +kernel
private theorem checked13 : rowCredit 13=4306106243 := by decide +kernel
private theorem checked14 : rowCredit 14=3921555220 := by decide +kernel
private theorem checked15 : rowCredit 15=3556761513 := by decide +kernel
private theorem checked16 : rowCredit 16=3211404677 := by decide +kernel
private theorem checked17 : rowCredit 17=2885177317 := by decide +kernel
private theorem checked18 : rowCredit 18=2577784929 := by decide +kernel
private theorem checked19 : rowCredit 19=2288945596 := by decide +kernel
private theorem checked20 : rowCredit 20=2018389628 := by decide +kernel
private theorem checked21 : rowCredit 21=1765859419 := by decide +kernel
private theorem checked22 : rowCredit 22=1531109184 := by decide +kernel
private theorem checked23 : rowCredit 23=1313904703 := by decide +kernel
private theorem checked24 : rowCredit 24=1114023176 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![5605279935, 10597970517, 9946045128, 9318886717, 8715985777, 8136851315, 7581010243, 7048006665, 6537401690, 6048772629, 5581712541, 5135830046, 4710748612, 4306106243, 3921555220, 3556761513, 3211404677, 2885177317, 2577784929, 2288945596, 2018389628, 1765859419, 1531109184, 1313904703, 1114023176]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1220 32 3019 12080 5990 25 113 = 125455523420 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^12076 ≤ ((n+1)^2-1)^4)
    (cap : 12080≤ J) : (125455523420:ℝ)*5990*halfTableVolume n 1220 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 1220),halfTent n A m*refund (J:ℝ) 5990 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=1220) (step:=32) (height:=3019) (J₀:=12080) (Y:=5990)
    (rows:=25) (cols:=113) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 1220 i=1216+8*idx.val := by
        change endScore 1220 i=1216+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 1220 i-1216)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 1220 i)=TerminalAlignedH3019.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH3019.table_sound (a:=12076) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H3019
