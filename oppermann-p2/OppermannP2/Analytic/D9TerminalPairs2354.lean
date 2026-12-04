import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH2354
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H2354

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
  if hi : (q-944)/8<26 then TerminalAlignedH2354.rows ⟨(q-944)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride984From664.row24, 4416,
  packedLowerTail% HighQuarterStride984From664.row32, 4416,
  packedLowerTail% HighQuarterStride984From664.row40, 4416,
  packedLowerTail% HighQuarterStride984From664.row48, 4416,
  packedLowerTail% HighQuarterStride984From664.row56, 4416,
  packedLowerTail% HighQuarterStride984From664.output, 4416,
  packedLowerTail% HighQuarterStride1048From664.row8, 4416,
  packedLowerTail% HighQuarterStride1048From664.row16, 4416,
  packedLowerTail% HighQuarterStride1048From664.row24, 4416,
  packedLowerTail% HighQuarterStride1048From664.row32, 4416,
  packedLowerTail% HighQuarterStride1048From664.row40, 4416,
  packedLowerTail% HighQuarterStride1048From664.row48, 4416,
  packedLowerTail% HighQuarterStride1048From664.row56, 4416,
  packedLowerTail% HighQuarterStride1048From664.output, 4416,
  packedLowerTail% HighQuarterStride1112From664.row8, 4416,
  packedLowerTail% HighQuarterStride1112From664.row16, 4416,
  packedLowerTail% HighQuarterStride1112From664.row24, 4416,
  packedLowerTail% HighQuarterStride1112From664.row32, 4416,
  packedLowerTail% HighQuarterStride1112From664.row40, 4416,
  packedLowerTail% HighQuarterStride1112From664.row48, 4416,
  packedLowerTail% HighQuarterStride1112From664.row56, 4416,
  packedLowerTail% HighQuarterStride1112From664.output, 4416,
  packedLowerTail% HighQuarterStride1176From664.row8, 4416,
  packedLowerTail% HighQuarterStride1176From664.row16, 4416,
  packedLowerTail% HighQuarterStride1176From664.row24, 4416,
  packedLowerTail% HighQuarterStride1176From664.row32, 4416]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH2354.rows i) false) 4416 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-944)/8<26 then lowerTails ⟨(q-944)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 4416 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-4416)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 951 32 2354 9420 4660 25 88 =
      D9Terminal.credit creditRead 951 32 2354 9420 4660 25 88 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 951 32 i j
  have room : 4416 ≤ (b.address (offset 2354)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 88).map fun j =>
  if knownBox 951 32 2354 9420 4660 (i,j) then
    let b := gridBox 951 32 i j
    b.credit (creditRead b.leftEnd) (offset 2354) 951 9420 4660
  else 0).sum

private theorem checked0 : rowCredit 0=1844077711 := by decide +kernel
private theorem checked1 : rowCredit 1=13810346269 := by decide +kernel
private theorem checked2 : rowCredit 2=12731192709 := by decide +kernel
private theorem checked3 : rowCredit 3=11704437917 := by decide +kernel
private theorem checked4 : rowCredit 4=10728708467 := by decide +kernel
private theorem checked5 : rowCredit 5=9802695293 := by decide +kernel
private theorem checked6 : rowCredit 6=8925150804 := by decide +kernel
private theorem checked7 : rowCredit 7=8094885144 := by decide +kernel
private theorem checked8 : rowCredit 8=7310765592 := by decide +kernel
private theorem checked9 : rowCredit 9=6571713675 := by decide +kernel
private theorem checked10 : rowCredit 10=5876703333 := by decide +kernel
private theorem checked11 : rowCredit 11=5224759536 := by decide +kernel
private theorem checked12 : rowCredit 12=4614955479 := by decide +kernel
private theorem checked13 : rowCredit 13=4046412456 := by decide +kernel
private theorem checked14 : rowCredit 14=3518297564 := by decide +kernel
private theorem checked15 : rowCredit 15=3029822104 := by decide +kernel
private theorem checked16 : rowCredit 16=2580241175 := by decide +kernel
private theorem checked17 : rowCredit 17=2168851844 := by decide +kernel
private theorem checked18 : rowCredit 18=1794992382 := by decide +kernel
private theorem checked19 : rowCredit 19=1458041289 := by decide +kernel
private theorem checked20 : rowCredit 20=1157416360 := by decide +kernel
private theorem checked21 : rowCredit 21=892574078 := by decide +kernel
private theorem checked22 : rowCredit 22=663008830 := by decide +kernel
private theorem checked23 : rowCredit 23=468252369 := by decide +kernel
private theorem checked24 : rowCredit 24=307873394 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![1844077711, 13810346269, 12731192709, 11704437917, 10728708467, 9802695293, 8925150804, 8094885144, 7310765592, 6571713675, 5876703333, 5224759536, 4614955479, 4046412456, 3518297564, 3029822104, 2580241175, 2168851844, 1794992382, 1458041289, 1157416360, 892574078, 663008830, 468252369, 307873394]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 951 32 2354 9420 4660 25 88 = 129326175774 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^9416 ≤ ((n+1)^2-1)^4)
    (cap : 9420≤ J) : (129326175774:ℝ)*4660*halfTableVolume n 951 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 951),halfTent n A m*refund (J:ℝ) 4660 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=951) (step:=32) (height:=2354) (J₀:=9420) (Y:=4660)
    (rows:=25) (cols:=88) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 951 i=944+8*idx.val := by
        change endScore 951 i=944+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 951 i-944)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 951 i)=TerminalAlignedH2354.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH2354.table_sound (a:=9416) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H2354
