import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH2677
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H2677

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
  if hi : (q-1080)/8<26 then TerminalAlignedH2677.rows ⟨(q-1080)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride1112From664.row32, 4042,
  packedLowerTail% HighQuarterStride1112From664.row40, 4042,
  packedLowerTail% HighQuarterStride1112From664.row48, 4042,
  packedLowerTail% HighQuarterStride1112From664.row56, 4042,
  packedLowerTail% HighQuarterStride1112From664.output, 4042,
  packedLowerTail% HighQuarterStride1176From664.row8, 4042,
  packedLowerTail% HighQuarterStride1176From664.row16, 4042,
  packedLowerTail% HighQuarterStride1176From664.row24, 4042,
  packedLowerTail% HighQuarterStride1176From664.row32, 4042,
  packedLowerTail% HighQuarterStride1176From664.row40, 4042,
  packedLowerTail% HighQuarterStride1176From664.row48, 4042,
  packedLowerTail% HighQuarterStride1176From664.row56, 4042,
  packedLowerTail% HighQuarterStride1176From664.output, 4042,
  packedLowerTail% HighQuarterStride1240From664.row8, 4042,
  packedLowerTail% HighQuarterStride1240From664.row16, 4042,
  packedLowerTail% HighQuarterStride1240From664.row24, 4042,
  packedLowerTail% HighQuarterStride1240From664.row32, 4042,
  packedLowerTail% HighQuarterStride1240From664.row40, 4042,
  packedLowerTail% HighQuarterStride1240From664.row48, 4042,
  packedLowerTail% HighQuarterStride1240From664.row56, 4042,
  packedLowerTail% HighQuarterStride1240From664.output, 4042,
  packedLowerTail% HighQuarterStride1304From664.row8, 4042,
  packedLowerTail% HighQuarterStride1304From664.row16, 4042,
  packedLowerTail% HighQuarterStride1304From664.row24, 4042,
  packedLowerTail% HighQuarterStride1304From664.row32, 4042,
  packedLowerTail% HighQuarterStride1304From664.row40, 4042]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH2677.rows i) false) 4042 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-1080)/8<26 then lowerTails ⟨(q-1080)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 4042 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-4042)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1082 32 2677 10712 5306 25 100 =
      D9Terminal.credit creditRead 1082 32 2677 10712 5306 25 100 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 1082 32 i j
  have room : 4042 ≤ (b.address (offset 2677)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 100).map fun j =>
  if knownBox 1082 32 2677 10712 5306 (i,j) then
    let b := gridBox 1082 32 i j
    b.credit (creditRead b.leftEnd) (offset 2677) 1082 10712 5306
  else 0).sum

private theorem checked0 : rowCredit 0=9331722206 := by decide +kernel
private theorem checked1 : rowCredit 1=11632531731 := by decide +kernel
private theorem checked2 : rowCredit 2=10818134279 := by decide +kernel
private theorem checked3 : rowCredit 3=10038914481 := by decide +kernel
private theorem checked4 : rowCredit 4=9294066285 := by decide +kernel
private theorem checked5 : rowCredit 5=8582816288 := by decide +kernel
private theorem checked6 : rowCredit 6=7904422715 := by decide +kernel
private theorem checked7 : rowCredit 7=7258175000 := by decide +kernel
private theorem checked8 : rowCredit 8=6643392075 := by decide +kernel
private theorem checked9 : rowCredit 9=6059421499 := by decide +kernel
private theorem checked10 : rowCredit 10=5505639031 := by decide +kernel
private theorem checked11 : rowCredit 11=4981447085 := by decide +kernel
private theorem checked12 : rowCredit 12=4486274565 := by decide +kernel
private theorem checked13 : rowCredit 13=4019575553 := by decide +kernel
private theorem checked14 : rowCredit 14=3580828981 := by decide +kernel
private theorem checked15 : rowCredit 15=3169537888 := by decide +kernel
private theorem checked16 : rowCredit 16=2785228535 := by decide +kernel
private theorem checked17 : rowCredit 17=2427450229 := by decide +kernel
private theorem checked18 : rowCredit 18=2095774538 := by decide +kernel
private theorem checked19 : rowCredit 19=1789794742 := by decide +kernel
private theorem checked20 : rowCredit 20=1509125596 := by decide +kernel
private theorem checked21 : rowCredit 21=1253402713 := by decide +kernel
private theorem checked22 : rowCredit 22=1022282290 := by decide +kernel
private theorem checked23 : rowCredit 23=815440729 := by decide +kernel
private theorem checked24 : rowCredit 24=632574329 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![9331722206, 11632531731, 10818134279, 10038914481, 9294066285, 8582816288, 7904422715, 7258175000, 6643392075, 6059421499, 5505639031, 4981447085, 4486274565, 4019575553, 3580828981, 3169537888, 2785228535, 2427450229, 2095774538, 1789794742, 1509125596, 1253402713, 1022282290, 815440729, 632574329]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1082 32 2677 10712 5306 25 100 = 127637973363 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^10708 ≤ ((n+1)^2-1)^4)
    (cap : 10712≤ J) : (127637973363:ℝ)*5306*halfTableVolume n 1082 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 1082),halfTent n A m*refund (J:ℝ) 5306 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=1082) (step:=32) (height:=2677) (J₀:=10712) (Y:=5306)
    (rows:=25) (cols:=100) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 1082 i=1080+8*idx.val := by
        change endScore 1082 i=1080+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 1082 i-1080)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 1082 i)=TerminalAlignedH2677.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH2677.table_sound (a:=10708) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H2677
