import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH3243
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H3243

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
  if hi : (q-1304)/8<26 then TerminalAlignedH3243.rows ⟨(q-1304)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride1304From664.output, 3358,
  packedLowerTail% HighQuarterStride1368From664.row8, 3358,
  packedLowerTail% HighQuarterStride1368From664.row16, 3358,
  packedLowerTail% HighQuarterStride1368From664.row24, 3358,
  packedLowerTail% HighQuarterStride1368From664.row32, 3358,
  packedLowerTail% HighQuarterStride1368From664.row40, 3358,
  packedLowerTail% HighQuarterStride1368From664.row48, 3358,
  packedLowerTail% HighQuarterStride1368From664.row56, 3358,
  packedLowerTail% HighQuarterStride1368From664.output, 3358,
  packedLowerTail% HighQuarterStride1432From664.row8, 3358,
  packedLowerTail% HighQuarterStride1432From664.row16, 3358,
  packedLowerTail% HighQuarterStride1432From664.row24, 3358,
  packedLowerTail% HighQuarterStride1432From664.row32, 3358,
  packedLowerTail% HighQuarterStride1432From664.row40, 3358,
  packedLowerTail% HighQuarterStride1432From664.row48, 3358,
  packedLowerTail% HighQuarterStride1432From664.row56, 3358,
  packedLowerTail% HighQuarterStride1432From664.output, 3358,
  packedLowerTail% HighD3RefundPilot.output, 3358,
  packedLowerTail% TerminalStride1504.row8, 3358,
  packedLowerTail% TerminalStride1504.row16, 3358,
  packedLowerTail% TerminalStride1504.row24, 3358,
  packedLowerTail% TerminalStride1504.row32, 3358,
  packedLowerTail% TerminalStride1504.row40, 3358,
  packedLowerTail% TerminalStride1504.row48, 3358,
  packedLowerTail% TerminalStride1504.row56, 3358,
  packedLowerTail% TerminalStride1504.output, 3358]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH3243.rows i) false) 3358 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-1304)/8<26 then lowerTails ⟨(q-1304)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 3358 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-3358)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1310 32 3243 12976 6438 25 121 =
      D9Terminal.credit creditRead 1310 32 3243 12976 6438 25 121 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 1310 32 i j
  have room : 3358 ≤ (b.address (offset 3243)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 121).map fun j =>
  if knownBox 1310 32 3243 12976 6438 (i,j) then
    let b := gridBox 1310 32 i j
    b.credit (creditRead b.leftEnd) (offset 3243) 1310 12976 6438
  else 0).sum

private theorem checked0 : rowCredit 0=2648436559 := by decide +kernel
private theorem checked1 : rowCredit 1=10085149553 := by decide +kernel
private theorem checked2 : rowCredit 2=9512149169 := by decide +kernel
private theorem checked3 : rowCredit 3=8959283905 := by decide +kernel
private theorem checked4 : rowCredit 4=8426164844 := by decide +kernel
private theorem checked5 : rowCredit 5=7912416425 := by decide +kernel
private theorem checked6 : rowCredit 6=7417675566 := by decide +kernel
private theorem checked7 : rowCredit 7=6941591638 := by decide +kernel
private theorem checked8 : rowCredit 8=6483826047 := by decide +kernel
private theorem checked9 : rowCredit 9=6044051723 := by decide +kernel
private theorem checked10 : rowCredit 10=5621953005 := by decide +kernel
private theorem checked11 : rowCredit 11=5217225299 := by decide +kernel
private theorem checked12 : rowCredit 12=4829574648 := by decide +kernel
private theorem checked13 : rowCredit 13=4458717626 := by decide +kernel
private theorem checked14 : rowCredit 14=4104380982 := by decide +kernel
private theorem checked15 : rowCredit 15=3766301398 := by decide +kernel
private theorem checked16 : rowCredit 16=3444225318 := by decide +kernel
private theorem checked17 : rowCredit 17=3137908571 := by decide +kernel
private theorem checked18 : rowCredit 18=2847116333 := by decide +kernel
private theorem checked19 : rowCredit 19=2571622842 := by decide +kernel
private theorem checked20 : rowCredit 20=2311211142 := by decide +kernel
private theorem checked21 : rowCredit 21=2065673043 := by decide +kernel
private theorem checked22 : rowCredit 22=1834808844 := by decide +kernel
private theorem checked23 : rowCredit 23=1618427213 := by decide +kernel
private theorem checked24 : rowCredit 24=1416345040 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![2648436559, 10085149553, 9512149169, 8959283905, 8426164844, 7912416425, 7417675566, 6941591638, 6483826047, 6044051723, 5621953005, 5217225299, 4829574648, 4458717626, 4104380982, 3766301398, 3444225318, 3137908571, 2847116333, 2571622842, 2311211142, 2065673043, 1834808844, 1618427213, 1416345040]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1310 32 3243 12976 6438 25 121 = 123676236733 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^12972 ≤ ((n+1)^2-1)^4)
    (cap : 12976≤ J) : (123676236733:ℝ)*6438*halfTableVolume n 1310 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 1310),halfTent n A m*refund (J:ℝ) 6438 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=1310) (step:=32) (height:=3243) (J₀:=12976) (Y:=6438)
    (rows:=25) (cols:=121) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 1310 i=1304+8*idx.val := by
        change endScore 1310 i=1304+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 1310 i-1304)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 1310 i)=TerminalAlignedH3243.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH3243.table_sound (a:=12972) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H3243
