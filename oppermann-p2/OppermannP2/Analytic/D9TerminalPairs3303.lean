import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH3303
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H3303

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
  if hi : (q-1328)/8<26 then TerminalAlignedH3303.rows ⟨(q-1328)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride1368From664.row24, 3286,
  packedLowerTail% HighQuarterStride1368From664.row32, 3286,
  packedLowerTail% HighQuarterStride1368From664.row40, 3286,
  packedLowerTail% HighQuarterStride1368From664.row48, 3286,
  packedLowerTail% HighQuarterStride1368From664.row56, 3286,
  packedLowerTail% HighQuarterStride1368From664.output, 3286,
  packedLowerTail% HighQuarterStride1432From664.row8, 3286,
  packedLowerTail% HighQuarterStride1432From664.row16, 3286,
  packedLowerTail% HighQuarterStride1432From664.row24, 3286,
  packedLowerTail% HighQuarterStride1432From664.row32, 3286,
  packedLowerTail% HighQuarterStride1432From664.row40, 3286,
  packedLowerTail% HighQuarterStride1432From664.row48, 3286,
  packedLowerTail% HighQuarterStride1432From664.row56, 3286,
  packedLowerTail% HighQuarterStride1432From664.output, 3286,
  packedLowerTail% HighD3RefundPilot.output, 3286,
  packedLowerTail% TerminalStride1504.row8, 3286,
  packedLowerTail% TerminalStride1504.row16, 3286,
  packedLowerTail% TerminalStride1504.row24, 3286,
  packedLowerTail% TerminalStride1504.row32, 3286,
  packedLowerTail% TerminalStride1504.row40, 3286,
  packedLowerTail% TerminalStride1504.row48, 3286,
  packedLowerTail% TerminalStride1504.row56, 3286,
  packedLowerTail% TerminalStride1504.output, 3286,
  packedLowerTail% TerminalStride1560.row8, 3286,
  packedLowerTail% TerminalStride1560.row16, 3286,
  packedLowerTail% TerminalStride1560.row24, 3286]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH3303.rows i) false) 3286 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-1328)/8<26 then lowerTails ⟨(q-1328)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 3286 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-3286)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1334 32 3303 13216 6558 25 124 =
      D9Terminal.credit creditRead 1334 32 3303 13216 6558 25 124 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 1334 32 i j
  have room : 3286 ≤ (b.address (offset 3303)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 124).map fun j =>
  if knownBox 1334 32 3303 13216 6558 (i,j) then
    let b := gridBox 1334 32 i j
    b.credit (creditRead b.leftEnd) (offset 3303) 1334 13216 6558
  else 0).sum

private theorem checked0 : rowCredit 0=2603456122 := by decide +kernel
private theorem checked1 : rowCredit 1=9923124454 := by decide +kernel
private theorem checked2 : rowCredit 2=9369933905 := by decide +kernel
private theorem checked3 : rowCredit 3=8835815460 := by decide +kernel
private theorem checked4 : rowCredit 4=8320407090 := by decide +kernel
private theorem checked5 : rowCredit 5=7823358830 := by decide +kernel
private theorem checked6 : rowCredit 6=7344332157 := by decide +kernel
private theorem checked7 : rowCredit 7=6882999944 := by decide +kernel
private theorem checked8 : rowCredit 8=6439046078 := by decide +kernel
private theorem checked9 : rowCredit 9=6012165004 := by decide +kernel
private theorem checked10 : rowCredit 10=5602061634 := by decide +kernel
private theorem checked11 : rowCredit 11=5208450970 := by decide +kernel
private theorem checked12 : rowCredit 12=4831057843 := by decide +kernel
private theorem checked13 : rowCredit 13=4469616742 := by decide +kernel
private theorem checked14 : rowCredit 14=4123871390 := by decide +kernel
private theorem checked15 : rowCredit 15=3793574755 := by decide +kernel
private theorem checked16 : rowCredit 16=3478488694 := by decide +kernel
private theorem checked17 : rowCredit 17=3178383700 := by decide +kernel
private theorem checked18 : rowCredit 18=2893038864 := by decide +kernel
private theorem checked19 : rowCredit 19=2622241562 := by decide +kernel
private theorem checked20 : rowCredit 20=2365787328 := by decide +kernel
private theorem checked21 : rowCredit 21=2123479692 := by decide +kernel
private theorem checked22 : rowCredit 22=1895129995 := by decide +kernel
private theorem checked23 : rowCredit 23=1680557291 := by decide +kernel
private theorem checked24 : rowCredit 24=1479588175 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![2603456122, 9923124454, 9369933905, 8835815460, 8320407090, 7823358830, 7344332157, 6882999944, 6439046078, 6012165004, 5602061634, 5208450970, 4831057843, 4469616742, 4123871390, 3793574755, 3478488694, 3178383700, 2893038864, 2622241562, 2365787328, 2123479692, 1895129995, 1680557291, 1479588175]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1334 32 3303 13216 6558 25 124 = 123299967679 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^13212 ≤ ((n+1)^2-1)^4)
    (cap : 13216≤ J) : (123299967679:ℝ)*6558*halfTableVolume n 1334 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 1334),halfTent n A m*refund (J:ℝ) 6558 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=1334) (step:=32) (height:=3303) (J₀:=13216) (Y:=6558)
    (rows:=25) (cols:=124) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 1334 i=1328+8*idx.val := by
        change endScore 1334 i=1328+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 1334 i-1328)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 1334 i)=TerminalAlignedH3303.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH3303.table_sound (a:=13212) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H3303
