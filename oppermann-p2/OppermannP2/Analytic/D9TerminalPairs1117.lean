import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH1117
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H1117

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
  if hi : (q-440)/8<31 then TerminalAlignedH1117.rows ⟨(q-440)/8,hi⟩ else (0,0)

private def lowerTails : Fin 31 → ℕ := ![
  packedLowerTail% MiddleQuarter408.row32, 5882,
  packedLowerTail% MiddleQuarter408.row40, 5882,
  packedLowerTail% MiddleQuarter408.row48, 5882,
  packedLowerTail% MiddleQuarter408.row56, 5882,
  packedLowerTail% MiddleQuarter472.Seed.output, 5882,
  packedLowerTail% MiddleQuarter472.row8, 5882,
  packedLowerTail% MiddleQuarter472.row16, 5882,
  packedLowerTail% MiddleQuarter472.row24, 5882,
  packedLowerTail% MiddleQuarter472.row32, 5882,
  packedLowerTail% MiddleQuarter472.row40, 5882,
  packedLowerTail% MiddleQuarter472.row48, 5882,
  packedLowerTail% MiddleQuarter472.row56, 5882,
  packedLowerTail% MiddleQuarter536.Seed.output, 5882,
  packedLowerTail% MiddleQuarter536.row8, 5882,
  packedLowerTail% MiddleQuarter536.row16, 5882,
  packedLowerTail% MiddleQuarter536.row24, 5882,
  packedLowerTail% MiddleQuarter536.row32, 5882,
  packedLowerTail% MiddleQuarter536.row40, 5882,
  packedLowerTail% MiddleQuarter536.row48, 5882,
  packedLowerTail% MiddleQuarter536.row56, 5882,
  packedLowerTail% MiddleQuarter600.Seed.output, 5882,
  packedLowerTail% MiddleQuarter600.row8, 5882,
  packedLowerTail% MiddleQuarter600.row16, 5882,
  packedLowerTail% MiddleQuarter600.row24, 5882,
  packedLowerTail% MiddleQuarter600.row32, 5882,
  packedLowerTail% MiddleQuarter600.row40, 5882,
  packedLowerTail% MiddleQuarter600.row48, 5882,
  packedLowerTail% MiddleQuarter600.row56, 5882,
  packedLowerTail% HighQuarterSeed664.output, 5882,
  packedLowerTail% HighQuarterStride728From664.row8, 5882,
  packedLowerTail% HighQuarterStride728From664.row16, 5882]

private theorem tails_checked (i : Fin 31) :
    drop (lane (TerminalAlignedH1117.rows i) false) 5882 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-440)/8<31 then lowerTails ⟨(q-440)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 5882 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-5882)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 447 8 1117 4472 2182 30 169 =
      D9Terminal.credit creditRead 447 8 1117 4472 2182 30 169 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 447 8 i j
  have room : 5882 ≤ (b.address (offset 1117)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 169).map fun j =>
  if knownBox 447 8 1117 4472 2182 (i,j) then
    let b := gridBox 447 8 i j
    b.credit (creditRead b.leftEnd) (offset 1117) 447 4472 2182
  else 0).sum

private theorem checked0 : rowCredit 0=4511390550 := by decide +kernel
private theorem checked1 : rowCredit 1=31606758116 := by decide +kernel
private theorem checked2 : rowCredit 2=26692035566 := by decide +kernel
private theorem checked3 : rowCredit 3=22266936359 := by decide +kernel
private theorem checked4 : rowCredit 4=18305377676 := by decide +kernel
private theorem checked5 : rowCredit 5=14783862916 := by decide +kernel
private theorem checked6 : rowCredit 6=11681135011 := by decide +kernel
private theorem checked7 : rowCredit 7=8978055086 := by decide +kernel
private theorem checked8 : rowCredit 8=6657507678 := by decide +kernel
private theorem checked9 : rowCredit 9=4704211187 := by decide +kernel
private theorem checked10 : rowCredit 10=3104635724 := by decide +kernel
private theorem checked11 : rowCredit 11=1846930069 := by decide +kernel
private theorem checked12 : rowCredit 12=920827639 := by decide +kernel
private theorem checked13 : rowCredit 13=317610706 := by decide +kernel
private theorem checked14 : rowCredit 14=30065492 := by decide +kernel
private theorem checked15 : rowCredit 15=0 := by decide +kernel
private theorem checked16 : rowCredit 16=0 := by decide +kernel
private theorem checked17 : rowCredit 17=0 := by decide +kernel
private theorem checked18 : rowCredit 18=0 := by decide +kernel
private theorem checked19 : rowCredit 19=0 := by decide +kernel
private theorem checked20 : rowCredit 20=0 := by decide +kernel
private theorem checked21 : rowCredit 21=0 := by decide +kernel
private theorem checked22 : rowCredit 22=0 := by decide +kernel
private theorem checked23 : rowCredit 23=0 := by decide +kernel
private theorem checked24 : rowCredit 24=0 := by decide +kernel
private theorem checked25 : rowCredit 25=0 := by decide +kernel
private theorem checked26 : rowCredit 26=0 := by decide +kernel
private theorem checked27 : rowCredit 27=0 := by decide +kernel
private theorem checked28 : rowCredit 28=0 := by decide +kernel
private theorem checked29 : rowCredit 29=0 := by decide +kernel

private def rowQuotes : Fin 30 → ℕ := ![4511390550, 31606758116, 26692035566, 22266936359, 18305377676, 14783862916, 11681135011, 8978055086, 6657507678, 4704211187, 3104635724, 1846930069, 920827639, 317610706, 30065492, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem row_eq (i : Fin 30) : rowCredit i.val=rowQuotes i := by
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
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29

private def rowQuote (i : ℕ) : ℕ :=
  if hi : i<30 then rowQuotes ⟨i,hi⟩ else 0

private theorem credit_exact :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 447 8 1117 4472 2182 30 169 = 156407339775 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 30) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^4468 ≤ ((n+1)^2-1)^4)
    (cap : 4472≤ J) : (156407339775:ℝ)*2182*halfTableVolume n 447 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 447),halfTent n A m*refund (J:ℝ) 2182 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=447) (step:=8) (height:=1117) (J₀:=4472) (Y:=2182)
    (rows:=30) (cols:=169) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 31 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 447 i=440+8*idx.val := by
        change endScore 447 i=440+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 447 i-440)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 447 i)=TerminalAlignedH1117.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH1117.table_sound (a:=4468) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H1117
