import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH1129
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H1129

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
  if hi : (q-448)/8<31 then TerminalAlignedH1129.rows ⟨(q-448)/8,hi⟩ else (0,0)

private def lowerTails : Fin 31 → ℕ := ![
  packedLowerTail% MiddleQuarter408.row40, 5874,
  packedLowerTail% MiddleQuarter408.row48, 5874,
  packedLowerTail% MiddleQuarter408.row56, 5874,
  packedLowerTail% MiddleQuarter472.Seed.output, 5874,
  packedLowerTail% MiddleQuarter472.row8, 5874,
  packedLowerTail% MiddleQuarter472.row16, 5874,
  packedLowerTail% MiddleQuarter472.row24, 5874,
  packedLowerTail% MiddleQuarter472.row32, 5874,
  packedLowerTail% MiddleQuarter472.row40, 5874,
  packedLowerTail% MiddleQuarter472.row48, 5874,
  packedLowerTail% MiddleQuarter472.row56, 5874,
  packedLowerTail% MiddleQuarter536.Seed.output, 5874,
  packedLowerTail% MiddleQuarter536.row8, 5874,
  packedLowerTail% MiddleQuarter536.row16, 5874,
  packedLowerTail% MiddleQuarter536.row24, 5874,
  packedLowerTail% MiddleQuarter536.row32, 5874,
  packedLowerTail% MiddleQuarter536.row40, 5874,
  packedLowerTail% MiddleQuarter536.row48, 5874,
  packedLowerTail% MiddleQuarter536.row56, 5874,
  packedLowerTail% MiddleQuarter600.Seed.output, 5874,
  packedLowerTail% MiddleQuarter600.row8, 5874,
  packedLowerTail% MiddleQuarter600.row16, 5874,
  packedLowerTail% MiddleQuarter600.row24, 5874,
  packedLowerTail% MiddleQuarter600.row32, 5874,
  packedLowerTail% MiddleQuarter600.row40, 5874,
  packedLowerTail% MiddleQuarter600.row48, 5874,
  packedLowerTail% MiddleQuarter600.row56, 5874,
  packedLowerTail% HighQuarterSeed664.output, 5874,
  packedLowerTail% HighQuarterStride728From664.row8, 5874,
  packedLowerTail% HighQuarterStride728From664.row16, 5874,
  packedLowerTail% HighQuarterStride728From664.row24, 5874]

private theorem tails_checked (i : Fin 31) :
    drop (lane (TerminalAlignedH1129.rows i) false) 5874 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-448)/8<31 then lowerTails ⟨(q-448)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 5874 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-5874)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 452 8 1129 4520 2206 30 170 =
      D9Terminal.credit creditRead 452 8 1129 4520 2206 30 170 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 452 8 i j
  have room : 5874 ≤ (b.address (offset 1129)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 170).map fun j =>
  if knownBox 452 8 1129 4520 2206 (i,j) then
    let b := gridBox 452 8 i j
    b.credit (creditRead b.leftEnd) (offset 1129) 452 4520 2206
  else 0).sum

private theorem checked0 : rowCredit 0=16958978908 := by decide +kernel
private theorem checked1 : rowCredit 1=29312519696 := by decide +kernel
private theorem checked2 : rowCredit 2=24689396366 := by decide +kernel
private theorem checked3 : rowCredit 3=20530556951 := by decide +kernel
private theorem checked4 : rowCredit 4=16812021798 := by decide +kernel
private theorem checked5 : rowCredit 5=13512038483 := by decide +kernel
private theorem checked6 : rowCredit 6=10610959781 := by decide +kernel
private theorem checked7 : rowCredit 7=8091153321 := by decide +kernel
private theorem checked8 : rowCredit 8=5936796706 := by decide +kernel
private theorem checked9 : rowCredit 9=4133792534 := by decide +kernel
private theorem checked10 : rowCredit 10=2669694259 := by decide +kernel
private theorem checked11 : rowCredit 11=1533598426 := by decide +kernel
private theorem checked12 : rowCredit 12=716106779 := by decide +kernel
private theorem checked13 : rowCredit 13=209267662 := by decide +kernel
private theorem checked14 : rowCredit 14=6554426 := by decide +kernel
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

private def rowQuotes : Fin 30 → ℕ := ![16958978908, 29312519696, 24689396366, 20530556951, 16812021798, 13512038483, 10610959781, 8091153321, 5936796706, 4133792534, 2669694259, 1533598426, 716106779, 209267662, 6554426, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 452 8 1129 4520 2206 30 170 = 155723436096 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 30) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^4516 ≤ ((n+1)^2-1)^4)
    (cap : 4520≤ J) : (155723436096:ℝ)*2206*halfTableVolume n 452 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 452),halfTent n A m*refund (J:ℝ) 2206 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=452) (step:=8) (height:=1129) (J₀:=4520) (Y:=2206)
    (rows:=30) (cols:=170) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 31 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 452 i=448+8*idx.val := by
        change endScore 452 i=448+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 452 i-448)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 452 i)=TerminalAlignedH1129.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH1129.table_sound (a:=4516) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H1129
