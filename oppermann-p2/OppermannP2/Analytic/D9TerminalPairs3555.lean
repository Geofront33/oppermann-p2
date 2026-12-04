import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH3555
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H3555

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
  if hi : (q-1432)/8<17 then TerminalAlignedH3555.rows ⟨(q-1432)/8,hi⟩ else (0,0)

private def lowerTails : Fin 17 → ℕ := ![
  packedLowerTail% HighQuarterStride1432From664.output, 2990,
  packedLowerTail% HighD3RefundPilot.output, 2990,
  packedLowerTail% TerminalStride1504.row8, 2990,
  packedLowerTail% TerminalStride1504.row16, 2990,
  packedLowerTail% TerminalStride1504.row24, 2990,
  packedLowerTail% TerminalStride1504.row32, 2990,
  packedLowerTail% TerminalStride1504.row40, 2990,
  packedLowerTail% TerminalStride1504.row48, 2990,
  packedLowerTail% TerminalStride1504.row56, 2990,
  packedLowerTail% TerminalStride1504.output, 2990,
  packedLowerTail% TerminalStride1560.row8, 2990,
  packedLowerTail% TerminalStride1560.row16, 2990,
  packedLowerTail% TerminalStride1560.row24, 2990,
  packedLowerTail% TerminalStride1560.row32, 2990,
  packedLowerTail% TerminalStride1560.row40, 2990,
  packedLowerTail% TerminalStride1560.row48, 2990,
  packedLowerTail% TerminalStride1560.output, 2990]

private theorem tails_checked (i : Fin 17) :
    drop (lane (TerminalAlignedH3555.rows i) false) 2990 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-1432)/8<17 then lowerTails ⟨(q-1432)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 2990 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-2990)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1436 256 3555 14224 7062 16 17 =
      D9Terminal.credit creditRead 1436 256 3555 14224 7062 16 17 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 1436 256 i j
  have room : 2990 ≤ (b.address (offset 3555)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 17).map fun j =>
  if knownBox 1436 256 3555 14224 7062 (i,j) then
    let b := gridBox 1436 256 i j
    b.credit (creditRead b.leftEnd) (offset 3555) 1436 14224 7062
  else 0).sum

private theorem checked0 : rowCredit 0=4152827019 := by decide +kernel
private theorem checked1 : rowCredit 1=7873598075 := by decide +kernel
private theorem checked2 : rowCredit 2=7402719752 := by decide +kernel
private theorem checked3 : rowCredit 3=6958183100 := by decide +kernel
private theorem checked4 : rowCredit 4=6574366337 := by decide +kernel
private theorem checked5 : rowCredit 5=6195596981 := by decide +kernel
private theorem checked6 : rowCredit 6=5821713047 := by decide +kernel
private theorem checked7 : rowCredit 7=5452555128 := by decide +kernel
private theorem checked8 : rowCredit 8=5087966219 := by decide +kernel
private theorem checked9 : rowCredit 9=4727791478 := by decide +kernel
private theorem checked10 : rowCredit 10=4371878160 := by decide +kernel
private theorem checked11 : rowCredit 11=4040578804 := by decide +kernel
private theorem checked12 : rowCredit 12=3767504116 := by decide +kernel
private theorem checked13 : rowCredit 13=3497793798 := by decide +kernel
private theorem checked14 : rowCredit 14=3231335840 := by decide +kernel
private theorem checked15 : rowCredit 15=2968019741 := by decide +kernel

private def rowQuotes : Fin 16 → ℕ := ![4152827019, 7873598075, 7402719752, 6958183100, 6574366337, 6195596981, 5821713047, 5452555128, 5087966219, 4727791478, 4371878160, 4040578804, 3767504116, 3497793798, 3231335840, 2968019741]

private theorem row_eq (i : Fin 16) : rowCredit i.val=rowQuotes i := by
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

private def rowQuote (i : ℕ) : ℕ :=
  if hi : i<16 then rowQuotes ⟨i,hi⟩ else 0

private theorem credit_exact :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1436 256 3555 14224 7062 16 17 = 82124427595 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 16) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^14220 ≤ ((n+1)^2-1)^4)
    (cap : 14224≤ J) : (82124427595:ℝ)*7062*halfTableVolume n 1436 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 1436),halfTent n A m*refund (J:ℝ) 7062 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=1436) (step:=256) (height:=3555) (J₀:=14224) (Y:=7062)
    (rows:=16) (cols:=17) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 17 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 1436 i=1432+8*idx.val := by
        change endScore 1436 i=1432+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 1436 i-1432)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 1436 i)=TerminalAlignedH3555.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH3555.table_sound (a:=14220) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H3555
