import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH1094
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H1094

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
  if hi : (q-432)/8<31 then TerminalAlignedH1094.rows ⟨(q-432)/8,hi⟩ else (0,0)

private def lowerTails : Fin 31 → ℕ := ![
  packedLowerTail% MiddleQuarter408.row24, 5912,
  packedLowerTail% MiddleQuarter408.row32, 5912,
  packedLowerTail% MiddleQuarter408.row40, 5912,
  packedLowerTail% MiddleQuarter408.row48, 5912,
  packedLowerTail% MiddleQuarter408.row56, 5912,
  packedLowerTail% MiddleQuarter472.Seed.output, 5912,
  packedLowerTail% MiddleQuarter472.row8, 5912,
  packedLowerTail% MiddleQuarter472.row16, 5912,
  packedLowerTail% MiddleQuarter472.row24, 5912,
  packedLowerTail% MiddleQuarter472.row32, 5912,
  packedLowerTail% MiddleQuarter472.row40, 5912,
  packedLowerTail% MiddleQuarter472.row48, 5912,
  packedLowerTail% MiddleQuarter472.row56, 5912,
  packedLowerTail% MiddleQuarter536.Seed.output, 5912,
  packedLowerTail% MiddleQuarter536.row8, 5912,
  packedLowerTail% MiddleQuarter536.row16, 5912,
  packedLowerTail% MiddleQuarter536.row24, 5912,
  packedLowerTail% MiddleQuarter536.row32, 5912,
  packedLowerTail% MiddleQuarter536.row40, 5912,
  packedLowerTail% MiddleQuarter536.row48, 5912,
  packedLowerTail% MiddleQuarter536.row56, 5912,
  packedLowerTail% MiddleQuarter600.Seed.output, 5912,
  packedLowerTail% MiddleQuarter600.row8, 5912,
  packedLowerTail% MiddleQuarter600.row16, 5912,
  packedLowerTail% MiddleQuarter600.row24, 5912,
  packedLowerTail% MiddleQuarter600.row32, 5912,
  packedLowerTail% MiddleQuarter600.row40, 5912,
  packedLowerTail% MiddleQuarter600.row48, 5912,
  packedLowerTail% MiddleQuarter600.row56, 5912,
  packedLowerTail% HighQuarterSeed664.output, 5912,
  packedLowerTail% HighQuarterStride728From664.row8, 5912]

private theorem tails_checked (i : Fin 31) :
    drop (lane (TerminalAlignedH1094.rows i) false) 5912 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-432)/8<31 then lowerTails ⟨(q-432)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 5912 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-5912)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 438 8 1094 4380 2138 30 165 =
      D9Terminal.credit creditRead 438 8 1094 4380 2138 30 165 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 438 8 i j
  have room : 5912 ≤ (b.address (offset 1094)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 165).map fun j =>
  if knownBox 438 8 1094 4380 2138 (i,j) then
    let b := gridBox 438 8 i j
    b.credit (creditRead b.leftEnd) (offset 1094) 438 4380 2138
  else 0).sum

private theorem checked0 : rowCredit 0=9028181392 := by decide +kernel
private theorem checked1 : rowCredit 1=31374510780 := by decide +kernel
private theorem checked2 : rowCredit 2=26348202116 := by decide +kernel
private theorem checked3 : rowCredit 3=21837053462 := by decide +kernel
private theorem checked4 : rowCredit 4=17813362215 := by decide +kernel
private theorem checked5 : rowCredit 5=14252088704 := by decide +kernel
private theorem checked6 : rowCredit 6=11130770486 := by decide +kernel
private theorem checked7 : rowCredit 7=8429272427 := by decide +kernel
private theorem checked8 : rowCredit 8=6129540837 := by decide +kernel
private theorem checked9 : rowCredit 9=4215539785 := by decide +kernel
private theorem checked10 : rowCredit 10=2673172562 := by decide +kernel
private theorem checked11 : rowCredit 11=1490160083 := by decide +kernel
private theorem checked12 : rowCredit 12=655975070 := by decide +kernel
private theorem checked13 : rowCredit 13=161776233 := by decide +kernel
private theorem checked14 : rowCredit 14=0 := by decide +kernel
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

private def rowQuotes : Fin 30 → ℕ := ![9028181392, 31374510780, 26348202116, 21837053462, 17813362215, 14252088704, 11130770486, 8429272427, 6129540837, 4215539785, 2673172562, 1490160083, 655975070, 161776233, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 438 8 1094 4380 2138 30 165 = 155539606152 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 30) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^4376 ≤ ((n+1)^2-1)^4)
    (cap : 4380≤ J) : (155539606152:ℝ)*2138*halfTableVolume n 438 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 438),halfTent n A m*refund (J:ℝ) 2138 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=438) (step:=8) (height:=1094) (J₀:=4380) (Y:=2138)
    (rows:=30) (cols:=165) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 31 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 438 i=432+8*idx.val := by
        change endScore 438 i=432+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 438 i-432)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 438 i)=TerminalAlignedH1094.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH1094.table_sound (a:=4376) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H1094
