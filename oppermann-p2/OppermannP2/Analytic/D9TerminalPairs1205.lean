import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH1205
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H1205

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
  if hi : (q-520)/8<35 then TerminalAlignedH1205.rows ⟨(q-520)/8,hi⟩ else (0,0)

private def lowerTails : Fin 35 → ℕ := ![
  packedLowerTail% MiddleQuarter472.row48, 5866,
  packedLowerTail% MiddleQuarter472.row56, 5866,
  packedLowerTail% MiddleQuarter536.Seed.output, 5866,
  packedLowerTail% MiddleQuarter536.row8, 5866,
  packedLowerTail% MiddleQuarter536.row16, 5866,
  packedLowerTail% MiddleQuarter536.row24, 5866,
  packedLowerTail% MiddleQuarter536.row32, 5866,
  packedLowerTail% MiddleQuarter536.row40, 5866,
  packedLowerTail% MiddleQuarter536.row48, 5866,
  packedLowerTail% MiddleQuarter536.row56, 5866,
  packedLowerTail% MiddleQuarter600.Seed.output, 5866,
  packedLowerTail% MiddleQuarter600.row8, 5866,
  packedLowerTail% MiddleQuarter600.row16, 5866,
  packedLowerTail% MiddleQuarter600.row24, 5866,
  packedLowerTail% MiddleQuarter600.row32, 5866,
  packedLowerTail% MiddleQuarter600.row40, 5866,
  packedLowerTail% MiddleQuarter600.row48, 5866,
  packedLowerTail% MiddleQuarter600.row56, 5866,
  packedLowerTail% HighQuarterSeed664.output, 5866,
  packedLowerTail% HighQuarterStride728From664.row8, 5866,
  packedLowerTail% HighQuarterStride728From664.row16, 5866,
  packedLowerTail% HighQuarterStride728From664.row24, 5866,
  packedLowerTail% HighQuarterStride728From664.row32, 5866,
  packedLowerTail% HighQuarterStride728From664.row40, 5866,
  packedLowerTail% HighQuarterStride728From664.row48, 5866,
  packedLowerTail% HighQuarterStride728From664.row56, 5866,
  packedLowerTail% HighQuarterStride728From664.output, 5866,
  packedLowerTail% HighQuarterStride792From664.row8, 5866,
  packedLowerTail% HighQuarterStride792From664.row16, 5866,
  packedLowerTail% HighQuarterStride792From664.row24, 5866,
  packedLowerTail% HighQuarterStride792From664.row32, 5866,
  packedLowerTail% HighQuarterStride792From664.row40, 5866,
  packedLowerTail% HighQuarterStride792From664.row48, 5866,
  packedLowerTail% HighQuarterStride792From664.row56, 5866,
  packedLowerTail% HighQuarterStride792From664.output, 5866]

private theorem tails_checked (i : Fin 35) :
    drop (lane (TerminalAlignedH1205.rows i) false) 5866 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-520)/8<35 then lowerTails ⟨(q-520)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 5866 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-5866)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 526 12 1205 4824 2344 34 114 =
      D9Terminal.credit creditRead 526 12 1205 4824 2344 34 114 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 526 12 i j
  have room : 5866 ≤ (b.address (offset 1205)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 114).map fun j =>
  if knownBox 526 12 1205 4824 2344 (i,j) then
    let b := gridBox 526 12 i j
    b.credit (creditRead b.leftEnd) (offset 1205) 526 4824 2344
  else 0).sum

private theorem checked0 : rowCredit 0=3464383350 := by decide +kernel
private theorem checked1 : rowCredit 1=11376841633 := by decide +kernel
private theorem checked2 : rowCredit 2=8866978164 := by decide +kernel
private theorem checked3 : rowCredit 3=6695704285 := by decide +kernel
private theorem checked4 : rowCredit 4=4843912891 := by decide +kernel
private theorem checked5 : rowCredit 5=3305505826 := by decide +kernel
private theorem checked6 : rowCredit 6=2072945746 := by decide +kernel
private theorem checked7 : rowCredit 7=1130535041 := by decide +kernel
private theorem checked8 : rowCredit 8=475562696 := by decide +kernel
private theorem checked9 : rowCredit 9=104759417 := by decide +kernel
private theorem checked10 : rowCredit 10=0 := by decide +kernel
private theorem checked11 : rowCredit 11=0 := by decide +kernel
private theorem checked12 : rowCredit 12=0 := by decide +kernel
private theorem checked13 : rowCredit 13=0 := by decide +kernel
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
private theorem checked30 : rowCredit 30=0 := by decide +kernel
private theorem checked31 : rowCredit 31=0 := by decide +kernel
private theorem checked32 : rowCredit 32=0 := by decide +kernel
private theorem checked33 : rowCredit 33=0 := by decide +kernel

private def rowQuotes : Fin 34 → ℕ := ![3464383350, 11376841633, 8866978164, 6695704285, 4843912891, 3305505826, 2072945746, 1130535041, 475562696, 104759417, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem row_eq (i : Fin 34) : rowCredit i.val=rowQuotes i := by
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
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33

private def rowQuote (i : ℕ) : ℕ :=
  if hi : i<34 then rowQuotes ⟨i,hi⟩ else 0

private theorem credit_exact :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 526 12 1205 4824 2344 34 114 = 42337129049 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 34) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^4820 ≤ ((n+1)^2-1)^4)
    (cap : 4824≤ J) : (42337129049:ℝ)*2344*halfTableVolume n 526 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 526),halfTent n A m*refund (J:ℝ) 2344 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=526) (step:=12) (height:=1205) (J₀:=4824) (Y:=2344)
    (rows:=34) (cols:=114) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 35 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 526 i=520+8*idx.val := by
        change endScore 526 i=520+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 526 i-520)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 526 i)=TerminalAlignedH1205.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH1205.table_sound (a:=4820) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H1205
