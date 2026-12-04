import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH2036
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H2036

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
  if hi : (q-816)/8<26 then TerminalAlignedH2036.rows ⟨(q-816)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride856From664.row24, 4796,
  packedLowerTail% HighQuarterStride856From664.row32, 4796,
  packedLowerTail% HighQuarterStride856From664.row40, 4796,
  packedLowerTail% HighQuarterStride856From664.row48, 4796,
  packedLowerTail% HighQuarterStride856From664.row56, 4796,
  packedLowerTail% HighQuarterStride856From664.output, 4796,
  packedLowerTail% HighQuarterStride920From664.row8, 4796,
  packedLowerTail% HighQuarterStride920From664.row16, 4796,
  packedLowerTail% HighQuarterStride920From664.row24, 4796,
  packedLowerTail% HighQuarterStride920From664.row32, 4796,
  packedLowerTail% HighQuarterStride920From664.row40, 4796,
  packedLowerTail% HighQuarterStride920From664.row48, 4796,
  packedLowerTail% HighQuarterStride920From664.row56, 4796,
  packedLowerTail% HighQuarterStride920From664.output, 4796,
  packedLowerTail% HighQuarterStride984From664.row8, 4796,
  packedLowerTail% HighQuarterStride984From664.row16, 4796,
  packedLowerTail% HighQuarterStride984From664.row24, 4796,
  packedLowerTail% HighQuarterStride984From664.row32, 4796,
  packedLowerTail% HighQuarterStride984From664.row40, 4796,
  packedLowerTail% HighQuarterStride984From664.row48, 4796,
  packedLowerTail% HighQuarterStride984From664.row56, 4796,
  packedLowerTail% HighQuarterStride984From664.output, 4796,
  packedLowerTail% HighQuarterStride1048From664.row8, 4796,
  packedLowerTail% HighQuarterStride1048From664.row16, 4796,
  packedLowerTail% HighQuarterStride1048From664.row24, 4796,
  packedLowerTail% HighQuarterStride1048From664.row32, 4796]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH2036.rows i) false) 4796 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-816)/8<26 then lowerTails ⟨(q-816)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 4796 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-4796)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 823 32 2036 8148 4024 25 77 =
      D9Terminal.credit creditRead 823 32 2036 8148 4024 25 77 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 823 32 i j
  have room : 4796 ≤ (b.address (offset 2036)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 77).map fun j =>
  if knownBox 823 32 2036 8148 4024 (i,j) then
    let b := gridBox 823 32 i j
    b.credit (creditRead b.leftEnd) (offset 2036) 823 8148 4024
  else 0).sum

private theorem checked0 : rowCredit 0=2129290635 := by decide +kernel
private theorem checked1 : rowCredit 1=15777683650 := by decide +kernel
private theorem checked2 : rowCredit 2=14348645283 := by decide +kernel
private theorem checked3 : rowCredit 3=13000175609 := by decide +kernel
private theorem checked4 : rowCredit 4=11729860550 := by decide +kernel
private theorem checked5 : rowCredit 5=10535415862 := by decide +kernel
private theorem checked6 : rowCredit 6=9414681037 := by decide +kernel
private theorem checked7 : rowCredit 7=8365612393 := by decide +kernel
private theorem checked8 : rowCredit 8=7386281048 := by decide +kernel
private theorem checked9 : rowCredit 9=6474865468 := by decide +kernel
private theorem checked10 : rowCredit 10=5629647785 := by decide +kernel
private theorem checked11 : rowCredit 11=4849011347 := by decide +kernel
private theorem checked12 : rowCredit 12=4131435390 := by decide +kernel
private theorem checked13 : rowCredit 13=3475492097 := by decide +kernel
private theorem checked14 : rowCredit 14=2879844472 := by decide +kernel
private theorem checked15 : rowCredit 15=2343242264 := by decide +kernel
private theorem checked16 : rowCredit 16=1864520682 := by decide +kernel
private theorem checked17 : rowCredit 17=1442597272 := by decide +kernel
private theorem checked18 : rowCredit 18=1076470591 := by decide +kernel
private theorem checked19 : rowCredit 19=765218351 := by decide +kernel
private theorem checked20 : rowCredit 20=507995868 := by decide +kernel
private theorem checked21 : rowCredit 21=304035149 := by decide +kernel
private theorem checked22 : rowCredit 22=152643903 := by decide +kernel
private theorem checked23 : rowCredit 23=53204940 := by decide +kernel
private theorem checked24 : rowCredit 24=5175924 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![2129290635, 15777683650, 14348645283, 13000175609, 11729860550, 10535415862, 9414681037, 8365612393, 7386281048, 6474865468, 5629647785, 4849011347, 4131435390, 3475492097, 2879844472, 2343242264, 1864520682, 1442597272, 1076470591, 765218351, 507995868, 304035149, 152643903, 53204940, 5175924]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 823 32 2036 8148 4024 25 77 = 128643047570 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^8144 ≤ ((n+1)^2-1)^4)
    (cap : 8148≤ J) : (128643047570:ℝ)*4024*halfTableVolume n 823 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 823),halfTent n A m*refund (J:ℝ) 4024 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=823) (step:=32) (height:=2036) (J₀:=8148) (Y:=4024)
    (rows:=25) (cols:=77) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 823 i=816+8*idx.val := by
        change endScore 823 i=816+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 823 i-816)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 823 i)=TerminalAlignedH2036.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH2036.table_sound (a:=8144) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H2036
