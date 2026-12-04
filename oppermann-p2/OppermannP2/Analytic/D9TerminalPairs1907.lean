import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH1907
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H1907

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
  if hi : (q-768)/8<26 then TerminalAlignedH1907.rows ⟨(q-768)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride792From664.row40, 4958,
  packedLowerTail% HighQuarterStride792From664.row48, 4958,
  packedLowerTail% HighQuarterStride792From664.row56, 4958,
  packedLowerTail% HighQuarterStride792From664.output, 4958,
  packedLowerTail% HighQuarterStride856From664.row8, 4958,
  packedLowerTail% HighQuarterStride856From664.row16, 4958,
  packedLowerTail% HighQuarterStride856From664.row24, 4958,
  packedLowerTail% HighQuarterStride856From664.row32, 4958,
  packedLowerTail% HighQuarterStride856From664.row40, 4958,
  packedLowerTail% HighQuarterStride856From664.row48, 4958,
  packedLowerTail% HighQuarterStride856From664.row56, 4958,
  packedLowerTail% HighQuarterStride856From664.output, 4958,
  packedLowerTail% HighQuarterStride920From664.row8, 4958,
  packedLowerTail% HighQuarterStride920From664.row16, 4958,
  packedLowerTail% HighQuarterStride920From664.row24, 4958,
  packedLowerTail% HighQuarterStride920From664.row32, 4958,
  packedLowerTail% HighQuarterStride920From664.row40, 4958,
  packedLowerTail% HighQuarterStride920From664.row48, 4958,
  packedLowerTail% HighQuarterStride920From664.row56, 4958,
  packedLowerTail% HighQuarterStride920From664.output, 4958,
  packedLowerTail% HighQuarterStride984From664.row8, 4958,
  packedLowerTail% HighQuarterStride984From664.row16, 4958,
  packedLowerTail% HighQuarterStride984From664.row24, 4958,
  packedLowerTail% HighQuarterStride984From664.row32, 4958,
  packedLowerTail% HighQuarterStride984From664.row40, 4958,
  packedLowerTail% HighQuarterStride984From664.row48, 4958]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH1907.rows i) false) 4958 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-768)/8<26 then lowerTails ⟨(q-768)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 4958 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-4958)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 770 32 1907 7632 3766 25 71 =
      D9Terminal.credit creditRead 770 32 1907 7632 3766 25 71 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 770 32 i j
  have room : 4958 ≤ (b.address (offset 1907)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 71).map fun j =>
  if knownBox 770 32 1907 7632 3766 (i,j) then
    let b := gridBox 770 32 i j
    b.credit (creditRead b.leftEnd) (offset 1907) 770 7632 3766
  else 0).sum

private theorem checked0 : rowCredit 0=13129005194 := by decide +kernel
private theorem checked1 : rowCredit 1=15916109124 := by decide +kernel
private theorem checked2 : rowCredit 2=14345471382 := by decide +kernel
private theorem checked3 : rowCredit 3=12870949142 := by decide +kernel
private theorem checked4 : rowCredit 4=11489527054 := by decide +kernel
private theorem checked5 : rowCredit 5=10198357152 := by decide +kernel
private theorem checked6 : rowCredit 6=8994762086 := by decide +kernel
private theorem checked7 : rowCredit 7=7876221215 := by decide +kernel
private theorem checked8 : rowCredit 8=6840361684 := by decide +kernel
private theorem checked9 : rowCredit 9=5884958477 := by decide +kernel
private theorem checked10 : rowCredit 10=5007923509 := by decide +kernel
private theorem checked11 : rowCredit 11=4207302277 := by decide +kernel
private theorem checked12 : rowCredit 12=3481268765 := by decide +kernel
private theorem checked13 : rowCredit 13=2828120574 := by decide +kernel
private theorem checked14 : rowCredit 14=2246276062 := by decide +kernel
private theorem checked15 : rowCredit 15=1734269744 := by decide +kernel
private theorem checked16 : rowCredit 16=1290749599 := by decide +kernel
private theorem checked17 : rowCredit 17=914474739 := by decide +kernel
private theorem checked18 : rowCredit 18=604312704 := by decide +kernel
private theorem checked19 : rowCredit 19=359237856 := by decide +kernel
private theorem checked20 : rowCredit 20=178330046 := by decide +kernel
private theorem checked21 : rowCredit 21=60773497 := by decide +kernel
private theorem checked22 : rowCredit 22=5856426 := by decide +kernel
private theorem checked23 : rowCredit 23=0 := by decide +kernel
private theorem checked24 : rowCredit 24=0 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![13129005194, 15916109124, 14345471382, 12870949142, 11489527054, 10198357152, 8994762086, 7876221215, 6840361684, 5884958477, 5007923509, 4207302277, 3481268765, 2828120574, 2246276062, 1734269744, 1290749599, 914474739, 604312704, 359237856, 178330046, 60773497, 5856426, 0, 0]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 770 32 1907 7632 3766 25 71 = 130464618308 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^7628 ≤ ((n+1)^2-1)^4)
    (cap : 7632≤ J) : (130464618308:ℝ)*3766*halfTableVolume n 770 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 770),halfTent n A m*refund (J:ℝ) 3766 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=770) (step:=32) (height:=1907) (J₀:=7632) (Y:=3766)
    (rows:=25) (cols:=71) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 770 i=768+8*idx.val := by
        change endScore 770 i=768+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 770 i-768)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 770 i)=TerminalAlignedH1907.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH1907.table_sound (a:=7628) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H1907
