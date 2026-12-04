import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH1794
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H1794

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
  if hi : (q-712)/8<31 then TerminalAlignedH1794.rows ⟨(q-712)/8,hi⟩ else (0,0)

private def lowerTails : Fin 31 → ℕ := ![
  packedLowerTail% HighQuarterStride728From664.row48, 5072,
  packedLowerTail% HighQuarterStride728From664.row56, 5072,
  packedLowerTail% HighQuarterStride728From664.output, 5072,
  packedLowerTail% HighQuarterStride792From664.row8, 5072,
  packedLowerTail% HighQuarterStride792From664.row16, 5072,
  packedLowerTail% HighQuarterStride792From664.row24, 5072,
  packedLowerTail% HighQuarterStride792From664.row32, 5072,
  packedLowerTail% HighQuarterStride792From664.row40, 5072,
  packedLowerTail% HighQuarterStride792From664.row48, 5072,
  packedLowerTail% HighQuarterStride792From664.row56, 5072,
  packedLowerTail% HighQuarterStride792From664.output, 5072,
  packedLowerTail% HighQuarterStride856From664.row8, 5072,
  packedLowerTail% HighQuarterStride856From664.row16, 5072,
  packedLowerTail% HighQuarterStride856From664.row24, 5072,
  packedLowerTail% HighQuarterStride856From664.row32, 5072,
  packedLowerTail% HighQuarterStride856From664.row40, 5072,
  packedLowerTail% HighQuarterStride856From664.row48, 5072,
  packedLowerTail% HighQuarterStride856From664.row56, 5072,
  packedLowerTail% HighQuarterStride856From664.output, 5072,
  packedLowerTail% HighQuarterStride920From664.row8, 5072,
  packedLowerTail% HighQuarterStride920From664.row16, 5072,
  packedLowerTail% HighQuarterStride920From664.row24, 5072,
  packedLowerTail% HighQuarterStride920From664.row32, 5072,
  packedLowerTail% HighQuarterStride920From664.row40, 5072,
  packedLowerTail% HighQuarterStride920From664.row48, 5072,
  packedLowerTail% HighQuarterStride920From664.row56, 5072,
  packedLowerTail% HighQuarterStride920From664.output, 5072,
  packedLowerTail% HighQuarterStride984From664.row8, 5072,
  packedLowerTail% HighQuarterStride984From664.row16, 5072,
  packedLowerTail% HighQuarterStride984From664.row24, 5072,
  packedLowerTail% HighQuarterStride984From664.row32, 5072]

private theorem tails_checked (i : Fin 31) :
    drop (lane (TerminalAlignedH1794.rows i) false) 5072 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-712)/8<31 then lowerTails ⟨(q-712)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 5072 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-5072)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 716 16 1794 7180 3512 30 135 =
      D9Terminal.credit creditRead 716 16 1794 7180 3512 30 135 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 716 16 i j
  have room : 5072 ≤ (b.address (offset 1794)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 135).map fun j =>
  if knownBox 716 16 1794 7180 3512 (i,j) then
    let b := gridBox 716 16 i j
    b.credit (creditRead b.leftEnd) (offset 1794) 716 7180 3512
  else 0).sum

private theorem checked0 : rowCredit 0=10851331323 := by decide +kernel
private theorem checked1 : rowCredit 1=19824929144 := by decide +kernel
private theorem checked2 : rowCredit 2=17869056890 := by decide +kernel
private theorem checked3 : rowCredit 3=16034794662 := by decide +kernel
private theorem checked4 : rowCredit 4=14317955433 := by decide +kernel
private theorem checked5 : rowCredit 5=12714601766 := by decide +kernel
private theorem checked6 : rowCredit 6=11221041567 := by decide +kernel
private theorem checked7 : rowCredit 7=9833803005 := by decide +kernel
private theorem checked8 : rowCredit 8=8549635673 := by decide +kernel
private theorem checked9 : rowCredit 9=7365490765 := by decide +kernel
private theorem checked10 : rowCredit 10=6278518020 := by decide +kernel
private theorem checked11 : rowCredit 11=5286056253 := by decide +kernel
private theorem checked12 : rowCredit 12=4385622009 := by decide +kernel
private theorem checked13 : rowCredit 13=3574908055 := by decide +kernel
private theorem checked14 : rowCredit 14=2851773960 := by decide +kernel
private theorem checked15 : rowCredit 15=2214240124 := by decide +kernel
private theorem checked16 : rowCredit 16=1660485311 := by decide +kernel
private theorem checked17 : rowCredit 17=1188840511 := by decide +kernel
private theorem checked18 : rowCredit 18=797786137 := by decide +kernel
private theorem checked19 : rowCredit 19=485948973 := by decide +kernel
private theorem checked20 : rowCredit 20=252099821 := by decide +kernel
private theorem checked21 : rowCredit 21=95152036 := by decide +kernel
private theorem checked22 : rowCredit 22=14160380 := by decide +kernel
private theorem checked23 : rowCredit 23=0 := by decide +kernel
private theorem checked24 : rowCredit 24=0 := by decide +kernel
private theorem checked25 : rowCredit 25=0 := by decide +kernel
private theorem checked26 : rowCredit 26=0 := by decide +kernel
private theorem checked27 : rowCredit 27=0 := by decide +kernel
private theorem checked28 : rowCredit 28=0 := by decide +kernel
private theorem checked29 : rowCredit 29=0 := by decide +kernel

private def rowQuotes : Fin 30 → ℕ := ![10851331323, 19824929144, 17869056890, 16034794662, 14317955433, 12714601766, 11221041567, 9833803005, 8549635673, 7365490765, 6278518020, 5286056253, 4385622009, 3574908055, 2851773960, 2214240124, 1660485311, 1188840511, 797786137, 485948973, 252099821, 95152036, 14160380, 0, 0, 0, 0, 0, 0, 0]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 716 16 1794 7180 3512 30 135 = 157668231818 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 30) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^7176 ≤ ((n+1)^2-1)^4)
    (cap : 7180≤ J) : (157668231818:ℝ)*3512*halfTableVolume n 716 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 716),halfTent n A m*refund (J:ℝ) 3512 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=716) (step:=16) (height:=1794) (J₀:=7180) (Y:=3512)
    (rows:=30) (cols:=135) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 31 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 716 i=712+8*idx.val := by
        change endScore 716 i=712+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 716 i-712)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 716 i)=TerminalAlignedH1794.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH1794.table_sound (a:=7176) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H1794
