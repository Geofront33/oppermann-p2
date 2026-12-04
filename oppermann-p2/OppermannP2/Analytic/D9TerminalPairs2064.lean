import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH2064
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H2064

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
  if hi : (q-832)/8<26 then TerminalAlignedH2064.rows ⟨(q-832)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride856From664.row40, 4772,
  packedLowerTail% HighQuarterStride856From664.row48, 4772,
  packedLowerTail% HighQuarterStride856From664.row56, 4772,
  packedLowerTail% HighQuarterStride856From664.output, 4772,
  packedLowerTail% HighQuarterStride920From664.row8, 4772,
  packedLowerTail% HighQuarterStride920From664.row16, 4772,
  packedLowerTail% HighQuarterStride920From664.row24, 4772,
  packedLowerTail% HighQuarterStride920From664.row32, 4772,
  packedLowerTail% HighQuarterStride920From664.row40, 4772,
  packedLowerTail% HighQuarterStride920From664.row48, 4772,
  packedLowerTail% HighQuarterStride920From664.row56, 4772,
  packedLowerTail% HighQuarterStride920From664.output, 4772,
  packedLowerTail% HighQuarterStride984From664.row8, 4772,
  packedLowerTail% HighQuarterStride984From664.row16, 4772,
  packedLowerTail% HighQuarterStride984From664.row24, 4772,
  packedLowerTail% HighQuarterStride984From664.row32, 4772,
  packedLowerTail% HighQuarterStride984From664.row40, 4772,
  packedLowerTail% HighQuarterStride984From664.row48, 4772,
  packedLowerTail% HighQuarterStride984From664.row56, 4772,
  packedLowerTail% HighQuarterStride984From664.output, 4772,
  packedLowerTail% HighQuarterStride1048From664.row8, 4772,
  packedLowerTail% HighQuarterStride1048From664.row16, 4772,
  packedLowerTail% HighQuarterStride1048From664.row24, 4772,
  packedLowerTail% HighQuarterStride1048From664.row32, 4772,
  packedLowerTail% HighQuarterStride1048From664.row40, 4772,
  packedLowerTail% HighQuarterStride1048From664.row48, 4772]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH2064.rows i) false) 4772 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-832)/8<26 then lowerTails ⟨(q-832)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 4772 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-4772)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 834 32 2064 8260 4080 25 77 =
      D9Terminal.credit creditRead 834 32 2064 8260 4080 25 77 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 834 32 i j
  have room : 4772 ≤ (b.address (offset 2064)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 77).map fun j =>
  if knownBox 834 32 2064 8260 4080 (i,j) then
    let b := gridBox 834 32 i j
    b.credit (creditRead b.leftEnd) (offset 2064) 834 8260 4080
  else 0).sum

private theorem checked0 : rowCredit 0=12077029548 := by decide +kernel
private theorem checked1 : rowCredit 1=14747556866 := by decide +kernel
private theorem checked2 : rowCredit 2=13402152146 := by decide +kernel
private theorem checked3 : rowCredit 3=12132729115 := by decide +kernel
private theorem checked4 : rowCredit 4=10937072088 := by decide +kernel
private theorem checked5 : rowCredit 5=9813081646 := by decide +kernel
private theorem checked6 : rowCredit 6=8758772958 := by decide +kernel
private theorem checked7 : rowCredit 7=7772267701 := by decide +kernel
private theorem checked8 : rowCredit 8=6851790302 := by decide +kernel
private theorem checked9 : rowCredit 9=5995665680 := by decide +kernel
private theorem checked10 : rowCredit 10=5202313347 := by decide +kernel
private theorem checked11 : rowCredit 11=4470244427 := by decide +kernel
private theorem checked12 : rowCredit 12=3798059527 := by decide +kernel
private theorem checked13 : rowCredit 13=3184444114 := by decide +kernel
private theorem checked14 : rowCredit 14=2628167407 := by decide +kernel
private theorem checked15 : rowCredit 15=2128078698 := by decide +kernel
private theorem checked16 : rowCredit 16=1683105972 := by decide +kernel
private theorem checked17 : rowCredit 17=1292253789 := by decide +kernel
private theorem checked18 : rowCredit 18=954601336 := by decide +kernel
private theorem checked19 : rowCredit 19=669301285 := by decide +kernel
private theorem checked20 : rowCredit 20=435578511 := by decide +kernel
private theorem checked21 : rowCredit 21=252728994 := by decide +kernel
private theorem checked22 : rowCredit 22=120119242 := by decide +kernel
private theorem checked23 : rowCredit 23=37185760 := by decide +kernel
private theorem checked24 : rowCredit 24=3434839 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![12077029548, 14747556866, 13402152146, 12132729115, 10937072088, 9813081646, 8758772958, 7772267701, 6851790302, 5995665680, 5202313347, 4470244427, 3798059527, 3184444114, 2628167407, 2128078698, 1683105972, 1292253789, 954601336, 669301285, 435578511, 252728994, 120119242, 37185760, 3434839]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 834 32 2064 8260 4080 25 77 = 129347735298 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^8256 ≤ ((n+1)^2-1)^4)
    (cap : 8260≤ J) : (129347735298:ℝ)*4080*halfTableVolume n 834 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 834),halfTent n A m*refund (J:ℝ) 4080 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=834) (step:=32) (height:=2064) (J₀:=8260) (Y:=4080)
    (rows:=25) (cols:=77) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 834 i=832+8*idx.val := by
        change endScore 834 i=832+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 834 i-832)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 834 i)=TerminalAlignedH2064.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH2064.table_sound (a:=8256) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H2064
