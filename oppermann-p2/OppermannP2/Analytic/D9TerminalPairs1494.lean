import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH1494
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H1494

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
  if hi : (q-600)/8<31 then TerminalAlignedH1494.rows ⟨(q-600)/8,hi⟩ else (0,0)

private def lowerTails : Fin 31 → ℕ := ![
  packedLowerTail% MiddleQuarter600.Seed.output, 5448,
  packedLowerTail% MiddleQuarter600.row8, 5448,
  packedLowerTail% MiddleQuarter600.row16, 5448,
  packedLowerTail% MiddleQuarter600.row24, 5448,
  packedLowerTail% MiddleQuarter600.row32, 5448,
  packedLowerTail% MiddleQuarter600.row40, 5448,
  packedLowerTail% MiddleQuarter600.row48, 5448,
  packedLowerTail% MiddleQuarter600.row56, 5448,
  packedLowerTail% HighQuarterSeed664.output, 5448,
  packedLowerTail% HighQuarterStride728From664.row8, 5448,
  packedLowerTail% HighQuarterStride728From664.row16, 5448,
  packedLowerTail% HighQuarterStride728From664.row24, 5448,
  packedLowerTail% HighQuarterStride728From664.row32, 5448,
  packedLowerTail% HighQuarterStride728From664.row40, 5448,
  packedLowerTail% HighQuarterStride728From664.row48, 5448,
  packedLowerTail% HighQuarterStride728From664.row56, 5448,
  packedLowerTail% HighQuarterStride728From664.output, 5448,
  packedLowerTail% HighQuarterStride792From664.row8, 5448,
  packedLowerTail% HighQuarterStride792From664.row16, 5448,
  packedLowerTail% HighQuarterStride792From664.row24, 5448,
  packedLowerTail% HighQuarterStride792From664.row32, 5448,
  packedLowerTail% HighQuarterStride792From664.row40, 5448,
  packedLowerTail% HighQuarterStride792From664.row48, 5448,
  packedLowerTail% HighQuarterStride792From664.row56, 5448,
  packedLowerTail% HighQuarterStride792From664.output, 5448,
  packedLowerTail% HighQuarterStride856From664.row8, 5448,
  packedLowerTail% HighQuarterStride856From664.row16, 5448,
  packedLowerTail% HighQuarterStride856From664.row24, 5448,
  packedLowerTail% HighQuarterStride856From664.row32, 5448,
  packedLowerTail% HighQuarterStride856From664.row40, 5448,
  packedLowerTail% HighQuarterStride856From664.row48, 5448]

private theorem tails_checked (i : Fin 31) :
    drop (lane (TerminalAlignedH1494.rows i) false) 5448 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-600)/8<31 then lowerTails ⟨(q-600)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 5448 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-5448)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 604 16 1494 5980 2956 30 112 =
      D9Terminal.credit creditRead 604 16 1494 5980 2956 30 112 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 604 16 i j
  have room : 5448 ≤ (b.address (offset 1494)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 112).map fun j =>
  if knownBox 604 16 1494 5980 2956 (i,j) then
    let b := gridBox 604 16 i j
    b.credit (creditRead b.leftEnd) (offset 1494) 604 5980 2956
  else 0).sum

private theorem checked0 : rowCredit 0=11354950704 := by decide +kernel
private theorem checked1 : rowCredit 1=20252378130 := by decide +kernel
private theorem checked2 : rowCredit 2=17734382362 := by decide +kernel
private theorem checked3 : rowCredit 3=15412258926 := by decide +kernel
private theorem checked4 : rowCredit 4=13278284773 := by decide +kernel
private theorem checked5 : rowCredit 5=11325277084 := by decide +kernel
private theorem checked6 : rowCredit 6=9546604840 := by decide +kernel
private theorem checked7 : rowCredit 7=7936133311 := by decide +kernel
private theorem checked8 : rowCredit 8=6488192672 := by decide +kernel
private theorem checked9 : rowCredit 9=5197575006 := by decide +kernel
private theorem checked10 : rowCredit 10=4059496659 := by decide +kernel
private theorem checked11 : rowCredit 11=3069586004 := by decide +kernel
private theorem checked12 : rowCredit 12=2223866385 := by decide +kernel
private theorem checked13 : rowCredit 13=1518741315 := by decide +kernel
private theorem checked14 : rowCredit 14=950984854 := by decide +kernel
private theorem checked15 : rowCredit 15=517730155 := by decide +kernel
private theorem checked16 : rowCredit 16=216463269 := by decide +kernel
private theorem checked17 : rowCredit 17=45018392 := by decide +kernel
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

private def rowQuotes : Fin 30 → ℕ := ![11354950704, 20252378130, 17734382362, 15412258926, 13278284773, 11325277084, 9546604840, 7936133311, 6488192672, 5197575006, 4059496659, 3069586004, 2223866385, 1518741315, 950984854, 517730155, 216463269, 45018392, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 604 16 1494 5980 2956 30 112 = 131127924841 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 30) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^5976 ≤ ((n+1)^2-1)^4)
    (cap : 5980≤ J) : (131127924841:ℝ)*2956*halfTableVolume n 604 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 604),halfTent n A m*refund (J:ℝ) 2956 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=604) (step:=16) (height:=1494) (J₀:=5980) (Y:=2956)
    (rows:=30) (cols:=112) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 31 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 604 i=600+8*idx.val := by
        change endScore 604 i=600+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 604 i-600)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 604 i)=TerminalAlignedH1494.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH1494.table_sound (a:=5976) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H1494
