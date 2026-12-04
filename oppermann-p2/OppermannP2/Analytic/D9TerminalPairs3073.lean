import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH3073
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H3073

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
  if hi : (q-1240)/8<26 then TerminalAlignedH3073.rows ⟨(q-1240)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride1240From664.output, 3570,
  packedLowerTail% HighQuarterStride1304From664.row8, 3570,
  packedLowerTail% HighQuarterStride1304From664.row16, 3570,
  packedLowerTail% HighQuarterStride1304From664.row24, 3570,
  packedLowerTail% HighQuarterStride1304From664.row32, 3570,
  packedLowerTail% HighQuarterStride1304From664.row40, 3570,
  packedLowerTail% HighQuarterStride1304From664.row48, 3570,
  packedLowerTail% HighQuarterStride1304From664.row56, 3570,
  packedLowerTail% HighQuarterStride1304From664.output, 3570,
  packedLowerTail% HighQuarterStride1368From664.row8, 3570,
  packedLowerTail% HighQuarterStride1368From664.row16, 3570,
  packedLowerTail% HighQuarterStride1368From664.row24, 3570,
  packedLowerTail% HighQuarterStride1368From664.row32, 3570,
  packedLowerTail% HighQuarterStride1368From664.row40, 3570,
  packedLowerTail% HighQuarterStride1368From664.row48, 3570,
  packedLowerTail% HighQuarterStride1368From664.row56, 3570,
  packedLowerTail% HighQuarterStride1368From664.output, 3570,
  packedLowerTail% HighQuarterStride1432From664.row8, 3570,
  packedLowerTail% HighQuarterStride1432From664.row16, 3570,
  packedLowerTail% HighQuarterStride1432From664.row24, 3570,
  packedLowerTail% HighQuarterStride1432From664.row32, 3570,
  packedLowerTail% HighQuarterStride1432From664.row40, 3570,
  packedLowerTail% HighQuarterStride1432From664.row48, 3570,
  packedLowerTail% HighQuarterStride1432From664.row56, 3570,
  packedLowerTail% HighQuarterStride1432From664.output, 3570,
  packedLowerTail% HighD3RefundPilot.output, 3570]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH3073.rows i) false) 3570 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-1240)/8<26 then lowerTails ⟨(q-1240)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 3570 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-3570)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1241 32 3073 12296 6098 25 115 =
      D9Terminal.credit creditRead 1241 32 3073 12296 6098 25 115 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 1241 32 i j
  have room : 3570 ≤ (b.address (offset 3073)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 115).map fun j =>
  if knownBox 1241 32 3073 12296 6098 (i,j) then
    let b := gridBox 1241 32 i j
    b.credit (creditRead b.leftEnd) (offset 3073) 1241 12296 6098
  else 0).sum

private theorem checked0 : rowCredit 0=9514447425 := by decide +kernel
private theorem checked1 : rowCredit 1=10242356291 := by decide +kernel
private theorem checked2 : rowCredit 2=9619473006 := by decide +kernel
private theorem checked3 : rowCredit 3=9019938641 := by decide +kernel
private theorem checked4 : rowCredit 4=8443282801 := by decide +kernel
private theorem checked5 : rowCredit 5=7889052086 := by decide +kernel
private theorem checked6 : rowCredit 6=7356809212 := by decide +kernel
private theorem checked7 : rowCredit 7=6846132549 := by decide +kernel
private theorem checked8 : rowCredit 8=6356615957 := by decide +kernel
private theorem checked9 : rowCredit 9=5887868038 := by decide +kernel
private theorem checked10 : rowCredit 10=5439511751 := by decide +kernel
private theorem checked11 : rowCredit 11=5011184239 := by decide +kernel
private theorem checked12 : rowCredit 12=4602536116 := by decide +kernel
private theorem checked13 : rowCredit 13=4213231433 := by decide +kernel
private theorem checked14 : rowCredit 14=3842947061 := by decide +kernel
private theorem checked15 : rowCredit 15=3491372537 := by decide +kernel
private theorem checked16 : rowCredit 16=3158209740 := by decide +kernel
private theorem checked17 : rowCredit 17=2843172494 := by decide +kernel
private theorem checked18 : rowCredit 18=2545986422 := by decide +kernel
private theorem checked19 : rowCredit 19=2266388645 := by decide +kernel
private theorem checked20 : rowCredit 20=2004127493 := by decide +kernel
private theorem checked21 : rowCredit 21=1758962357 := by decide +kernel
private theorem checked22 : rowCredit 22=1530663429 := by decide +kernel
private theorem checked23 : rowCredit 23=1319011524 := by decide +kernel
private theorem checked24 : rowCredit 24=1123797919 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![9514447425, 10242356291, 9619473006, 9019938641, 8443282801, 7889052086, 7356809212, 6846132549, 6356615957, 5887868038, 5439511751, 5011184239, 4602536116, 4213231433, 3842947061, 3491372537, 3158209740, 2843172494, 2545986422, 2266388645, 2004127493, 1758962357, 1530663429, 1319011524, 1123797919]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1241 32 3073 12296 6098 25 115 = 126327079166 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^12292 ≤ ((n+1)^2-1)^4)
    (cap : 12296≤ J) : (126327079166:ℝ)*6098*halfTableVolume n 1241 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 1241),halfTent n A m*refund (J:ℝ) 6098 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=1241) (step:=32) (height:=3073) (J₀:=12296) (Y:=6098)
    (rows:=25) (cols:=115) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 1241 i=1240+8*idx.val := by
        change endScore 1241 i=1240+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 1241 i-1240)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 1241 i)=TerminalAlignedH3073.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH3073.table_sound (a:=12292) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H3073
