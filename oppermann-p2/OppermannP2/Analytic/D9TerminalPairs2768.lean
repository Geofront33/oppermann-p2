import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH2768
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H2768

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
  if hi : (q-1112)/8<26 then TerminalAlignedH2768.rows ⟨(q-1112)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride1112From664.output, 3924,
  packedLowerTail% HighQuarterStride1176From664.row8, 3924,
  packedLowerTail% HighQuarterStride1176From664.row16, 3924,
  packedLowerTail% HighQuarterStride1176From664.row24, 3924,
  packedLowerTail% HighQuarterStride1176From664.row32, 3924,
  packedLowerTail% HighQuarterStride1176From664.row40, 3924,
  packedLowerTail% HighQuarterStride1176From664.row48, 3924,
  packedLowerTail% HighQuarterStride1176From664.row56, 3924,
  packedLowerTail% HighQuarterStride1176From664.output, 3924,
  packedLowerTail% HighQuarterStride1240From664.row8, 3924,
  packedLowerTail% HighQuarterStride1240From664.row16, 3924,
  packedLowerTail% HighQuarterStride1240From664.row24, 3924,
  packedLowerTail% HighQuarterStride1240From664.row32, 3924,
  packedLowerTail% HighQuarterStride1240From664.row40, 3924,
  packedLowerTail% HighQuarterStride1240From664.row48, 3924,
  packedLowerTail% HighQuarterStride1240From664.row56, 3924,
  packedLowerTail% HighQuarterStride1240From664.output, 3924,
  packedLowerTail% HighQuarterStride1304From664.row8, 3924,
  packedLowerTail% HighQuarterStride1304From664.row16, 3924,
  packedLowerTail% HighQuarterStride1304From664.row24, 3924,
  packedLowerTail% HighQuarterStride1304From664.row32, 3924,
  packedLowerTail% HighQuarterStride1304From664.row40, 3924,
  packedLowerTail% HighQuarterStride1304From664.row48, 3924,
  packedLowerTail% HighQuarterStride1304From664.row56, 3924,
  packedLowerTail% HighQuarterStride1304From664.output, 3924,
  packedLowerTail% HighQuarterStride1368From664.row8, 3924]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH2768.rows i) false) 3924 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-1112)/8<26 then lowerTails ⟨(q-1112)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 3924 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-3924)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1118 32 2768 11076 5488 25 104 =
      D9Terminal.credit creditRead 1118 32 2768 11076 5488 25 104 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 1118 32 i j
  have room : 3924 ≤ (b.address (offset 2768)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 104).map fun j =>
  if knownBox 1118 32 2768 11076 5488 (i,j) then
    let b := gridBox 1118 32 i j
    b.credit (creditRead b.leftEnd) (offset 2768) 1118 11076 5488
  else 0).sum

private theorem checked0 : rowCredit 0=3111182705 := by decide +kernel
private theorem checked1 : rowCredit 1=11746592024 := by decide +kernel
private theorem checked2 : rowCredit 2=10964375096 := by decide +kernel
private theorem checked3 : rowCredit 3=10214432143 := by decide +kernel
private theorem checked4 : rowCredit 4=9496038587 := by decide +kernel
private theorem checked5 : rowCredit 5=8808498252 := by decide +kernel
private theorem checked6 : rowCredit 6=8151143047 := by decide +kernel
private theorem checked7 : rowCredit 7=7523331044 := by decide +kernel
private theorem checked8 : rowCredit 8=6924446575 := by decide +kernel
private theorem checked9 : rowCredit 9=6353898560 := by decide +kernel
private theorem checked10 : rowCredit 10=5811120299 := by decide +kernel
private theorem checked11 : rowCredit 11=5295568662 := by decide +kernel
private theorem checked12 : rowCredit 12=4806722921 := by decide +kernel
private theorem checked13 : rowCredit 13=4344084778 := by decide +kernel
private theorem checked14 : rowCredit 14=3907177354 := by decide +kernel
private theorem checked15 : rowCredit 15=3495544466 := by decide +kernel
private theorem checked16 : rowCredit 16=3108750506 := by decide +kernel
private theorem checked17 : rowCredit 17=2746379600 := by decide +kernel
private theorem checked18 : rowCredit 18=2408035252 := by decide +kernel
private theorem checked19 : rowCredit 19=2093339881 := by decide +kernel
private theorem checked20 : rowCredit 20=1801934386 := by decide +kernel
private theorem checked21 : rowCredit 21=1533477835 := by decide +kernel
private theorem checked22 : rowCredit 22=1287647040 := by decide +kernel
private theorem checked23 : rowCredit 23=1064136249 := by decide +kernel
private theorem checked24 : rowCredit 24=862656911 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![3111182705, 11746592024, 10964375096, 10214432143, 9496038587, 8808498252, 8151143047, 7523331044, 6924446575, 6353898560, 5811120299, 5295568662, 4806722921, 4344084778, 3907177354, 3495544466, 3108750506, 2746379600, 2408035252, 2093339881, 1801934386, 1533477835, 1287647040, 1064136249, 862656911]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1118 32 2768 11076 5488 25 104 = 127860514173 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^11072 ≤ ((n+1)^2-1)^4)
    (cap : 11076≤ J) : (127860514173:ℝ)*5488*halfTableVolume n 1118 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 1118),halfTent n A m*refund (J:ℝ) 5488 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=1118) (step:=32) (height:=2768) (J₀:=11076) (Y:=5488)
    (rows:=25) (cols:=104) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 1118 i=1112+8*idx.val := by
        change endScore 1118 i=1112+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 1118 i-1112)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 1118 i)=TerminalAlignedH2768.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH2768.table_sound (a:=11072) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H2768
