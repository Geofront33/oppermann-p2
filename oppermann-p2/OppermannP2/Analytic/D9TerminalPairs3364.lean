import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH3364
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H3364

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
  if hi : (q-1352)/8<26 then TerminalAlignedH3364.rows ⟨(q-1352)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride1368From664.row48, 3212,
  packedLowerTail% HighQuarterStride1368From664.row56, 3212,
  packedLowerTail% HighQuarterStride1368From664.output, 3212,
  packedLowerTail% HighQuarterStride1432From664.row8, 3212,
  packedLowerTail% HighQuarterStride1432From664.row16, 3212,
  packedLowerTail% HighQuarterStride1432From664.row24, 3212,
  packedLowerTail% HighQuarterStride1432From664.row32, 3212,
  packedLowerTail% HighQuarterStride1432From664.row40, 3212,
  packedLowerTail% HighQuarterStride1432From664.row48, 3212,
  packedLowerTail% HighQuarterStride1432From664.row56, 3212,
  packedLowerTail% HighQuarterStride1432From664.output, 3212,
  packedLowerTail% HighD3RefundPilot.output, 3212,
  packedLowerTail% TerminalStride1504.row8, 3212,
  packedLowerTail% TerminalStride1504.row16, 3212,
  packedLowerTail% TerminalStride1504.row24, 3212,
  packedLowerTail% TerminalStride1504.row32, 3212,
  packedLowerTail% TerminalStride1504.row40, 3212,
  packedLowerTail% TerminalStride1504.row48, 3212,
  packedLowerTail% TerminalStride1504.row56, 3212,
  packedLowerTail% TerminalStride1504.output, 3212,
  packedLowerTail% TerminalStride1560.row8, 3212,
  packedLowerTail% TerminalStride1560.row16, 3212,
  packedLowerTail% TerminalStride1560.row24, 3212,
  packedLowerTail% TerminalStride1560.row32, 3212,
  packedLowerTail% TerminalStride1560.row40, 3212,
  packedLowerTail% TerminalStride1560.row48, 3212]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH3364.rows i) false) 3212 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-1352)/8<26 then lowerTails ⟨(q-1352)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 3212 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-3212)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1359 32 3364 13460 6680 25 126 =
      D9Terminal.credit creditRead 1359 32 3364 13460 6680 25 126 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 1359 32 i j
  have room : 3212 ≤ (b.address (offset 3364)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 126).map fun j =>
  if knownBox 1359 32 3364 13460 6680 (i,j) then
    let b := gridBox 1359 32 i j
    b.credit (creditRead b.leftEnd) (offset 3364) 1359 13460 6680
  else 0).sum

private theorem checked0 : rowCredit 0=1282267080 := by decide +kernel
private theorem checked1 : rowCredit 1=9796846777 := by decide +kernel
private theorem checked2 : rowCredit 2=9261605169 := by decide +kernel
private theorem checked3 : rowCredit 3=8744455836 := by decide +kernel
private theorem checked4 : rowCredit 4=8245060946 := by decide +kernel
private theorem checked5 : rowCredit 5=7763093678 := by decide +kernel
private theorem checked6 : rowCredit 6=7298237729 := by decide +kernel
private theorem checked7 : rowCredit 7=6850187248 := by decide +kernel
private theorem checked8 : rowCredit 8=6418646423 := by decide +kernel
private theorem checked9 : rowCredit 9=6003329214 := by decide +kernel
private theorem checked10 : rowCredit 10=5603959217 := by decide +kernel
private theorem checked11 : rowCredit 11=5220269133 := by decide +kernel
private theorem checked12 : rowCredit 12=4852000863 := by decide +kernel
private theorem checked13 : rowCredit 13=4498905095 := by decide +kernel
private theorem checked14 : rowCredit 14=4160741037 := by decide +kernel
private theorem checked15 : rowCredit 15=3837276387 := by decide +kernel
private theorem checked16 : rowCredit 16=3528286992 := by decide +kernel
private theorem checked17 : rowCredit 17=3233556720 := by decide +kernel
private theorem checked18 : rowCredit 18=2952877277 := by decide +kernel
private theorem checked19 : rowCredit 19=2686047999 := by decide +kernel
private theorem checked20 : rowCredit 20=2432875776 := by decide +kernel
private theorem checked21 : rowCredit 21=2193174813 := by decide +kernel
private theorem checked22 : rowCredit 22=1966766524 := by decide +kernel
private theorem checked23 : rowCredit 23=1753479422 := by decide +kernel
private theorem checked24 : rowCredit 24=1553148946 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![1282267080, 9796846777, 9261605169, 8744455836, 8245060946, 7763093678, 7298237729, 6850187248, 6418646423, 6003329214, 5603959217, 5220269133, 4852000863, 4498905095, 4160741037, 3837276387, 3528286992, 3233556720, 2952877277, 2686047999, 2432875776, 2193174813, 1966766524, 1753479422, 1553148946]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 1359 32 3364 13460 6680 25 126 = 122137096301 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^13456 ≤ ((n+1)^2-1)^4)
    (cap : 13460≤ J) : (122137096301:ℝ)*6680*halfTableVolume n 1359 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 1359),halfTent n A m*refund (J:ℝ) 6680 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=1359) (step:=32) (height:=3364) (J₀:=13460) (Y:=6680)
    (rows:=25) (cols:=126) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 1359 i=1352+8*idx.val := by
        change endScore 1359 i=1352+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 1359 i-1352)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 1359 i)=TerminalAlignedH3364.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH3364.table_sound (a:=13456) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H3364
