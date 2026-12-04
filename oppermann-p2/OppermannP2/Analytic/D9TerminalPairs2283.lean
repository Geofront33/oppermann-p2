import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH2283
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H2283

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
  if hi : (q-920)/8<26 then TerminalAlignedH2283.rows ⟨(q-920)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride920From664.output, 4510,
  packedLowerTail% HighQuarterStride984From664.row8, 4510,
  packedLowerTail% HighQuarterStride984From664.row16, 4510,
  packedLowerTail% HighQuarterStride984From664.row24, 4510,
  packedLowerTail% HighQuarterStride984From664.row32, 4510,
  packedLowerTail% HighQuarterStride984From664.row40, 4510,
  packedLowerTail% HighQuarterStride984From664.row48, 4510,
  packedLowerTail% HighQuarterStride984From664.row56, 4510,
  packedLowerTail% HighQuarterStride984From664.output, 4510,
  packedLowerTail% HighQuarterStride1048From664.row8, 4510,
  packedLowerTail% HighQuarterStride1048From664.row16, 4510,
  packedLowerTail% HighQuarterStride1048From664.row24, 4510,
  packedLowerTail% HighQuarterStride1048From664.row32, 4510,
  packedLowerTail% HighQuarterStride1048From664.row40, 4510,
  packedLowerTail% HighQuarterStride1048From664.row48, 4510,
  packedLowerTail% HighQuarterStride1048From664.row56, 4510,
  packedLowerTail% HighQuarterStride1048From664.output, 4510,
  packedLowerTail% HighQuarterStride1112From664.row8, 4510,
  packedLowerTail% HighQuarterStride1112From664.row16, 4510,
  packedLowerTail% HighQuarterStride1112From664.row24, 4510,
  packedLowerTail% HighQuarterStride1112From664.row32, 4510,
  packedLowerTail% HighQuarterStride1112From664.row40, 4510,
  packedLowerTail% HighQuarterStride1112From664.row48, 4510,
  packedLowerTail% HighQuarterStride1112From664.row56, 4510,
  packedLowerTail% HighQuarterStride1112From664.output, 4510,
  packedLowerTail% HighQuarterStride1176From664.row8, 4510]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH2283.rows i) false) 4510 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-920)/8<26 then lowerTails ⟨(q-920)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 4510 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-4510)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 922 32 2283 9136 4518 25 85 =
      D9Terminal.credit creditRead 922 32 2283 9136 4518 25 85 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 922 32 i j
  have room : 4510 ≤ (b.address (offset 2283)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 85).map fun j =>
  if knownBox 922 32 2283 9136 4518 (i,j) then
    let b := gridBox 922 32 i j
    b.credit (creditRead b.leftEnd) (offset 2283) 922 9136 4518
  else 0).sum

private theorem checked0 : rowCredit 0=10988091570 := by decide +kernel
private theorem checked1 : rowCredit 1=13537316251 := by decide +kernel
private theorem checked2 : rowCredit 2=12425675726 := by decide +kernel
private theorem checked3 : rowCredit 3=11370497091 := by decide +kernel
private theorem checked4 : rowCredit 4=10370276257 := by decide +kernel
private theorem checked5 : rowCredit 5=9423582110 := by decide +kernel
private theorem checked6 : rowCredit 6=8529053181 := by decide +kernel
private theorem checked7 : rowCredit 7=7685393411 := by decide +kernel
private theorem checked8 : rowCredit 8=6891371285 := by decide +kernel
private theorem checked9 : rowCredit 9=6145817166 := by decide +kernel
private theorem checked10 : rowCredit 10=5447620101 := by decide +kernel
private theorem checked11 : rowCredit 11=4795726950 := by decide +kernel
private theorem checked12 : rowCredit 12=4189139875 := by decide +kernel
private theorem checked13 : rowCredit 13=3626914644 := by decide +kernel
private theorem checked14 : rowCredit 14=3108159310 := by decide +kernel
private theorem checked15 : rowCredit 15=2632031978 := by decide +kernel
private theorem checked16 : rowCredit 16=2197740350 := by decide +kernel
private theorem checked17 : rowCredit 17=1804539939 := by decide +kernel
private theorem checked18 : rowCredit 18=1451732832 := by decide +kernel
private theorem checked19 : rowCredit 19=1138667129 := by decide +kernel
private theorem checked20 : rowCredit 20=864735708 := by decide +kernel
private theorem checked21 : rowCredit 21=629375563 := by decide +kernel
private theorem checked22 : rowCredit 22=432067151 := by decide +kernel
private theorem checked23 : rowCredit 23=272333838 := by decide +kernel
private theorem checked24 : rowCredit 24=149741503 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![10988091570, 13537316251, 12425675726, 11370497091, 10370276257, 9423582110, 8529053181, 7685393411, 6891371285, 6145817166, 5447620101, 4795726950, 4189139875, 3626914644, 3108159310, 2632031978, 2197740350, 1804539939, 1451732832, 1138667129, 864735708, 629375563, 432067151, 272333838, 149741503]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 922 32 2283 9136 4518 25 85 = 130107600919 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^9132 ≤ ((n+1)^2-1)^4)
    (cap : 9136≤ J) : (130107600919:ℝ)*4518*halfTableVolume n 922 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 922),halfTent n A m*refund (J:ℝ) 4518 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=922) (step:=32) (height:=2283) (J₀:=9136) (Y:=4518)
    (rows:=25) (cols:=85) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 922 i=920+8*idx.val := by
        change endScore 922 i=920+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 922 i-920)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 922 i)=TerminalAlignedH2283.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH2283.table_sound (a:=9132) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H2283
