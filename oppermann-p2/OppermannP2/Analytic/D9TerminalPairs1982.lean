import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH1982
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H1982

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
  if hi : (q-800)/8<26 then TerminalAlignedH1982.rows ⟨(q-800)/8,hi⟩ else (0,0)

private def lowerTails : Fin 26 → ℕ := ![
  packedLowerTail% HighQuarterStride856From664.row8, 4872,
  packedLowerTail% HighQuarterStride856From664.row16, 4872,
  packedLowerTail% HighQuarterStride856From664.row24, 4872,
  packedLowerTail% HighQuarterStride856From664.row32, 4872,
  packedLowerTail% HighQuarterStride856From664.row40, 4872,
  packedLowerTail% HighQuarterStride856From664.row48, 4872,
  packedLowerTail% HighQuarterStride856From664.row56, 4872,
  packedLowerTail% HighQuarterStride856From664.output, 4872,
  packedLowerTail% HighQuarterStride920From664.row8, 4872,
  packedLowerTail% HighQuarterStride920From664.row16, 4872,
  packedLowerTail% HighQuarterStride920From664.row24, 4872,
  packedLowerTail% HighQuarterStride920From664.row32, 4872,
  packedLowerTail% HighQuarterStride920From664.row40, 4872,
  packedLowerTail% HighQuarterStride920From664.row48, 4872,
  packedLowerTail% HighQuarterStride920From664.row56, 4872,
  packedLowerTail% HighQuarterStride920From664.output, 4872,
  packedLowerTail% HighQuarterStride984From664.row8, 4872,
  packedLowerTail% HighQuarterStride984From664.row16, 4872,
  packedLowerTail% HighQuarterStride984From664.row24, 4872,
  packedLowerTail% HighQuarterStride984From664.row32, 4872,
  packedLowerTail% HighQuarterStride984From664.row40, 4872,
  packedLowerTail% HighQuarterStride984From664.row48, 4872,
  packedLowerTail% HighQuarterStride984From664.row56, 4872,
  packedLowerTail% HighQuarterStride984From664.output, 4872,
  packedLowerTail% HighQuarterStride1048From664.row8, 4872,
  packedLowerTail% HighQuarterStride1048From664.row16, 4872]

private theorem tails_checked (i : Fin 26) :
    drop (lane (TerminalAlignedH1982.rows i) false) 4872 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-800)/8<26 then lowerTails ⟨(q-800)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 4872 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-4872)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 801 32 1982 7932 3916 25 74 =
      D9Terminal.credit creditRead 801 32 1982 7932 3916 25 74 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 801 32 i j
  have room : 4872 ≤ (b.address (offset 1982)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 74).map fun j =>
  if knownBox 801 32 1982 7932 3916 (i,j) then
    let b := gridBox 801 32 i j
    b.credit (creditRead b.leftEnd) (offset 1982) 801 7932 3916
  else 0).sum

private theorem checked0 : rowCredit 0=14500112478 := by decide +kernel
private theorem checked1 : rowCredit 1=15078608407 := by decide +kernel
private theorem checked2 : rowCredit 2=13636796597 := by decide +kernel
private theorem checked3 : rowCredit 3=12280268341 := by decide +kernel
private theorem checked4 : rowCredit 4=11006448962 := by decide +kernel
private theorem checked5 : rowCredit 5=9812911484 := by decide +kernel
private theorem checked6 : rowCredit 6=8697362312 := by decide +kernel
private theorem checked7 : rowCredit 7=7657638320 := by decide +kernel
private theorem checked8 : rowCredit 8=6691701130 := by decide +kernel
private theorem checked9 : rowCredit 9=5797630944 := by decide +kernel
private theorem checked10 : rowCredit 10=4973624016 := by decide +kernel
private theorem checked11 : rowCredit 11=4217986362 := by decide +kernel
private theorem checked12 : rowCredit 12=3529130318 := by decide +kernel
private theorem checked13 : rowCredit 13=2905571963 := by decide +kernel
private theorem checked14 : rowCredit 14=2345926790 := by decide +kernel
private theorem checked15 : rowCredit 15=1848907140 := by decide +kernel
private theorem checked16 : rowCredit 16=1413320108 := by decide +kernel
private theorem checked17 : rowCredit 17=1038064638 := by decide +kernel
private theorem checked18 : rowCredit 18=722130191 := by decide +kernel
private theorem checked19 : rowCredit 19=464594719 := by decide +kernel
private theorem checked20 : rowCredit 20=264623688 := by decide +kernel
private theorem checked21 : rowCredit 21=121469023 := by decide +kernel
private theorem checked22 : rowCredit 22=34468479 := by decide +kernel
private theorem checked23 : rowCredit 23=3045456 := by decide +kernel
private theorem checked24 : rowCredit 24=0 := by decide +kernel

private def rowQuotes : Fin 25 → ℕ := ![14500112478, 15078608407, 13636796597, 12280268341, 11006448962, 9812911484, 8697362312, 7657638320, 6691701130, 5797630944, 4973624016, 4217986362, 3529130318, 2905571963, 2345926790, 1848907140, 1413320108, 1038064638, 722130191, 464594719, 264623688, 121469023, 34468479, 3045456, 0]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 801 32 1982 7932 3916 25 74 = 129042341866 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 25) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^7928 ≤ ((n+1)^2-1)^4)
    (cap : 7932≤ J) : (129042341866:ℝ)*3916*halfTableVolume n 801 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 801),halfTent n A m*refund (J:ℝ) 3916 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=801) (step:=32) (height:=1982) (J₀:=7932) (Y:=3916)
    (rows:=25) (cols:=74) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 26 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 801 i=800+8*idx.val := by
        change endScore 801 i=800+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 801 i-800)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 801 i)=TerminalAlignedH1982.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH1982.table_sound (a:=7928) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H1982
