import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH1290
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H1290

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
  if hi : (q-512)/8<31 then TerminalAlignedH1290.rows ⟨(q-512)/8,hi⟩ else (0,0)

private def lowerTails : Fin 31 → ℕ := ![
  packedLowerTail% MiddleQuarter472.row40, 5680,
  packedLowerTail% MiddleQuarter472.row48, 5680,
  packedLowerTail% MiddleQuarter472.row56, 5680,
  packedLowerTail% MiddleQuarter536.Seed.output, 5680,
  packedLowerTail% MiddleQuarter536.row8, 5680,
  packedLowerTail% MiddleQuarter536.row16, 5680,
  packedLowerTail% MiddleQuarter536.row24, 5680,
  packedLowerTail% MiddleQuarter536.row32, 5680,
  packedLowerTail% MiddleQuarter536.row40, 5680,
  packedLowerTail% MiddleQuarter536.row48, 5680,
  packedLowerTail% MiddleQuarter536.row56, 5680,
  packedLowerTail% MiddleQuarter600.Seed.output, 5680,
  packedLowerTail% MiddleQuarter600.row8, 5680,
  packedLowerTail% MiddleQuarter600.row16, 5680,
  packedLowerTail% MiddleQuarter600.row24, 5680,
  packedLowerTail% MiddleQuarter600.row32, 5680,
  packedLowerTail% MiddleQuarter600.row40, 5680,
  packedLowerTail% MiddleQuarter600.row48, 5680,
  packedLowerTail% MiddleQuarter600.row56, 5680,
  packedLowerTail% HighQuarterSeed664.output, 5680,
  packedLowerTail% HighQuarterStride728From664.row8, 5680,
  packedLowerTail% HighQuarterStride728From664.row16, 5680,
  packedLowerTail% HighQuarterStride728From664.row24, 5680,
  packedLowerTail% HighQuarterStride728From664.row32, 5680,
  packedLowerTail% HighQuarterStride728From664.row40, 5680,
  packedLowerTail% HighQuarterStride728From664.row48, 5680,
  packedLowerTail% HighQuarterStride728From664.row56, 5680,
  packedLowerTail% HighQuarterStride728From664.output, 5680,
  packedLowerTail% HighQuarterStride792From664.row8, 5680,
  packedLowerTail% HighQuarterStride792From664.row16, 5680,
  packedLowerTail% HighQuarterStride792From664.row24, 5680]

private theorem tails_checked (i : Fin 31) :
    drop (lane (TerminalAlignedH1290.rows i) false) 5680 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-512)/8<31 then lowerTails ⟨(q-512)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 5680 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-5680)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 518 16 1290 5164 2532 30 97 =
      D9Terminal.credit creditRead 518 16 1290 5164 2532 30 97 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 518 16 i j
  have room : 5680 ≤ (b.address (offset 1290)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 97).map fun j =>
  if knownBox 518 16 1290 5164 2532 (i,j) then
    let b := gridBox 518 16 i j
    b.credit (creditRead b.leftEnd) (offset 1290) 518 5164 2532
  else 0).sum

private theorem checked0 : rowCredit 0=7285453696 := by decide +kernel
private theorem checked1 : rowCredit 1=25813411215 := by decide +kernel
private theorem checked2 : rowCredit 2=22235982103 := by decide +kernel
private theorem checked3 : rowCredit 3=18972795235 := by decide +kernel
private theorem checked4 : rowCredit 4=16009391200 := by decide +kernel
private theorem checked5 : rowCredit 5=13332471468 := by decide +kernel
private theorem checked6 : rowCredit 6=10929890680 := by decide +kernel
private theorem checked7 : rowCredit 7=8790565522 := by decide +kernel
private theorem checked8 : rowCredit 8=6904387085 := by decide +kernel
private theorem checked9 : rowCredit 9=5262193290 := by decide +kernel
private theorem checked10 : rowCredit 10=3855710717 := by decide +kernel
private theorem checked11 : rowCredit 11=2677503607 := by decide +kernel
private theorem checked12 : rowCredit 12=1720950078 := by decide +kernel
private theorem checked13 : rowCredit 13=980206865 := by decide +kernel
private theorem checked14 : rowCredit 14=450187776 := by decide +kernel
private theorem checked15 : rowCredit 15=126547665 := by decide +kernel
private theorem checked16 : rowCredit 16=5671741 := by decide +kernel
private theorem checked17 : rowCredit 17=0 := by decide +kernel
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

private def rowQuotes : Fin 30 → ℕ := ![7285453696, 25813411215, 22235982103, 18972795235, 16009391200, 13332471468, 10929890680, 8790565522, 6904387085, 5262193290, 3855710717, 2677503607, 1720950078, 980206865, 450187776, 126547665, 5671741, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 518 16 1290 5164 2532 30 97 = 145353319943 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 30) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^5160 ≤ ((n+1)^2-1)^4)
    (cap : 5164≤ J) : (145353319943:ℝ)*2532*halfTableVolume n 518 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 518),halfTent n A m*refund (J:ℝ) 2532 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=518) (step:=16) (height:=1290) (J₀:=5164) (Y:=2532)
    (rows:=30) (cols:=97) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 31 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 518 i=512+8*idx.val := by
        change endScore 518 i=512+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 518 i-512)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 518 i)=TerminalAlignedH1290.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH1290.table_sound (a:=5160) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H1290
