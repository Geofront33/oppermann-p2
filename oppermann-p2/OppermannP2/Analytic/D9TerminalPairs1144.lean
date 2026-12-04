import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH1144
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H1144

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
  if hi : (q-456)/8<31 then TerminalAlignedH1144.rows ⟨(q-456)/8,hi⟩ else (0,0)

private def lowerTails : Fin 31 → ℕ := ![
  packedLowerTail% MiddleQuarter408.row48, 5860,
  packedLowerTail% MiddleQuarter408.row56, 5860,
  packedLowerTail% MiddleQuarter472.Seed.output, 5860,
  packedLowerTail% MiddleQuarter472.row8, 5860,
  packedLowerTail% MiddleQuarter472.row16, 5860,
  packedLowerTail% MiddleQuarter472.row24, 5860,
  packedLowerTail% MiddleQuarter472.row32, 5860,
  packedLowerTail% MiddleQuarter472.row40, 5860,
  packedLowerTail% MiddleQuarter472.row48, 5860,
  packedLowerTail% MiddleQuarter472.row56, 5860,
  packedLowerTail% MiddleQuarter536.Seed.output, 5860,
  packedLowerTail% MiddleQuarter536.row8, 5860,
  packedLowerTail% MiddleQuarter536.row16, 5860,
  packedLowerTail% MiddleQuarter536.row24, 5860,
  packedLowerTail% MiddleQuarter536.row32, 5860,
  packedLowerTail% MiddleQuarter536.row40, 5860,
  packedLowerTail% MiddleQuarter536.row48, 5860,
  packedLowerTail% MiddleQuarter536.row56, 5860,
  packedLowerTail% MiddleQuarter600.Seed.output, 5860,
  packedLowerTail% MiddleQuarter600.row8, 5860,
  packedLowerTail% MiddleQuarter600.row16, 5860,
  packedLowerTail% MiddleQuarter600.row24, 5860,
  packedLowerTail% MiddleQuarter600.row32, 5860,
  packedLowerTail% MiddleQuarter600.row40, 5860,
  packedLowerTail% MiddleQuarter600.row48, 5860,
  packedLowerTail% MiddleQuarter600.row56, 5860,
  packedLowerTail% HighQuarterSeed664.output, 5860,
  packedLowerTail% HighQuarterStride728From664.row8, 5860,
  packedLowerTail% HighQuarterStride728From664.row16, 5860,
  packedLowerTail% HighQuarterStride728From664.row24, 5860,
  packedLowerTail% HighQuarterStride728From664.row32, 5860]

private theorem tails_checked (i : Fin 31) :
    drop (lane (TerminalAlignedH1144.rows i) false) 5860 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-456)/8<31 then lowerTails ⟨(q-456)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 5860 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-5860)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 462 24 1144 4580 2254 30 58 =
      D9Terminal.credit creditRead 462 24 1144 4580 2254 30 58 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 462 24 i j
  have room : 5860 ≤ (b.address (offset 1144)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 58).map fun j =>
  if knownBox 462 24 1144 4580 2254 (i,j) then
    let b := gridBox 462 24 i j
    b.credit (creditRead b.leftEnd) (offset 1144) 462 4580 2254
  else 0).sum

private theorem checked0 : rowCredit 0=7654029989 := by decide +kernel
private theorem checked1 : rowCredit 1=26594435473 := by decide +kernel
private theorem checked2 : rowCredit 2=22311556803 := by decide +kernel
private theorem checked3 : rowCredit 3=18471999616 := by decide +kernel
private theorem checked4 : rowCredit 4=15054189253 := by decide +kernel
private theorem checked5 : rowCredit 5=12012481438 := by decide +kernel
private theorem checked6 : rowCredit 6=9355134178 := by decide +kernel
private theorem checked7 : rowCredit 7=7064812586 := by decide +kernel
private theorem checked8 : rowCredit 8=5102214209 := by decide +kernel
private theorem checked9 : rowCredit 9=3481398581 := by decide +kernel
private theorem checked10 : rowCredit 10=2188334201 := by decide +kernel
private theorem checked11 : rowCredit 11=1188767232 := by decide +kernel
private theorem checked12 : rowCredit 12=502178401 := by decide +kernel
private theorem checked13 : rowCredit 13=117281239 := by decide +kernel
private theorem checked14 : rowCredit 14=3958207 := by decide +kernel
private theorem checked15 : rowCredit 15=0 := by decide +kernel
private theorem checked16 : rowCredit 16=0 := by decide +kernel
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

private def rowQuotes : Fin 30 → ℕ := ![7654029989, 26594435473, 22311556803, 18471999616, 15054189253, 12012481438, 9355134178, 7064812586, 5102214209, 3481398581, 2188334201, 1188767232, 502178401, 117281239, 3958207, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 462 24 1144 4580 2254 30 58 = 131102771406 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 30) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^4576 ≤ ((n+1)^2-1)^4)
    (cap : 4580≤ J) : (131102771406:ℝ)*2254*halfTableVolume n 462 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 462),halfTent n A m*refund (J:ℝ) 2254 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=462) (step:=24) (height:=1144) (J₀:=4580) (Y:=2254)
    (rows:=30) (cols:=58) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 31 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 462 i=456+8*idx.val := by
        change endScore 462 i=456+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 462 i-456)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 462 i)=TerminalAlignedH1144.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH1144.table_sound (a:=4576) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H1144
