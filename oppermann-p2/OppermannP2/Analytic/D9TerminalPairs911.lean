import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH911
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H911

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
  if hi : (q-368)/8<30 then TerminalAlignedH911.rows ⟨(q-368)/8,hi⟩ else (0,0)

private def lowerTails : Fin 30 → ℕ := ![
  packedLowerTail% MiddleQuarter344.row24, 6150,
  packedLowerTail% MiddleQuarter344.row32, 6150,
  packedLowerTail% MiddleQuarter344.row40, 6150,
  packedLowerTail% MiddleQuarter344.row48, 6150,
  packedLowerTail% MiddleQuarter344.row56, 6150,
  packedLowerTail% MiddleQuarter408.Seed.output, 6150,
  packedLowerTail% MiddleQuarter408.row8, 6150,
  packedLowerTail% MiddleQuarter408.row16, 6150,
  packedLowerTail% MiddleQuarter408.row24, 6150,
  packedLowerTail% MiddleQuarter408.row32, 6150,
  packedLowerTail% MiddleQuarter408.row40, 6150,
  packedLowerTail% MiddleQuarter408.row48, 6150,
  packedLowerTail% MiddleQuarter408.row56, 6150,
  packedLowerTail% MiddleQuarter472.Seed.output, 6150,
  packedLowerTail% MiddleQuarter472.row8, 6150,
  packedLowerTail% MiddleQuarter472.row16, 6150,
  packedLowerTail% MiddleQuarter472.row24, 6150,
  packedLowerTail% MiddleQuarter472.row32, 6150,
  packedLowerTail% MiddleQuarter472.row40, 6150,
  packedLowerTail% MiddleQuarter472.row48, 6150,
  packedLowerTail% MiddleQuarter472.row56, 6150,
  packedLowerTail% MiddleQuarter536.Seed.output, 6150,
  packedLowerTail% MiddleQuarter536.row8, 6150,
  packedLowerTail% MiddleQuarter536.row16, 6150,
  packedLowerTail% MiddleQuarter536.row24, 6150,
  packedLowerTail% MiddleQuarter536.row32, 6150,
  packedLowerTail% MiddleQuarter536.row40, 6150,
  packedLowerTail% MiddleQuarter536.row48, 6150,
  packedLowerTail% MiddleQuarter536.row56, 6150,
  packedLowerTail% MiddleQuarter600.Seed.output, 6150]

private theorem tails_checked (i : Fin 30) :
    drop (lane (TerminalAlignedH911.rows i) false) 6150 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-368)/8<30 then lowerTails ⟨(q-368)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 6150 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-6150)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 368 8 911 3648 1785 29 135 =
      D9Terminal.credit creditRead 368 8 911 3648 1785 29 135 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 368 8 i j
  have room : 6150 ≤ (b.address (offset 911)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 135).map fun j =>
  if knownBox 368 8 911 3648 1785 (i,j) then
    let b := gridBox 368 8 i j
    b.credit (creditRead b.leftEnd) (offset 911) 368 3648 1785
  else 0).sum

private theorem checked0 : rowCredit 0=35631854440 := by decide +kernel
private theorem checked1 : rowCredit 1=28717892840 := by decide +kernel
private theorem checked2 : rowCredit 2=22667510728 := by decide +kernel
private theorem checked3 : rowCredit 3=17426840637 := by decide +kernel
private theorem checked4 : rowCredit 4=12948412297 := by decide +kernel
private theorem checked5 : rowCredit 5=9190286667 := by decide +kernel
private theorem checked6 : rowCredit 6=6116066181 := by decide +kernel
private theorem checked7 : rowCredit 7=3694198556 := by decide +kernel
private theorem checked8 : rowCredit 8=1897704766 := by decide +kernel
private theorem checked9 : rowCredit 9=704036254 := by decide +kernel
private theorem checked10 : rowCredit 10=94830188 := by decide +kernel
private theorem checked11 : rowCredit 11=0 := by decide +kernel
private theorem checked12 : rowCredit 12=0 := by decide +kernel
private theorem checked13 : rowCredit 13=0 := by decide +kernel
private theorem checked14 : rowCredit 14=0 := by decide +kernel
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

private def rowQuotes : Fin 29 → ℕ := ![35631854440, 28717892840, 22667510728, 17426840637, 12948412297, 9190286667, 6116066181, 3694198556, 1897704766, 704036254, 94830188, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem row_eq (i : Fin 29) : rowCredit i.val=rowQuotes i := by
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

private def rowQuote (i : ℕ) : ℕ :=
  if hi : i<29 then rowQuotes ⟨i,hi⟩ else 0

private theorem credit_exact :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 368 8 911 3648 1785 29 135 = 139089633554 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 29) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^3644 ≤ ((n+1)^2-1)^4)
    (cap : 3648≤ J) : (139089633554:ℝ)*1785*halfTableVolume n 368 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 368),halfTent n A m*refund (J:ℝ) 1785 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=368) (step:=8) (height:=911) (J₀:=3648) (Y:=1785)
    (rows:=29) (cols:=135) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 30 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 368 i=368+8*idx.val := by
        change endScore 368 i=368+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 368 i-368)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 368 i)=TerminalAlignedH911.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH911.table_sound (a:=3644) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H911
