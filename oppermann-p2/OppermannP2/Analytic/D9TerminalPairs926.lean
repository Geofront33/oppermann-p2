import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH926
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H926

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
  if hi : (q-368)/8<31 then TerminalAlignedH926.rows ⟨(q-368)/8,hi⟩ else (0,0)

private def lowerTails : Fin 31 → ℕ := ![
  packedLowerTail% MiddleQuarter344.row24, 6120,
  packedLowerTail% MiddleQuarter344.row32, 6120,
  packedLowerTail% MiddleQuarter344.row40, 6120,
  packedLowerTail% MiddleQuarter344.row48, 6120,
  packedLowerTail% MiddleQuarter344.row56, 6120,
  packedLowerTail% MiddleQuarter408.Seed.output, 6120,
  packedLowerTail% MiddleQuarter408.row8, 6120,
  packedLowerTail% MiddleQuarter408.row16, 6120,
  packedLowerTail% MiddleQuarter408.row24, 6120,
  packedLowerTail% MiddleQuarter408.row32, 6120,
  packedLowerTail% MiddleQuarter408.row40, 6120,
  packedLowerTail% MiddleQuarter408.row48, 6120,
  packedLowerTail% MiddleQuarter408.row56, 6120,
  packedLowerTail% MiddleQuarter472.Seed.output, 6120,
  packedLowerTail% MiddleQuarter472.row8, 6120,
  packedLowerTail% MiddleQuarter472.row16, 6120,
  packedLowerTail% MiddleQuarter472.row24, 6120,
  packedLowerTail% MiddleQuarter472.row32, 6120,
  packedLowerTail% MiddleQuarter472.row40, 6120,
  packedLowerTail% MiddleQuarter472.row48, 6120,
  packedLowerTail% MiddleQuarter472.row56, 6120,
  packedLowerTail% MiddleQuarter536.Seed.output, 6120,
  packedLowerTail% MiddleQuarter536.row8, 6120,
  packedLowerTail% MiddleQuarter536.row16, 6120,
  packedLowerTail% MiddleQuarter536.row24, 6120,
  packedLowerTail% MiddleQuarter536.row32, 6120,
  packedLowerTail% MiddleQuarter536.row40, 6120,
  packedLowerTail% MiddleQuarter536.row48, 6120,
  packedLowerTail% MiddleQuarter536.row56, 6120,
  packedLowerTail% MiddleQuarter600.Seed.output, 6120,
  packedLowerTail% MiddleQuarter600.row8, 6120]

private theorem tails_checked (i : Fin 31) :
    drop (lane (TerminalAlignedH926.rows i) false) 6120 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-368)/8<31 then lowerTails ⟨(q-368)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 6120 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-6120)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 374 8 926 3708 1812 30 139 =
      D9Terminal.credit creditRead 374 8 926 3708 1812 30 139 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 374 8 i j
  have room : 6120 ≤ (b.address (offset 926)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 139).map fun j =>
  if knownBox 374 8 926 3708 1812 (i,j) then
    let b := gridBox 374 8 i j
    b.credit (creditRead b.leftEnd) (offset 926) 374 3708 1812
  else 0).sum

private theorem checked0 : rowCredit 0=9952301340 := by decide +kernel
private theorem checked1 : rowCredit 1=33520500507 := by decide +kernel
private theorem checked2 : rowCredit 2=26995629278 := by decide +kernel
private theorem checked3 : rowCredit 3=21284601603 := by decide +kernel
private theorem checked4 : rowCredit 4=16338145173 := by decide +kernel
private theorem checked5 : rowCredit 5=12112437506 := by decide +kernel
private theorem checked6 : rowCredit 6=8569205936 := by decide +kernel
private theorem checked7 : rowCredit 7=5674935846 := by decide +kernel
private theorem checked8 : rowCredit 8=3400559349 := by decide +kernel
private theorem checked9 : rowCredit 9=1721324263 := by decide +kernel
private theorem checked10 : rowCredit 10=616468113 := by decide +kernel
private theorem checked11 : rowCredit 11=69119033 := by decide +kernel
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
private theorem checked29 : rowCredit 29=0 := by decide +kernel

private def rowQuotes : Fin 30 → ℕ := ![9952301340, 33520500507, 26995629278, 21284601603, 16338145173, 12112437506, 8569205936, 5674935846, 3400559349, 1721324263, 616468113, 69119033, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 374 8 926 3708 1812 30 139 = 140255227947 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 30) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^3704 ≤ ((n+1)^2-1)^4)
    (cap : 3708≤ J) : (140255227947:ℝ)*1812*halfTableVolume n 374 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 1812 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=374) (step:=8) (height:=926) (J₀:=3708) (Y:=1812)
    (rows:=30) (cols:=139) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 31 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 374 i=368+8*idx.val := by
        change endScore 374 i=368+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 374 i-368)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 374 i)=TerminalAlignedH926.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH926.table_sound (a:=3704) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H926
