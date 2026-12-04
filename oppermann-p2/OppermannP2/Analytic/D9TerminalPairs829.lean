import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH829
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H829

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
  if hi : (q-336)/8<64 then TerminalAlignedH829.rows ⟨(q-336)/8,hi⟩ else (0,0)

private def lowerTails : Fin 64 → ℕ := ![
  packedLowerTail% MiddleQuarter280.row56, 6250,
  packedLowerTail% MiddleQuarter344.Seed.output, 6250,
  packedLowerTail% MiddleQuarter344.row8, 6250,
  packedLowerTail% MiddleQuarter344.row16, 6250,
  packedLowerTail% MiddleQuarter344.row24, 6250,
  packedLowerTail% MiddleQuarter344.row32, 6250,
  packedLowerTail% MiddleQuarter344.row40, 6250,
  packedLowerTail% MiddleQuarter344.row48, 6250,
  packedLowerTail% MiddleQuarter344.row56, 6250,
  packedLowerTail% MiddleQuarter408.Seed.output, 6250,
  packedLowerTail% MiddleQuarter408.row8, 6250,
  packedLowerTail% MiddleQuarter408.row16, 6250,
  packedLowerTail% MiddleQuarter408.row24, 6250,
  packedLowerTail% MiddleQuarter408.row32, 6250,
  packedLowerTail% MiddleQuarter408.row40, 6250,
  packedLowerTail% MiddleQuarter408.row48, 6250,
  packedLowerTail% MiddleQuarter408.row56, 6250,
  packedLowerTail% MiddleQuarter472.Seed.output, 6250,
  packedLowerTail% MiddleQuarter472.row8, 6250,
  packedLowerTail% MiddleQuarter472.row16, 6250,
  packedLowerTail% MiddleQuarter472.row24, 6250,
  packedLowerTail% MiddleQuarter472.row32, 6250,
  packedLowerTail% MiddleQuarter472.row40, 6250,
  packedLowerTail% MiddleQuarter472.row48, 6250,
  packedLowerTail% MiddleQuarter472.row56, 6250,
  packedLowerTail% MiddleQuarter536.Seed.output, 6250,
  packedLowerTail% MiddleQuarter536.row8, 6250,
  packedLowerTail% MiddleQuarter536.row16, 6250,
  packedLowerTail% MiddleQuarter536.row24, 6250,
  packedLowerTail% MiddleQuarter536.row32, 6250,
  packedLowerTail% MiddleQuarter536.row40, 6250,
  packedLowerTail% MiddleQuarter536.row48, 6250,
  packedLowerTail% MiddleQuarter536.row56, 6250,
  packedLowerTail% MiddleQuarter600.Seed.output, 6250,
  packedLowerTail% MiddleQuarter600.row8, 6250,
  packedLowerTail% MiddleQuarter600.row16, 6250,
  packedLowerTail% MiddleQuarter600.row24, 6250,
  packedLowerTail% MiddleQuarter600.row32, 6250,
  packedLowerTail% MiddleQuarter600.row40, 6250,
  packedLowerTail% MiddleQuarter600.row48, 6250,
  packedLowerTail% MiddleQuarter600.row56, 6250,
  packedLowerTail% HighQuarterSeed664.output, 6250,
  packedLowerTail% HighQuarterStride728From664.row8, 6250,
  packedLowerTail% HighQuarterStride728From664.row16, 6250,
  packedLowerTail% HighQuarterStride728From664.row24, 6250,
  packedLowerTail% HighQuarterStride728From664.row32, 6250,
  packedLowerTail% HighQuarterStride728From664.row40, 6250,
  packedLowerTail% HighQuarterStride728From664.row48, 6250,
  packedLowerTail% HighQuarterStride728From664.row56, 6250,
  packedLowerTail% HighQuarterStride728From664.output, 6250,
  packedLowerTail% HighQuarterStride792From664.row8, 6250,
  packedLowerTail% HighQuarterStride792From664.row16, 6250,
  packedLowerTail% HighQuarterStride792From664.row24, 6250,
  packedLowerTail% HighQuarterStride792From664.row32, 6250,
  packedLowerTail% HighQuarterStride792From664.row40, 6250,
  packedLowerTail% HighQuarterStride792From664.row48, 6250,
  packedLowerTail% HighQuarterStride792From664.row56, 6250,
  packedLowerTail% HighQuarterStride792From664.output, 6250,
  packedLowerTail% HighQuarterStride856From664.row8, 6250,
  packedLowerTail% HighQuarterStride856From664.row16, 6250,
  packedLowerTail% HighQuarterStride856From664.row24, 6250,
  packedLowerTail% HighQuarterStride856From664.row32, 6250,
  packedLowerTail% HighQuarterStride856From664.row40, 6250,
  packedLowerTail% HighQuarterStride856From664.row48, 6250]

private theorem tails_checked (i : Fin 64) :
    drop (lane (TerminalAlignedH829.rows i) false) 6250 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-336)/8<64 then lowerTails ⟨(q-336)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 6250 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-6250)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 336 8 829 3320 1628 63 123 =
      D9Terminal.credit creditRead 336 8 829 3320 1628 63 123 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 336 8 i j
  have room : 6250 ≤ (b.address (offset 829)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 123).map fun j =>
  if knownBox 336 8 829 3320 1628 (i,j) then
    let b := gridBox 336 8 i j
    b.credit (creditRead b.leftEnd) (offset 829) 336 3320 1628
  else 0).sum

private theorem checked0 : rowCredit 0=37434696730 := by decide +kernel
private theorem checked1 : rowCredit 1=29388720344 := by decide +kernel
private theorem checked2 : rowCredit 2=22460113895 := by decide +kernel
private theorem checked3 : rowCredit 3=16574238532 := by decide +kernel
private theorem checked4 : rowCredit 4=11665634698 := by decide +kernel
private theorem checked5 : rowCredit 5=7678022780 := by decide +kernel
private theorem checked6 : rowCredit 6=4562966065 := by decide +kernel
private theorem checked7 : rowCredit 7=2279619054 := by decide +kernel
private theorem checked8 : rowCredit 8=794163812 := by decide +kernel
private theorem checked9 : rowCredit 9=79489314 := by decide +kernel
private theorem checked10 : rowCredit 10=0 := by decide +kernel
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
private theorem checked29 : rowCredit 29=0 := by decide +kernel
private theorem checked30 : rowCredit 30=0 := by decide +kernel
private theorem checked31 : rowCredit 31=0 := by decide +kernel
private theorem checked32 : rowCredit 32=0 := by decide +kernel
private theorem checked33 : rowCredit 33=0 := by decide +kernel
private theorem checked34 : rowCredit 34=0 := by decide +kernel
private theorem checked35 : rowCredit 35=0 := by decide +kernel
private theorem checked36 : rowCredit 36=0 := by decide +kernel
private theorem checked37 : rowCredit 37=0 := by decide +kernel
private theorem checked38 : rowCredit 38=0 := by decide +kernel
private theorem checked39 : rowCredit 39=0 := by decide +kernel
private theorem checked40 : rowCredit 40=0 := by decide +kernel
private theorem checked41 : rowCredit 41=0 := by decide +kernel
private theorem checked42 : rowCredit 42=0 := by decide +kernel
private theorem checked43 : rowCredit 43=0 := by decide +kernel
private theorem checked44 : rowCredit 44=0 := by decide +kernel
private theorem checked45 : rowCredit 45=0 := by decide +kernel
private theorem checked46 : rowCredit 46=0 := by decide +kernel
private theorem checked47 : rowCredit 47=0 := by decide +kernel
private theorem checked48 : rowCredit 48=0 := by decide +kernel
private theorem checked49 : rowCredit 49=0 := by decide +kernel
private theorem checked50 : rowCredit 50=0 := by decide +kernel
private theorem checked51 : rowCredit 51=0 := by decide +kernel
private theorem checked52 : rowCredit 52=0 := by decide +kernel
private theorem checked53 : rowCredit 53=0 := by decide +kernel
private theorem checked54 : rowCredit 54=0 := by decide +kernel
private theorem checked55 : rowCredit 55=0 := by decide +kernel
private theorem checked56 : rowCredit 56=0 := by decide +kernel
private theorem checked57 : rowCredit 57=0 := by decide +kernel
private theorem checked58 : rowCredit 58=0 := by decide +kernel
private theorem checked59 : rowCredit 59=0 := by decide +kernel
private theorem checked60 : rowCredit 60=0 := by decide +kernel
private theorem checked61 : rowCredit 61=0 := by decide +kernel
private theorem checked62 : rowCredit 62=0 := by decide +kernel

private def rowQuotes : Fin 63 → ℕ := ![37434696730, 29388720344, 22460113895, 16574238532, 11665634698, 7678022780, 4562966065, 2279619054, 794163812, 79489314, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem row_eq (i : Fin 63) : rowCredit i.val=rowQuotes i := by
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
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33
  · exact checked34
  · exact checked35
  · exact checked36
  · exact checked37
  · exact checked38
  · exact checked39
  · exact checked40
  · exact checked41
  · exact checked42
  · exact checked43
  · exact checked44
  · exact checked45
  · exact checked46
  · exact checked47
  · exact checked48
  · exact checked49
  · exact checked50
  · exact checked51
  · exact checked52
  · exact checked53
  · exact checked54
  · exact checked55
  · exact checked56
  · exact checked57
  · exact checked58
  · exact checked59
  · exact checked60
  · exact checked61
  · exact checked62

private def rowQuote (i : ℕ) : ℕ :=
  if hi : i<63 then rowQuotes ⟨i,hi⟩ else 0

private theorem credit_exact :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 336 8 829 3320 1628 63 123 = 132917665224 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 63) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^3316 ≤ ((n+1)^2-1)^4)
    (cap : 3320≤ J) : (132917665224:ℝ)*1628*halfTableVolume n 336 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 336),halfTent n A m*refund (J:ℝ) 1628 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=336) (step:=8) (height:=829) (J₀:=3320) (Y:=1628)
    (rows:=63) (cols:=123) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 64 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 336 i=336+8*idx.val := by
        change endScore 336 i=336+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 336 i-336)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 336 i)=TerminalAlignedH829.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH829.table_sound (a:=3316) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H829
