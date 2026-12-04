import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableHighD3Stages.TerminalAlignedH1487
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual physical refund of the second terminal band. -/

namespace OppermannP2.D9Terminal.H1487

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
  if hi : (q-592)/8<31 then TerminalAlignedH1487.rows ⟨(q-592)/8,hi⟩ else (0,0)

private def lowerTails : Fin 31 → ℕ := ![
  packedLowerTail% MiddleQuarter536.row56, 5446,
  packedLowerTail% MiddleQuarter600.Seed.output, 5446,
  packedLowerTail% MiddleQuarter600.row8, 5446,
  packedLowerTail% MiddleQuarter600.row16, 5446,
  packedLowerTail% MiddleQuarter600.row24, 5446,
  packedLowerTail% MiddleQuarter600.row32, 5446,
  packedLowerTail% MiddleQuarter600.row40, 5446,
  packedLowerTail% MiddleQuarter600.row48, 5446,
  packedLowerTail% MiddleQuarter600.row56, 5446,
  packedLowerTail% HighQuarterSeed664.output, 5446,
  packedLowerTail% HighQuarterStride728From664.row8, 5446,
  packedLowerTail% HighQuarterStride728From664.row16, 5446,
  packedLowerTail% HighQuarterStride728From664.row24, 5446,
  packedLowerTail% HighQuarterStride728From664.row32, 5446,
  packedLowerTail% HighQuarterStride728From664.row40, 5446,
  packedLowerTail% HighQuarterStride728From664.row48, 5446,
  packedLowerTail% HighQuarterStride728From664.row56, 5446,
  packedLowerTail% HighQuarterStride728From664.output, 5446,
  packedLowerTail% HighQuarterStride792From664.row8, 5446,
  packedLowerTail% HighQuarterStride792From664.row16, 5446,
  packedLowerTail% HighQuarterStride792From664.row24, 5446,
  packedLowerTail% HighQuarterStride792From664.row32, 5446,
  packedLowerTail% HighQuarterStride792From664.row40, 5446,
  packedLowerTail% HighQuarterStride792From664.row48, 5446,
  packedLowerTail% HighQuarterStride792From664.row56, 5446,
  packedLowerTail% HighQuarterStride792From664.output, 5446,
  packedLowerTail% HighQuarterStride856From664.row8, 5446,
  packedLowerTail% HighQuarterStride856From664.row16, 5446,
  packedLowerTail% HighQuarterStride856From664.row24, 5446,
  packedLowerTail% HighQuarterStride856From664.row32, 5446,
  packedLowerTail% HighQuarterStride856From664.row40, 5446]

private theorem tails_checked (i : Fin 31) :
    drop (lane (TerminalAlignedH1487.rows i) false) 5446 = lowerTails i := by
  fin_cases i <;> rfl

private def lowerTail (q : ℕ) : ℕ :=
  if hi : (q-592)/8<31 then lowerTails ⟨(q-592)/8,hi⟩ else 0

private theorem lowerTail_checked (q : ℕ) : drop (lane (bank q) false) 5446 = lowerTail q := by
  unfold bank lowerTail
  split
  · exact tails_checked _
  · rfl

private def creditRead (q : ℕ) : Table := fun _ s => digit (lowerTail q) ((s+3)/4-5446)

private theorem credit_read_eq :
    D9Terminal.credit (fun q => expandQuarter (bank q)) 595 16 1487 5952 2916 30 112 =
      D9Terminal.credit creditRead 595 16 1487 5952 2916 30 112 := by
  apply D9Terminal.credit_congr _ _ (by decide)
  intro i hi j hj _
  let b := gridBox 595 16 i j
  have room : 5446 ≤ (b.address (offset 1487)+3)/4 := by
    unfold b QuarterRectangle.address gridBox endScore offset
    dsimp only
    omega
  dsimp only [b] at room
  simp only [creditRead,←lowerTail_checked,digit_drop,Nat.add_sub_of_le room,expandQuarter,HalfTable.Packed.read]

private def rowCredit (i : ℕ) : ℕ := ((List.range 112).map fun j =>
  if knownBox 595 16 1487 5952 2916 (i,j) then
    let b := gridBox 595 16 i j
    b.credit (creditRead b.leftEnd) (offset 1487) 595 5952 2916
  else 0).sum

private theorem checked0 : rowCredit 0=15704048945 := by decide +kernel
private theorem checked1 : rowCredit 1=22415010131 := by decide +kernel
private theorem checked2 : rowCredit 2=19703236347 := by decide +kernel
private theorem checked3 : rowCredit 3=17198214307 := by decide +kernel
private theorem checked4 : rowCredit 4=14891584079 := by decide +kernel
private theorem checked5 : rowCredit 5=12775604932 := by decide +kernel
private theorem checked6 : rowCredit 6=10843084977 := by decide +kernel
private theorem checked7 : rowCredit 7=9087391207 := by decide +kernel
private theorem checked8 : rowCredit 8=7502394675 := by decide +kernel
private theorem checked9 : rowCredit 9=6082439773 := by decide +kernel
private theorem checked10 : rowCredit 10=4822340279 := by decide +kernel
private theorem checked11 : rowCredit 11=3717342684 := by decide +kernel
private theorem checked12 : rowCredit 12=2763114005 := by decide +kernel
private theorem checked13 : rowCredit 13=1955725143 := by decide +kernel
private theorem checked14 : rowCredit 14=1291636495 := by decide +kernel
private theorem checked15 : rowCredit 15=767688818 := by decide +kernel
private theorem checked16 : rowCredit 16=381092553 := by decide +kernel
private theorem checked17 : rowCredit 17=129422275 := by decide +kernel
private theorem checked18 : rowCredit 18=10612875 := by decide +kernel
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

private def rowQuotes : Fin 30 → ℕ := ![15704048945, 22415010131, 19703236347, 17198214307, 14891584079, 12775604932, 10843084977, 9087391207, 7502394675, 6082439773, 4822340279, 3717342684, 2763114005, 1955725143, 1291636495, 767688818, 381092553, 129422275, 10612875, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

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
    D9Terminal.credit (fun q => expandQuarter (bank q)) 595 16 1487 5952 2916 30 112 = 152041984500 := by
  rw [credit_read_eq,credit_by_rows _ _ _ _ _ _ _ (by decide)]
  have read (i : ℕ) (hi : i∈range 30) : rowCredit i = rowQuote i := by
    have bound := mem_range.mp hi
    rw [rowQuote,dite_eq_left bound]
    exact row_eq ⟨i,bound⟩
  exact (sum_congr rfl read).trans (by decide +kernel)

theorem refund_read {n A J : ℕ} (hn : 2^48≤ n) (hA : 1≤ A) (score : 2^5948 ≤ ((n+1)^2-1)^4)
    (cap : 5952≤ J) : (152041984500:ℝ)*2916*halfTableVolume n 595 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 595),halfTent n A m*refund (J:ℝ) 2916 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have sum := D9Terminal.credit_sound (z:=595) (step:=16) (height:=1487) (J₀:=5952) (Y:=2916)
    (rows:=30) (cols:=112) theta ratio hn2 hA (by decide) (by decide) (by decide) (by decide) cap
    (fun q => expandQuarter (bank q)) (fun i hi => by
      let idx : Fin 31 := ⟨i+1,by omega⟩
      have scoreIdx : endScore 595 i=592+8*idx.val := by
        change endScore 595 i=592+8*(i+1)
        unfold endScore
        omega
      have address : (endScore 595 i-592)/8=idx.val := by rw [scoreIdx]; omega
      have read : bank (endScore 595 i)=TerminalAlignedH1487.rows idx := by
        simp only [bank,address,dite_eq_left idx.isLt,Fin.eta]
      rw [read,scoreIdx]
      exact TerminalAlignedH1487.table_sound (a:=5948) idx hn (by decide) score)
  rw [credit_exact] at sum
  exact_mod_cast sum

#print axioms credit_exact
#print axioms refund_read

end OppermannP2.D9Terminal.H1487
