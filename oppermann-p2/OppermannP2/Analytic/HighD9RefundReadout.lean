import OppermannP2.Analytic.HighD9StrideReadout
import OppermannP2.Analytic.HighD9RefundStrip
import OppermannP2.HalfTableHighD3RefundPilot

/-! Read the two lower pilot heights from the checked quarter tables. -/

namespace OppermannP2.HighD9NoPsi

open Finset DyadicBandNoPairs
open HalfTable (Bounds quarterPrefix scale)
open HalfTable.Packed (Rows read lane expandQuarter runQuarter4_sound)
open HalfTable.Packed.HighReadout
open LegendreP2.FiniteSieve.SimdWords (digit drop digit_drop)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 16000

private noncomputable abbrev mainTable := HalfTable.Packed.HighD3QuarterStride.output
private noncomputable abbrev pairTable := HalfTable.Packed.HighD3RefundPilot.output

theorem refund_table_sound {n A a : ℕ} (large : 2^48 ≤ n) (master : a ≤ 14432)
    (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix 1440) (expandQuarter pairTable) := by
  have seed := HalfTable.Packed.HighD3QuarterStride.table_sound_at (n:=n) (A:=A) (a:=a)
    large master height
  exact runQuarter4_sound (e:=7228) (start:=1436) (count:=4)
    (w:=mainTable) (r:=pairTable) (by decide) seed HalfTable.Packed.HighD3RefundPilot.checked

def stripWordOfTail (tail s j count : ℕ) : ℕ :=
  ((List.range count).map (fun i =>
    FineD9.rangePairCreditWord (fun _ address => digit tail ((address+3)/4-(s/4+2884)))
      16 s Z j Y 5744 (stripRight i))).sum

theorem stripWord_eq {w : Rows} {s j count tail : ℕ} (hs : 4∣s)
    (ht : drop (lane w false) (s/4+2884) = tail) :
    stripWord (expandQuarter w) s j count = stripWordOfTail tail s j count := by
  unfold stripWord stripWordOfTail
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,←ht]
  apply sum_congr rfl
  intro i _
  have first : s/4+2884 ≤ (FineD9.rangePairAddress 16 s 5744 (stripRight i)+3)/4 := by
    unfold FineD9.rangePairAddress stripRight
    omega
  simp only [FineD9.rangePairCreditWord,expandQuarter,HalfTable.Packed.read,digit_drop,
    Nat.add_sub_of_le first]

private def rough3590Digit : ℕ := packedLowerDigit% mainTable, 40
private def rough3589Digit : ℕ := packedLowerDigit% mainTable, 42
private def top3590Tail : ℕ := packedUpperTail% mainTable, 7020
private def top3589Tail : ℕ := packedUpperTail% mainTable, 7022
private def credit3590Tail : ℕ := packedLowerTail% pairTable, 2924
private def credit3589Tail : ℕ := packedLowerTail% pairTable, 2926

theorem rough3590_read : scale-expandQuarter mainTable false 160 = scale-rough3590Digit := by
  have eq : expandQuarter mainTable false 160 = rough3590Digit := rfl
  rw [eq]

theorem rough3589_read : scale-expandQuarter mainTable false 168 = scale-rough3589Digit := by
  have eq : expandQuarter mainTable false 168 = rough3589Digit := rfl
  rw [eq]

theorem top3590_read : topLaneAt 160 (expandQuarter mainTable) = topFrom4 top3590Tail := by
  have eq : drop (lane mainTable true) (40+split) = top3590Tail := rfl
  exact top_eq_from4 (by decide) eq

theorem top3589_read : topLaneAt 168 (expandQuarter mainTable) = topFrom4 top3589Tail := by
  have eq : drop (lane mainTable true) (42+split) = top3589Tail := rfl
  exact top_eq_from4 (by decide) eq

theorem credit3590_read (count : ℕ) :
    stripWord (expandQuarter pairTable) 160 14364 count = stripWordOfTail credit3590Tail 160 14364 count := by
  have eq : drop (lane pairTable false) (160/4+2884) = credit3590Tail := rfl
  exact stripWord_eq (by decide) eq

theorem credit3589_read (count : ℕ) :
    stripWord (expandQuarter pairTable) 168 14360 count = stripWordOfTail credit3589Tail 168 14360 count := by
  have eq : drop (lane pairTable false) (168/4+2884) = credit3589Tail := rfl
  exact stripWord_eq (by decide) eq

#print axioms refund_table_sound
#print axioms credit3590_read
#print axioms credit3589_read

end OppermannP2.HighD9NoPsi
