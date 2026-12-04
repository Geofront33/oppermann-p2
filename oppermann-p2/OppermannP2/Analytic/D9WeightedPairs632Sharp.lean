import OppermannP2.Analytic.D9UnitPairsEarly

/-! Sparse unit cofactor refunds for a weighted opening. -/

namespace OppermannP2.D9Terminal.H632Sharp

open Finset SievePointwise FineD9 UnitPairsEarly
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2531 (i : ℕ) : ℕ := #[227, 223, 219, 215, 211, 207, 203, 199, 195, 191, 187, 183, 179, 175, 171, 167, 163, 159, 155, 151, 147, 143, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3][i]?.getD 0
private def selected2531 (i : ℕ) : ℕ := rowCredit 264 2531 2532 1239 (min 227 (prefix2531 i)) i

private theorem chunk2531_0 : ((List.range' 0 4).map selected2531).sum=22045596839 := by
  decide +kernel

private theorem paid2531_4 : (∑ i∈Ico 0 4,selected2531 i)=22045596839 :=
  @UnitPairs282.append_credit selected2531 0 0 4 0 22045596839 (by decide) (by simp only [Ico_self,sum_empty]) chunk2531_0

private theorem chunk2531_4 : ((List.range' 4 4).map selected2531).sum=18741559570 := by
  decide +kernel

private theorem paid2531_8 : (∑ i∈Ico 0 8,selected2531 i)=40787156409 :=
  @UnitPairs282.append_credit selected2531 0 4 4 22045596839 18741559570 (by decide) paid2531_4 chunk2531_4

private theorem chunk2531_8 : ((List.range' 8 4).map selected2531).sum=15746413666 := by
  decide +kernel

private theorem paid2531_12 : (∑ i∈Ico 0 12,selected2531 i)=56533570075 :=
  @UnitPairs282.append_credit selected2531 0 8 4 40787156409 15746413666 (by decide) paid2531_8 chunk2531_8

private theorem chunk2531_12 : ((List.range' 12 4).map selected2531).sum=13046491693 := by
  decide +kernel

private theorem paid2531_16 : (∑ i∈Ico 0 16,selected2531 i)=69580061768 :=
  @UnitPairs282.append_credit selected2531 0 12 4 56533570075 13046491693 (by decide) paid2531_12 chunk2531_12

private theorem chunk2531_16 : ((List.range' 16 4).map selected2531).sum=10629976309 := by
  decide +kernel

private theorem paid2531_20 : (∑ i∈Ico 0 20,selected2531 i)=80210038077 :=
  @UnitPairs282.append_credit selected2531 0 16 4 69580061768 10629976309 (by decide) paid2531_16 chunk2531_16

private theorem chunk2531_20 : ((List.range' 20 4).map selected2531).sum=8485167096 := by
  decide +kernel

private theorem paid2531_24 : (∑ i∈Ico 0 24,selected2531 i)=88695205173 :=
  @UnitPairs282.append_credit selected2531 0 20 4 80210038077 8485167096 (by decide) paid2531_20 chunk2531_20

private theorem chunk2531_24 : ((List.range' 24 4).map selected2531).sum=6601847630 := by
  decide +kernel

private theorem paid2531_28 : (∑ i∈Ico 0 28,selected2531 i)=95297052803 :=
  @UnitPairs282.append_credit selected2531 0 24 4 88695205173 6601847630 (by decide) paid2531_24 chunk2531_24

private theorem chunk2531_28 : ((List.range' 28 4).map selected2531).sum=4970634279 := by
  decide +kernel

private theorem paid2531_32 : (∑ i∈Ico 0 32,selected2531 i)=100267687082 :=
  @UnitPairs282.append_credit selected2531 0 28 4 95297052803 4970634279 (by decide) paid2531_28 chunk2531_28

private theorem chunk2531_32 : ((List.range' 32 4).map selected2531).sum=3583320580 := by
  decide +kernel

private theorem paid2531_36 : (∑ i∈Ico 0 36,selected2531 i)=103851007662 :=
  @UnitPairs282.append_credit selected2531 0 32 4 100267687082 3583320580 (by decide) paid2531_32 chunk2531_32

private theorem chunk2531_36 : ((List.range' 36 4).map selected2531).sum=2432137899 := by
  decide +kernel

private theorem paid2531_40 : (∑ i∈Ico 0 40,selected2531 i)=106283145561 :=
  @UnitPairs282.append_credit selected2531 0 36 4 103851007662 2432137899 (by decide) paid2531_36 chunk2531_36

private theorem chunk2531_40 : ((List.range' 40 4).map selected2531).sum=1510560110 := by
  decide +kernel

private theorem paid2531_44 : (∑ i∈Ico 0 44,selected2531 i)=107793705671 :=
  @UnitPairs282.append_credit selected2531 0 40 4 106283145561 1510560110 (by decide) paid2531_40 chunk2531_40

private theorem chunk2531_44 : ((List.range' 44 4).map selected2531).sum=812699525 := by
  decide +kernel

private theorem paid2531_48 : (∑ i∈Ico 0 48,selected2531 i)=108606405196 :=
  @UnitPairs282.append_credit selected2531 0 44 4 107793705671 812699525 (by decide) paid2531_44 chunk2531_44

private theorem chunk2531_48 : ((List.range' 48 4).map selected2531).sum=333421385 := by
  decide +kernel

private theorem paid2531_52 : (∑ i∈Ico 0 52,selected2531 i)=108939826581 :=
  @UnitPairs282.append_credit selected2531 0 48 4 108606405196 333421385 (by decide) paid2531_48 chunk2531_48

private theorem chunk2531_52 : ((List.range' 52 4).map selected2531).sum=68453372 := by
  decide +kernel

private theorem paid2531_56 : (∑ i∈Ico 0 56,selected2531 i)=109008279953 :=
  @UnitPairs282.append_credit selected2531 0 52 4 108939826581 68453372 (by decide) paid2531_52 chunk2531_52

private theorem chunk2531_56 : ((List.range' 56 1).map selected2531).sum=476857 := by
  decide +kernel

private theorem paid2531_57 : (∑ i∈Ico 0 57,selected2531 i)=109008756810 :=
  @UnitPairs282.append_credit selected2531 0 56 1 109008279953 476857 (by decide) paid2531_56 chunk2531_56

theorem refund2531 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2531≤((n+1)^2-1)^4) (higher : 2532≤J) :
    (109008756810:ℝ)*1239*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1239 m :=
  @refund_from_read n A 264 2531 2532 J 1239 57 227 109008756810 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2531 2532 1239 57 227 prefix2531
      change (∑ i∈Ico 0 57,selected2531 i) ≤ _ at bound
      rwa [paid2531_57] at bound)

#print axioms refund2531

end OppermannP2.D9Terminal.H632Sharp
