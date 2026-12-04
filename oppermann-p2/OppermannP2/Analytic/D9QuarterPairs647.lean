import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H647

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2588 (i : ℕ) : ℕ := #[184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2588 (i : ℕ) : ℕ := rowCredit 2588 2589 1262 (min 737 (prefix2588 i)) i

private theorem chunk2588_0 : ((List.range' 0 4).map selected2588).sum=13647890238 := by
  decide +kernel

private theorem paid2588_4 : (∑ i∈Ico 0 4,selected2588 i)=13647890238 :=
  @append_credit selected2588 0 0 4 0 13647890238 (by decide) (by simp only [Ico_self,sum_empty]) chunk2588_0

private theorem chunk2588_4 : ((List.range' 4 4).map selected2588).sum=11185796996 := by
  decide +kernel

private theorem paid2588_8 : (∑ i∈Ico 0 8,selected2588 i)=24833687234 :=
  @append_credit selected2588 0 4 4 13647890238 11185796996 (by decide) paid2588_4 chunk2588_4

private theorem chunk2588_8 : ((List.range' 8 4).map selected2588).sum=8993105548 := by
  decide +kernel

private theorem paid2588_12 : (∑ i∈Ico 0 12,selected2588 i)=33826792782 :=
  @append_credit selected2588 0 8 4 24833687234 8993105548 (by decide) paid2588_8 chunk2588_8

private theorem chunk2588_12 : ((List.range' 12 4).map selected2588).sum=7059405803 := by
  decide +kernel

private theorem paid2588_16 : (∑ i∈Ico 0 16,selected2588 i)=40886198585 :=
  @append_credit selected2588 0 12 4 33826792782 7059405803 (by decide) paid2588_12 chunk2588_12

private theorem chunk2588_16 : ((List.range' 16 4).map selected2588).sum=5376000046 := by
  decide +kernel

private theorem paid2588_20 : (∑ i∈Ico 0 20,selected2588 i)=46262198631 :=
  @append_credit selected2588 0 16 4 40886198585 5376000046 (by decide) paid2588_16 chunk2588_16

private theorem chunk2588_20 : ((List.range' 20 4).map selected2588).sum=3934695748 := by
  decide +kernel

private theorem paid2588_24 : (∑ i∈Ico 0 24,selected2588 i)=50196894379 :=
  @append_credit selected2588 0 20 4 46262198631 3934695748 (by decide) paid2588_20 chunk2588_20

private theorem chunk2588_24 : ((List.range' 24 4).map selected2588).sum=2727859495 := by
  decide +kernel

private theorem paid2588_28 : (∑ i∈Ico 0 28,selected2588 i)=52924753874 :=
  @append_credit selected2588 0 24 4 50196894379 2727859495 (by decide) paid2588_24 chunk2588_24

private theorem chunk2588_28 : ((List.range' 28 4).map selected2588).sum=1749054026 := by
  decide +kernel

private theorem paid2588_32 : (∑ i∈Ico 0 32,selected2588 i)=54673807900 :=
  @append_credit selected2588 0 28 4 52924753874 1749054026 (by decide) paid2588_28 chunk2588_28

private theorem chunk2588_32 : ((List.range' 32 4).map selected2588).sum=992447391 := by
  decide +kernel

private theorem paid2588_36 : (∑ i∈Ico 0 36,selected2588 i)=55666255291 :=
  @append_credit selected2588 0 32 4 54673807900 992447391 (by decide) paid2588_32 chunk2588_32

private theorem chunk2588_36 : ((List.range' 36 4).map selected2588).sum=452917533 := by
  decide +kernel

private theorem paid2588_40 : (∑ i∈Ico 0 40,selected2588 i)=56119172824 :=
  @append_credit selected2588 0 36 4 55666255291 452917533 (by decide) paid2588_36 chunk2588_36

private theorem chunk2588_40 : ((List.range' 40 4).map selected2588).sum=126156037 := by
  decide +kernel

private theorem paid2588_44 : (∑ i∈Ico 0 44,selected2588 i)=56245328861 :=
  @append_credit selected2588 0 40 4 56119172824 126156037 (by decide) paid2588_40 chunk2588_40

private theorem chunk2588_44 : ((List.range' 44 4).map selected2588).sum=6026945 := by
  decide +kernel

private theorem paid2588_48 : (∑ i∈Ico 0 48,selected2588 i)=56251355806 :=
  @append_credit selected2588 0 44 4 56245328861 6026945 (by decide) paid2588_44 chunk2588_44

private theorem chunk2588_48 : ((List.range' 48 4).map selected2588).sum=0 := by
  decide +kernel

private theorem paid2588_52 : (∑ i∈Ico 0 52,selected2588 i)=56251355806 :=
  @append_credit selected2588 0 48 4 56251355806 0 (by decide) paid2588_48 chunk2588_48

private theorem chunk2588_52 : ((List.range' 52 4).map selected2588).sum=0 := by
  decide +kernel

private theorem paid2588_56 : (∑ i∈Ico 0 56,selected2588 i)=56251355806 :=
  @append_credit selected2588 0 52 4 56251355806 0 (by decide) paid2588_52 chunk2588_52

private theorem chunk2588_56 : ((List.range' 56 4).map selected2588).sum=0 := by
  decide +kernel

private theorem paid2588_60 : (∑ i∈Ico 0 60,selected2588 i)=56251355806 :=
  @append_credit selected2588 0 56 4 56251355806 0 (by decide) paid2588_56 chunk2588_56

private theorem chunk2588_60 : ((List.range' 60 4).map selected2588).sum=0 := by
  decide +kernel

private theorem paid2588_64 : (∑ i∈Ico 0 64,selected2588 i)=56251355806 :=
  @append_credit selected2588 0 60 4 56251355806 0 (by decide) paid2588_60 chunk2588_60

private theorem chunk2588_64 : ((List.range' 64 4).map selected2588).sum=0 := by
  decide +kernel

private theorem paid2588_68 : (∑ i∈Ico 0 68,selected2588 i)=56251355806 :=
  @append_credit selected2588 0 64 4 56251355806 0 (by decide) paid2588_64 chunk2588_64

private theorem chunk2588_68 : ((List.range' 68 4).map selected2588).sum=0 := by
  decide +kernel

private theorem paid2588_72 : (∑ i∈Ico 0 72,selected2588 i)=56251355806 :=
  @append_credit selected2588 0 68 4 56251355806 0 (by decide) paid2588_68 chunk2588_68

private theorem chunk2588_72 : ((List.range' 72 4).map selected2588).sum=0 := by
  decide +kernel

private theorem paid2588_76 : (∑ i∈Ico 0 76,selected2588 i)=56251355806 :=
  @append_credit selected2588 0 72 4 56251355806 0 (by decide) paid2588_72 chunk2588_72

private theorem chunk2588_76 : ((List.range' 76 4).map selected2588).sum=0 := by
  decide +kernel

private theorem paid2588_80 : (∑ i∈Ico 0 80,selected2588 i)=56251355806 :=
  @append_credit selected2588 0 76 4 56251355806 0 (by decide) paid2588_76 chunk2588_76

private theorem chunk2588_80 : ((List.range' 80 4).map selected2588).sum=0 := by
  decide +kernel

private theorem paid2588_84 : (∑ i∈Ico 0 84,selected2588 i)=56251355806 :=
  @append_credit selected2588 0 80 4 56251355806 0 (by decide) paid2588_80 chunk2588_80

private theorem chunk2588_84 : ((List.range' 84 4).map selected2588).sum=0 := by
  decide +kernel

private theorem paid2588_88 : (∑ i∈Ico 0 88,selected2588 i)=56251355806 :=
  @append_credit selected2588 0 84 4 56251355806 0 (by decide) paid2588_84 chunk2588_84

private theorem chunk2588_88 : ((List.range' 88 4).map selected2588).sum=0 := by
  decide +kernel

private theorem paid2588_92 : (∑ i∈Ico 0 92,selected2588 i)=56251355806 :=
  @append_credit selected2588 0 88 4 56251355806 0 (by decide) paid2588_88 chunk2588_88

private theorem chunk2588_92 : ((List.range' 92 4).map selected2588).sum=0 := by
  decide +kernel

private theorem paid2588_96 : (∑ i∈Ico 0 96,selected2588 i)=56251355806 :=
  @append_credit selected2588 0 92 4 56251355806 0 (by decide) paid2588_92 chunk2588_92

private theorem chunk2588_96 : ((List.range' 96 4).map selected2588).sum=0 := by
  decide +kernel

private theorem paid2588_100 : (∑ i∈Ico 0 100,selected2588 i)=56251355806 :=
  @append_credit selected2588 0 96 4 56251355806 0 (by decide) paid2588_96 chunk2588_96

private theorem chunk2588_100 : ((List.range' 100 2).map selected2588).sum=0 := by
  decide +kernel

private theorem paid2588_102 : (∑ i∈Ico 0 102,selected2588 i)=56251355806 :=
  @append_credit selected2588 0 100 2 56251355806 0 (by decide) paid2588_100 chunk2588_100

theorem refund2588 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2588≤((n+1)^2-1)^4) (higher : 2589≤J) :
    (56251355806:ℝ)*1262*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1262 m :=
  @refund_from_read n A 2588 2589 J 1262 737 56251355806 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2588 2589 1262 737 prefix2588
      change (∑ i∈Ico 0 102,selected2588 i) ≤ _ at bound
      rwa [paid2588_102] at bound)

#print axioms refund2588

private def prefix2592 (i : ℕ) : ℕ := #[186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 14, 10, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2592 (i : ℕ) : ℕ := rowCredit 2592 2593 1262 (min 739 (prefix2592 i)) i

private theorem chunk2592_0 : ((List.range' 0 4).map selected2592).sum=13948107899 := by
  decide +kernel

private theorem paid2592_4 : (∑ i∈Ico 0 4,selected2592 i)=13948107899 :=
  @append_credit selected2592 0 0 4 0 13948107899 (by decide) (by simp only [Ico_self,sum_empty]) chunk2592_0

private theorem chunk2592_4 : ((List.range' 4 4).map selected2592).sum=11456767917 := by
  decide +kernel

private theorem paid2592_8 : (∑ i∈Ico 0 8,selected2592 i)=25404875816 :=
  @append_credit selected2592 0 4 4 13948107899 11456767917 (by decide) paid2592_4 chunk2592_4

private theorem chunk2592_8 : ((List.range' 8 4).map selected2592).sum=9235474391 := by
  decide +kernel

private theorem paid2592_12 : (∑ i∈Ico 0 12,selected2592 i)=34640350207 :=
  @append_credit selected2592 0 8 4 25404875816 9235474391 (by decide) paid2592_8 chunk2592_8

private theorem chunk2592_12 : ((List.range' 12 4).map selected2592).sum=7273742405 := by
  decide +kernel

private theorem paid2592_16 : (∑ i∈Ico 0 16,selected2592 i)=41914092612 :=
  @append_credit selected2592 0 12 4 34640350207 7273742405 (by decide) paid2592_12 chunk2592_12

private theorem chunk2592_16 : ((List.range' 16 4).map selected2592).sum=5562821066 := by
  decide +kernel

private theorem paid2592_20 : (∑ i∈Ico 0 20,selected2592 i)=47476913678 :=
  @append_credit selected2592 0 16 4 41914092612 5562821066 (by decide) paid2592_16 chunk2592_16

private theorem chunk2592_20 : ((List.range' 20 4).map selected2592).sum=4094458237 := by
  decide +kernel

private theorem paid2592_24 : (∑ i∈Ico 0 24,selected2592 i)=51571371915 :=
  @append_credit selected2592 0 20 4 47476913678 4094458237 (by decide) paid2592_20 chunk2592_20

private theorem chunk2592_24 : ((List.range' 24 4).map selected2592).sum=2860948885 := by
  decide +kernel

private theorem paid2592_28 : (∑ i∈Ico 0 28,selected2592 i)=54432320800 :=
  @append_credit selected2592 0 24 4 51571371915 2860948885 (by decide) paid2592_24 chunk2592_24

private theorem chunk2592_28 : ((List.range' 28 4).map selected2592).sum=1855798421 := by
  decide +kernel

private theorem paid2592_32 : (∑ i∈Ico 0 32,selected2592 i)=56288119221 :=
  @append_credit selected2592 0 28 4 54432320800 1855798421 (by decide) paid2592_28 chunk2592_28

private theorem chunk2592_32 : ((List.range' 32 4).map selected2592).sum=1073112033 := by
  decide +kernel

private theorem paid2592_36 : (∑ i∈Ico 0 36,selected2592 i)=57361231254 :=
  @append_credit selected2592 0 32 4 56288119221 1073112033 (by decide) paid2592_32 chunk2592_32

private theorem chunk2592_36 : ((List.range' 36 4).map selected2592).sum=507698900 := by
  decide +kernel

private theorem paid2592_40 : (∑ i∈Ico 0 40,selected2592 i)=57868930154 :=
  @append_credit selected2592 0 36 4 57361231254 507698900 (by decide) paid2592_36 chunk2592_36

private theorem chunk2592_40 : ((List.range' 40 4).map selected2592).sum=155184714 := by
  decide +kernel

private theorem paid2592_44 : (∑ i∈Ico 0 44,selected2592 i)=58024114868 :=
  @append_credit selected2592 0 40 4 57868930154 155184714 (by decide) paid2592_40 chunk2592_40

private theorem chunk2592_44 : ((List.range' 44 4).map selected2592).sum=11030287 := by
  decide +kernel

private theorem paid2592_48 : (∑ i∈Ico 0 48,selected2592 i)=58035145155 :=
  @append_credit selected2592 0 44 4 58024114868 11030287 (by decide) paid2592_44 chunk2592_44

private theorem chunk2592_48 : ((List.range' 48 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_52 : (∑ i∈Ico 0 52,selected2592 i)=58035145155 :=
  @append_credit selected2592 0 48 4 58035145155 0 (by decide) paid2592_48 chunk2592_48

private theorem chunk2592_52 : ((List.range' 52 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_56 : (∑ i∈Ico 0 56,selected2592 i)=58035145155 :=
  @append_credit selected2592 0 52 4 58035145155 0 (by decide) paid2592_52 chunk2592_52

private theorem chunk2592_56 : ((List.range' 56 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_60 : (∑ i∈Ico 0 60,selected2592 i)=58035145155 :=
  @append_credit selected2592 0 56 4 58035145155 0 (by decide) paid2592_56 chunk2592_56

private theorem chunk2592_60 : ((List.range' 60 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_64 : (∑ i∈Ico 0 64,selected2592 i)=58035145155 :=
  @append_credit selected2592 0 60 4 58035145155 0 (by decide) paid2592_60 chunk2592_60

private theorem chunk2592_64 : ((List.range' 64 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_68 : (∑ i∈Ico 0 68,selected2592 i)=58035145155 :=
  @append_credit selected2592 0 64 4 58035145155 0 (by decide) paid2592_64 chunk2592_64

private theorem chunk2592_68 : ((List.range' 68 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_72 : (∑ i∈Ico 0 72,selected2592 i)=58035145155 :=
  @append_credit selected2592 0 68 4 58035145155 0 (by decide) paid2592_68 chunk2592_68

private theorem chunk2592_72 : ((List.range' 72 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_76 : (∑ i∈Ico 0 76,selected2592 i)=58035145155 :=
  @append_credit selected2592 0 72 4 58035145155 0 (by decide) paid2592_72 chunk2592_72

private theorem chunk2592_76 : ((List.range' 76 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_80 : (∑ i∈Ico 0 80,selected2592 i)=58035145155 :=
  @append_credit selected2592 0 76 4 58035145155 0 (by decide) paid2592_76 chunk2592_76

private theorem chunk2592_80 : ((List.range' 80 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_84 : (∑ i∈Ico 0 84,selected2592 i)=58035145155 :=
  @append_credit selected2592 0 80 4 58035145155 0 (by decide) paid2592_80 chunk2592_80

private theorem chunk2592_84 : ((List.range' 84 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_88 : (∑ i∈Ico 0 88,selected2592 i)=58035145155 :=
  @append_credit selected2592 0 84 4 58035145155 0 (by decide) paid2592_84 chunk2592_84

private theorem chunk2592_88 : ((List.range' 88 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_92 : (∑ i∈Ico 0 92,selected2592 i)=58035145155 :=
  @append_credit selected2592 0 88 4 58035145155 0 (by decide) paid2592_88 chunk2592_88

private theorem chunk2592_92 : ((List.range' 92 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_96 : (∑ i∈Ico 0 96,selected2592 i)=58035145155 :=
  @append_credit selected2592 0 92 4 58035145155 0 (by decide) paid2592_92 chunk2592_92

private theorem chunk2592_96 : ((List.range' 96 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_100 : (∑ i∈Ico 0 100,selected2592 i)=58035145155 :=
  @append_credit selected2592 0 96 4 58035145155 0 (by decide) paid2592_96 chunk2592_96

private theorem chunk2592_100 : ((List.range' 100 2).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_102 : (∑ i∈Ico 0 102,selected2592 i)=58035145155 :=
  @append_credit selected2592 0 100 2 58035145155 0 (by decide) paid2592_100 chunk2592_100

theorem refund2592 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2592≤((n+1)^2-1)^4) (higher : 2593≤J) :
    (58035145155:ℝ)*1262*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1262 m :=
  @refund_from_read n A 2592 2593 J 1262 739 58035145155 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2592 2593 1262 739 prefix2592
      change (∑ i∈Ico 0 102,selected2592 i) ≤ _ at bound
      rwa [paid2592_102] at bound)

#print axioms refund2592

end OppermannP2.D9Terminal.H647
