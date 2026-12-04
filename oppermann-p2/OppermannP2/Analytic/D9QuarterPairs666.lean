import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H666

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2664 (i : ℕ) : ℕ := #[222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 14, 10, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2664 (i : ℕ) : ℕ := rowCredit 2664 2665 1306 (min 775 (prefix2664 i)) i

private theorem chunk2664_0 : ((List.range' 0 4).map selected2664).sum=18067058491 := by
  decide +kernel

private theorem paid2664_4 : (∑ i∈Ico 0 4,selected2664 i)=18067058491 :=
  @append_credit selected2664 0 0 4 0 18067058491 (by decide) (by simp only [Ico_self,sum_empty]) chunk2664_0

private theorem chunk2664_4 : ((List.range' 4 4).map selected2664).sum=15318137401 := by
  decide +kernel

private theorem paid2664_8 : (∑ i∈Ico 0 8,selected2664 i)=33385195892 :=
  @append_credit selected2664 0 4 4 18067058491 15318137401 (by decide) paid2664_4 chunk2664_4

private theorem chunk2664_8 : ((List.range' 8 4).map selected2664).sum=12826899002 := by
  decide +kernel

private theorem paid2664_12 : (∑ i∈Ico 0 12,selected2664 i)=46212094894 :=
  @append_credit selected2664 0 8 4 33385195892 12826899002 (by decide) paid2664_8 chunk2664_8

private theorem chunk2664_12 : ((List.range' 12 4).map selected2664).sum=10582439437 := by
  decide +kernel

private theorem paid2664_16 : (∑ i∈Ico 0 16,selected2664 i)=56794534331 :=
  @append_credit selected2664 0 12 4 46212094894 10582439437 (by decide) paid2664_12 chunk2664_12

private theorem chunk2664_16 : ((List.range' 16 4).map selected2664).sum=8575833735 := by
  decide +kernel

private theorem paid2664_20 : (∑ i∈Ico 0 20,selected2664 i)=65370368066 :=
  @append_credit selected2664 0 16 4 56794534331 8575833735 (by decide) paid2664_16 chunk2664_16

private theorem chunk2664_20 : ((List.range' 20 4).map selected2664).sum=6798510453 := by
  decide +kernel

private theorem paid2664_24 : (∑ i∈Ico 0 24,selected2664 i)=72168878519 :=
  @append_credit selected2664 0 20 4 65370368066 6798510453 (by decide) paid2664_20 chunk2664_20

private theorem chunk2664_24 : ((List.range' 24 4).map selected2664).sum=5242175241 := by
  decide +kernel

private theorem paid2664_28 : (∑ i∈Ico 0 28,selected2664 i)=77411053760 :=
  @append_credit selected2664 0 24 4 72168878519 5242175241 (by decide) paid2664_24 chunk2664_24

private theorem chunk2664_28 : ((List.range' 28 4).map selected2664).sum=3899915157 := by
  decide +kernel

private theorem paid2664_32 : (∑ i∈Ico 0 32,selected2664 i)=81310968917 :=
  @append_credit selected2664 0 28 4 77411053760 3899915157 (by decide) paid2664_28 chunk2664_28

private theorem chunk2664_32 : ((List.range' 32 4).map selected2664).sum=2765278684 := by
  decide +kernel

private theorem paid2664_36 : (∑ i∈Ico 0 36,selected2664 i)=84076247601 :=
  @append_credit selected2664 0 32 4 81310968917 2765278684 (by decide) paid2664_32 chunk2664_32

private theorem chunk2664_36 : ((List.range' 36 4).map selected2664).sum=1832345254 := by
  decide +kernel

private theorem paid2664_40 : (∑ i∈Ico 0 40,selected2664 i)=85908592855 :=
  @append_credit selected2664 0 36 4 84076247601 1832345254 (by decide) paid2664_36 chunk2664_36

private theorem chunk2664_40 : ((List.range' 40 4).map selected2664).sum=1096010908 := by
  decide +kernel

private theorem paid2664_44 : (∑ i∈Ico 0 44,selected2664 i)=87004603763 :=
  @append_credit selected2664 0 40 4 85908592855 1096010908 (by decide) paid2664_40 chunk2664_40

private theorem chunk2664_44 : ((List.range' 44 4).map selected2664).sum=551778007 := by
  decide +kernel

private theorem paid2664_48 : (∑ i∈Ico 0 48,selected2664 i)=87556381770 :=
  @append_credit selected2664 0 44 4 87004603763 551778007 (by decide) paid2664_44 chunk2664_44

private theorem chunk2664_48 : ((List.range' 48 4).map selected2664).sum=195720271 := by
  decide +kernel

private theorem paid2664_52 : (∑ i∈Ico 0 52,selected2664 i)=87752102041 :=
  @append_credit selected2664 0 48 4 87556381770 195720271 (by decide) paid2664_48 chunk2664_48

private theorem chunk2664_52 : ((List.range' 52 4).map selected2664).sum=24543495 := by
  decide +kernel

private theorem paid2664_56 : (∑ i∈Ico 0 56,selected2664 i)=87776645536 :=
  @append_credit selected2664 0 52 4 87752102041 24543495 (by decide) paid2664_52 chunk2664_52

private theorem chunk2664_56 : ((List.range' 56 4).map selected2664).sum=0 := by
  decide +kernel

private theorem paid2664_60 : (∑ i∈Ico 0 60,selected2664 i)=87776645536 :=
  @append_credit selected2664 0 56 4 87776645536 0 (by decide) paid2664_56 chunk2664_56

private theorem chunk2664_60 : ((List.range' 60 4).map selected2664).sum=0 := by
  decide +kernel

private theorem paid2664_64 : (∑ i∈Ico 0 64,selected2664 i)=87776645536 :=
  @append_credit selected2664 0 60 4 87776645536 0 (by decide) paid2664_60 chunk2664_60

private theorem chunk2664_64 : ((List.range' 64 4).map selected2664).sum=0 := by
  decide +kernel

private theorem paid2664_68 : (∑ i∈Ico 0 68,selected2664 i)=87776645536 :=
  @append_credit selected2664 0 64 4 87776645536 0 (by decide) paid2664_64 chunk2664_64

private theorem chunk2664_68 : ((List.range' 68 4).map selected2664).sum=0 := by
  decide +kernel

private theorem paid2664_72 : (∑ i∈Ico 0 72,selected2664 i)=87776645536 :=
  @append_credit selected2664 0 68 4 87776645536 0 (by decide) paid2664_68 chunk2664_68

private theorem chunk2664_72 : ((List.range' 72 4).map selected2664).sum=0 := by
  decide +kernel

private theorem paid2664_76 : (∑ i∈Ico 0 76,selected2664 i)=87776645536 :=
  @append_credit selected2664 0 72 4 87776645536 0 (by decide) paid2664_72 chunk2664_72

private theorem chunk2664_76 : ((List.range' 76 4).map selected2664).sum=0 := by
  decide +kernel

private theorem paid2664_80 : (∑ i∈Ico 0 80,selected2664 i)=87776645536 :=
  @append_credit selected2664 0 76 4 87776645536 0 (by decide) paid2664_76 chunk2664_76

private theorem chunk2664_80 : ((List.range' 80 4).map selected2664).sum=0 := by
  decide +kernel

private theorem paid2664_84 : (∑ i∈Ico 0 84,selected2664 i)=87776645536 :=
  @append_credit selected2664 0 80 4 87776645536 0 (by decide) paid2664_80 chunk2664_80

private theorem chunk2664_84 : ((List.range' 84 4).map selected2664).sum=0 := by
  decide +kernel

private theorem paid2664_88 : (∑ i∈Ico 0 88,selected2664 i)=87776645536 :=
  @append_credit selected2664 0 84 4 87776645536 0 (by decide) paid2664_84 chunk2664_84

private theorem chunk2664_88 : ((List.range' 88 4).map selected2664).sum=0 := by
  decide +kernel

private theorem paid2664_92 : (∑ i∈Ico 0 92,selected2664 i)=87776645536 :=
  @append_credit selected2664 0 88 4 87776645536 0 (by decide) paid2664_88 chunk2664_88

private theorem chunk2664_92 : ((List.range' 92 4).map selected2664).sum=0 := by
  decide +kernel

private theorem paid2664_96 : (∑ i∈Ico 0 96,selected2664 i)=87776645536 :=
  @append_credit selected2664 0 92 4 87776645536 0 (by decide) paid2664_92 chunk2664_92

private theorem chunk2664_96 : ((List.range' 96 4).map selected2664).sum=0 := by
  decide +kernel

private theorem paid2664_100 : (∑ i∈Ico 0 100,selected2664 i)=87776645536 :=
  @append_credit selected2664 0 96 4 87776645536 0 (by decide) paid2664_96 chunk2664_96

private theorem chunk2664_100 : ((List.range' 100 2).map selected2664).sum=0 := by
  decide +kernel

private theorem paid2664_102 : (∑ i∈Ico 0 102,selected2664 i)=87776645536 :=
  @append_credit selected2664 0 100 2 87776645536 0 (by decide) paid2664_100 chunk2664_100

theorem refund2664 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2664≤((n+1)^2-1)^4) (higher : 2665≤J) :
    (87776645536:ℝ)*1306*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1306 m :=
  @refund_from_read n A 2664 2665 J 1306 775 87776645536 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2664 2665 1306 775 prefix2664
      change (∑ i∈Ico 0 102,selected2664 i) ≤ _ at bound
      rwa [paid2664_102] at bound)

#print axioms refund2664

private def prefix2678 (i : ℕ) : ℕ := #[229, 225, 221, 217, 213, 209, 205, 201, 197, 193, 189, 185, 181, 177, 173, 169, 165, 161, 157, 153, 149, 145, 141, 137, 133, 129, 125, 121, 117, 113, 109, 105, 101, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2678 (i : ℕ) : ℕ := rowCredit 2678 2679 1306 (min 782 (prefix2678 i)) i

private theorem chunk2678_0 : ((List.range' 0 4).map selected2678).sum=19223327593 := by
  decide +kernel

private theorem paid2678_4 : (∑ i∈Ico 0 4,selected2678 i)=19223327593 :=
  @append_credit selected2678 0 0 4 0 19223327593 (by decide) (by simp only [Ico_self,sum_empty]) chunk2678_0

private theorem chunk2678_4 : ((List.range' 4 4).map selected2678).sum=16379408709 := by
  decide +kernel

private theorem paid2678_8 : (∑ i∈Ico 0 8,selected2678 i)=35602736302 :=
  @append_credit selected2678 0 4 4 19223327593 16379408709 (by decide) paid2678_4 chunk2678_4

private theorem chunk2678_8 : ((List.range' 8 4).map selected2678).sum=13795544404 := by
  decide +kernel

private theorem paid2678_12 : (∑ i∈Ico 0 12,selected2678 i)=49398280706 :=
  @append_credit selected2678 0 8 4 35602736302 13795544404 (by decide) paid2678_8 chunk2678_8

private theorem chunk2678_12 : ((List.range' 12 4).map selected2678).sum=11460592419 := by
  decide +kernel

private theorem paid2678_16 : (∑ i∈Ico 0 16,selected2678 i)=60858873125 :=
  @append_credit selected2678 0 12 4 49398280706 11460592419 (by decide) paid2678_12 chunk2678_12

private theorem chunk2678_16 : ((List.range' 16 4).map selected2678).sum=9365476436 := by
  decide +kernel

private theorem paid2678_20 : (∑ i∈Ico 0 20,selected2678 i)=70224349561 :=
  @append_credit selected2678 0 16 4 60858873125 9365476436 (by decide) paid2678_16 chunk2678_16

private theorem chunk2678_20 : ((List.range' 20 4).map selected2678).sum=7501453178 := by
  decide +kernel

private theorem paid2678_24 : (∑ i∈Ico 0 24,selected2678 i)=77725802739 :=
  @append_credit selected2678 0 20 4 70224349561 7501453178 (by decide) paid2678_20 chunk2678_20

private theorem chunk2678_24 : ((List.range' 24 4).map selected2678).sum=5860006188 := by
  decide +kernel

private theorem paid2678_28 : (∑ i∈Ico 0 28,selected2678 i)=83585808927 :=
  @append_credit selected2678 0 24 4 77725802739 5860006188 (by decide) paid2678_24 chunk2678_24

private theorem chunk2678_28 : ((List.range' 28 4).map selected2678).sum=4434064585 := by
  decide +kernel

private theorem paid2678_32 : (∑ i∈Ico 0 32,selected2678 i)=88019873512 :=
  @append_credit selected2678 0 28 4 83585808927 4434064585 (by decide) paid2678_28 chunk2678_28

private theorem chunk2678_32 : ((List.range' 32 4).map selected2678).sum=3217002619 := by
  decide +kernel

private theorem paid2678_36 : (∑ i∈Ico 0 36,selected2678 i)=91236876131 :=
  @append_credit selected2678 0 32 4 88019873512 3217002619 (by decide) paid2678_32 chunk2678_32

private theorem chunk2678_36 : ((List.range' 36 4).map selected2678).sum=2202700323 := by
  decide +kernel

private theorem paid2678_40 : (∑ i∈Ico 0 40,selected2678 i)=93439576454 :=
  @append_credit selected2678 0 36 4 91236876131 2202700323 (by decide) paid2678_36 chunk2678_36

private theorem chunk2678_40 : ((List.range' 40 4).map selected2678).sum=1385874513 := by
  decide +kernel

private theorem paid2678_44 : (∑ i∈Ico 0 44,selected2678 i)=94825450967 :=
  @append_credit selected2678 0 40 4 93439576454 1385874513 (by decide) paid2678_40 chunk2678_40

private theorem chunk2678_44 : ((List.range' 44 4).map selected2678).sum=761846489 := by
  decide +kernel

private theorem paid2678_48 : (∑ i∈Ico 0 48,selected2678 i)=95587297456 :=
  @append_credit selected2678 0 44 4 94825450967 761846489 (by decide) paid2678_44 chunk2678_44

private theorem chunk2678_48 : ((List.range' 48 4).map selected2678).sum=326493696 := by
  decide +kernel

private theorem paid2678_52 : (∑ i∈Ico 0 52,selected2678 i)=95913791152 :=
  @append_credit selected2678 0 48 4 95587297456 326493696 (by decide) paid2678_48 chunk2678_48

private theorem chunk2678_52 : ((List.range' 52 4).map selected2678).sum=76324087 := by
  decide +kernel

private theorem paid2678_56 : (∑ i∈Ico 0 56,selected2678 i)=95990115239 :=
  @append_credit selected2678 0 52 4 95913791152 76324087 (by decide) paid2678_52 chunk2678_52

private theorem chunk2678_56 : ((List.range' 56 4).map selected2678).sum=1408388 := by
  decide +kernel

private theorem paid2678_60 : (∑ i∈Ico 0 60,selected2678 i)=95991523627 :=
  @append_credit selected2678 0 56 4 95990115239 1408388 (by decide) paid2678_56 chunk2678_56

private theorem chunk2678_60 : ((List.range' 60 4).map selected2678).sum=0 := by
  decide +kernel

private theorem paid2678_64 : (∑ i∈Ico 0 64,selected2678 i)=95991523627 :=
  @append_credit selected2678 0 60 4 95991523627 0 (by decide) paid2678_60 chunk2678_60

private theorem chunk2678_64 : ((List.range' 64 4).map selected2678).sum=0 := by
  decide +kernel

private theorem paid2678_68 : (∑ i∈Ico 0 68,selected2678 i)=95991523627 :=
  @append_credit selected2678 0 64 4 95991523627 0 (by decide) paid2678_64 chunk2678_64

private theorem chunk2678_68 : ((List.range' 68 4).map selected2678).sum=0 := by
  decide +kernel

private theorem paid2678_72 : (∑ i∈Ico 0 72,selected2678 i)=95991523627 :=
  @append_credit selected2678 0 68 4 95991523627 0 (by decide) paid2678_68 chunk2678_68

private theorem chunk2678_72 : ((List.range' 72 4).map selected2678).sum=0 := by
  decide +kernel

private theorem paid2678_76 : (∑ i∈Ico 0 76,selected2678 i)=95991523627 :=
  @append_credit selected2678 0 72 4 95991523627 0 (by decide) paid2678_72 chunk2678_72

private theorem chunk2678_76 : ((List.range' 76 4).map selected2678).sum=0 := by
  decide +kernel

private theorem paid2678_80 : (∑ i∈Ico 0 80,selected2678 i)=95991523627 :=
  @append_credit selected2678 0 76 4 95991523627 0 (by decide) paid2678_76 chunk2678_76

private theorem chunk2678_80 : ((List.range' 80 4).map selected2678).sum=0 := by
  decide +kernel

private theorem paid2678_84 : (∑ i∈Ico 0 84,selected2678 i)=95991523627 :=
  @append_credit selected2678 0 80 4 95991523627 0 (by decide) paid2678_80 chunk2678_80

private theorem chunk2678_84 : ((List.range' 84 4).map selected2678).sum=0 := by
  decide +kernel

private theorem paid2678_88 : (∑ i∈Ico 0 88,selected2678 i)=95991523627 :=
  @append_credit selected2678 0 84 4 95991523627 0 (by decide) paid2678_84 chunk2678_84

private theorem chunk2678_88 : ((List.range' 88 4).map selected2678).sum=0 := by
  decide +kernel

private theorem paid2678_92 : (∑ i∈Ico 0 92,selected2678 i)=95991523627 :=
  @append_credit selected2678 0 88 4 95991523627 0 (by decide) paid2678_88 chunk2678_88

private theorem chunk2678_92 : ((List.range' 92 4).map selected2678).sum=0 := by
  decide +kernel

private theorem paid2678_96 : (∑ i∈Ico 0 96,selected2678 i)=95991523627 :=
  @append_credit selected2678 0 92 4 95991523627 0 (by decide) paid2678_92 chunk2678_92

private theorem chunk2678_96 : ((List.range' 96 4).map selected2678).sum=0 := by
  decide +kernel

private theorem paid2678_100 : (∑ i∈Ico 0 100,selected2678 i)=95991523627 :=
  @append_credit selected2678 0 96 4 95991523627 0 (by decide) paid2678_96 chunk2678_96

private theorem chunk2678_100 : ((List.range' 100 2).map selected2678).sum=0 := by
  decide +kernel

private theorem paid2678_102 : (∑ i∈Ico 0 102,selected2678 i)=95991523627 :=
  @append_credit selected2678 0 100 2 95991523627 0 (by decide) paid2678_100 chunk2678_100

theorem refund2678 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2678≤((n+1)^2-1)^4) (higher : 2679≤J) :
    (95991523627:ℝ)*1306*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1306 m :=
  @refund_from_read n A 2678 2679 J 1306 782 95991523627 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2678 2679 1306 782 prefix2678
      change (∑ i∈Ico 0 102,selected2678 i) ≤ _ at bound
      rwa [paid2678_102] at bound)

#print axioms refund2678

end OppermannP2.D9Terminal.H666
