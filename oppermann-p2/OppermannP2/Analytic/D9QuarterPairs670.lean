import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H670

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2680 (i : ℕ) : ℕ := #[230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 14, 10, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2680 (i : ℕ) : ℕ := rowCredit 2680 2681 1314 (min 783 (prefix2680 i)) i

private theorem chunk2680_0 : ((List.range' 0 4).map selected2680).sum=19062263653 := by
  decide +kernel

private theorem paid2680_4 : (∑ i∈Ico 0 4,selected2680 i)=19062263653 :=
  @append_credit selected2680 0 0 4 0 19062263653 (by decide) (by simp only [Ico_self,sum_empty]) chunk2680_0

private theorem chunk2680_4 : ((List.range' 4 4).map selected2680).sum=16252581563 := by
  decide +kernel

private theorem paid2680_8 : (∑ i∈Ico 0 8,selected2680 i)=35314845216 :=
  @append_credit selected2680 0 4 4 19062263653 16252581563 (by decide) paid2680_4 chunk2680_4

private theorem chunk2680_8 : ((List.range' 8 4).map selected2680).sum=13699079676 := by
  decide +kernel

private theorem paid2680_12 : (∑ i∈Ico 0 12,selected2680 i)=49013924892 :=
  @append_credit selected2680 0 8 4 35314845216 13699079676 (by decide) paid2680_8 chunk2680_8

private theorem chunk2680_12 : ((List.range' 12 4).map selected2680).sum=11390743678 := by
  decide +kernel

private theorem paid2680_16 : (∑ i∈Ico 0 16,selected2680 i)=60404668570 :=
  @append_credit selected2680 0 12 4 49013924892 11390743678 (by decide) paid2680_12 chunk2680_12

private theorem chunk2680_16 : ((List.range' 16 4).map selected2680).sum=9318603571 := by
  decide +kernel

private theorem paid2680_20 : (∑ i∈Ico 0 20,selected2680 i)=69723272141 :=
  @append_credit selected2680 0 16 4 60404668570 9318603571 (by decide) paid2680_16 chunk2680_16

private theorem chunk2680_20 : ((List.range' 20 4).map selected2680).sum=7474014894 := by
  decide +kernel

private theorem paid2680_24 : (∑ i∈Ico 0 24,selected2680 i)=77197287035 :=
  @append_credit selected2680 0 20 4 69723272141 7474014894 (by decide) paid2680_20 chunk2680_20

private theorem chunk2680_24 : ((List.range' 24 4).map selected2680).sum=5848549930 := by
  decide +kernel

private theorem paid2680_28 : (∑ i∈Ico 0 28,selected2680 i)=83045836965 :=
  @append_credit selected2680 0 24 4 77197287035 5848549930 (by decide) paid2680_24 chunk2680_24

private theorem chunk2680_28 : ((List.range' 28 4).map selected2680).sum=4435211819 := by
  decide +kernel

private theorem paid2680_32 : (∑ i∈Ico 0 32,selected2680 i)=87481048784 :=
  @append_credit selected2680 0 28 4 83045836965 4435211819 (by decide) paid2680_28 chunk2680_28

private theorem chunk2680_32 : ((List.range' 32 4).map selected2680).sum=3227439720 := by
  decide +kernel

private theorem paid2680_36 : (∑ i∈Ico 0 36,selected2680 i)=90708488504 :=
  @append_credit selected2680 0 32 4 87481048784 3227439720 (by decide) paid2680_32 chunk2680_32

private theorem chunk2680_36 : ((List.range' 36 4).map selected2680).sum=2219166841 := by
  decide +kernel

private theorem paid2680_40 : (∑ i∈Ico 0 40,selected2680 i)=92927655345 :=
  @append_credit selected2680 0 36 4 90708488504 2219166841 (by decide) paid2680_36 chunk2680_36

private theorem chunk2680_40 : ((List.range' 40 4).map selected2680).sum=1405152290 := by
  decide +kernel

private theorem paid2680_44 : (∑ i∈Ico 0 44,selected2680 i)=94332807635 :=
  @append_credit selected2680 0 40 4 92927655345 1405152290 (by decide) paid2680_40 chunk2680_40

private theorem chunk2680_44 : ((List.range' 44 4).map selected2680).sum=780749480 := by
  decide +kernel

private theorem paid2680_48 : (∑ i∈Ico 0 48,selected2680 i)=95113557115 :=
  @append_credit selected2680 0 44 4 94332807635 780749480 (by decide) paid2680_44 chunk2680_44

private theorem chunk2680_48 : ((List.range' 48 4).map selected2680).sum=341856564 := by
  decide +kernel

private theorem paid2680_52 : (∑ i∈Ico 0 52,selected2680 i)=95455413679 :=
  @append_credit selected2680 0 48 4 95113557115 341856564 (by decide) paid2680_48 chunk2680_48

private theorem chunk2680_52 : ((List.range' 52 4).map selected2680).sum=84991389 := by
  decide +kernel

private theorem paid2680_56 : (∑ i∈Ico 0 56,selected2680 i)=95540405068 :=
  @append_credit selected2680 0 52 4 95455413679 84991389 (by decide) paid2680_52 chunk2680_52

private theorem chunk2680_56 : ((List.range' 56 4).map selected2680).sum=2245283 := by
  decide +kernel

private theorem paid2680_60 : (∑ i∈Ico 0 60,selected2680 i)=95542650351 :=
  @append_credit selected2680 0 56 4 95540405068 2245283 (by decide) paid2680_56 chunk2680_56

private theorem chunk2680_60 : ((List.range' 60 4).map selected2680).sum=0 := by
  decide +kernel

private theorem paid2680_64 : (∑ i∈Ico 0 64,selected2680 i)=95542650351 :=
  @append_credit selected2680 0 60 4 95542650351 0 (by decide) paid2680_60 chunk2680_60

private theorem chunk2680_64 : ((List.range' 64 4).map selected2680).sum=0 := by
  decide +kernel

private theorem paid2680_68 : (∑ i∈Ico 0 68,selected2680 i)=95542650351 :=
  @append_credit selected2680 0 64 4 95542650351 0 (by decide) paid2680_64 chunk2680_64

private theorem chunk2680_68 : ((List.range' 68 4).map selected2680).sum=0 := by
  decide +kernel

private theorem paid2680_72 : (∑ i∈Ico 0 72,selected2680 i)=95542650351 :=
  @append_credit selected2680 0 68 4 95542650351 0 (by decide) paid2680_68 chunk2680_68

private theorem chunk2680_72 : ((List.range' 72 4).map selected2680).sum=0 := by
  decide +kernel

private theorem paid2680_76 : (∑ i∈Ico 0 76,selected2680 i)=95542650351 :=
  @append_credit selected2680 0 72 4 95542650351 0 (by decide) paid2680_72 chunk2680_72

private theorem chunk2680_76 : ((List.range' 76 4).map selected2680).sum=0 := by
  decide +kernel

private theorem paid2680_80 : (∑ i∈Ico 0 80,selected2680 i)=95542650351 :=
  @append_credit selected2680 0 76 4 95542650351 0 (by decide) paid2680_76 chunk2680_76

private theorem chunk2680_80 : ((List.range' 80 4).map selected2680).sum=0 := by
  decide +kernel

private theorem paid2680_84 : (∑ i∈Ico 0 84,selected2680 i)=95542650351 :=
  @append_credit selected2680 0 80 4 95542650351 0 (by decide) paid2680_80 chunk2680_80

private theorem chunk2680_84 : ((List.range' 84 4).map selected2680).sum=0 := by
  decide +kernel

private theorem paid2680_88 : (∑ i∈Ico 0 88,selected2680 i)=95542650351 :=
  @append_credit selected2680 0 84 4 95542650351 0 (by decide) paid2680_84 chunk2680_84

private theorem chunk2680_88 : ((List.range' 88 4).map selected2680).sum=0 := by
  decide +kernel

private theorem paid2680_92 : (∑ i∈Ico 0 92,selected2680 i)=95542650351 :=
  @append_credit selected2680 0 88 4 95542650351 0 (by decide) paid2680_88 chunk2680_88

private theorem chunk2680_92 : ((List.range' 92 4).map selected2680).sum=0 := by
  decide +kernel

private theorem paid2680_96 : (∑ i∈Ico 0 96,selected2680 i)=95542650351 :=
  @append_credit selected2680 0 92 4 95542650351 0 (by decide) paid2680_92 chunk2680_92

private theorem chunk2680_96 : ((List.range' 96 4).map selected2680).sum=0 := by
  decide +kernel

private theorem paid2680_100 : (∑ i∈Ico 0 100,selected2680 i)=95542650351 :=
  @append_credit selected2680 0 96 4 95542650351 0 (by decide) paid2680_96 chunk2680_96

private theorem chunk2680_100 : ((List.range' 100 2).map selected2680).sum=0 := by
  decide +kernel

private theorem paid2680_102 : (∑ i∈Ico 0 102,selected2680 i)=95542650351 :=
  @append_credit selected2680 0 100 2 95542650351 0 (by decide) paid2680_100 chunk2680_100

theorem refund2680 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2680≤((n+1)^2-1)^4) (higher : 2681≤J) :
    (95542650351:ℝ)*1314*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1314 m :=
  @refund_from_read n A 2680 2681 J 1314 783 95542650351 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2680 2681 1314 783 prefix2680
      change (∑ i∈Ico 0 102,selected2680 i) ≤ _ at bound
      rwa [paid2680_102] at bound)

#print axioms refund2680

private def prefix2695 (i : ℕ) : ℕ := #[237, 233, 229, 225, 221, 217, 213, 209, 205, 201, 197, 193, 189, 185, 181, 177, 173, 169, 165, 161, 157, 153, 149, 145, 141, 137, 133, 129, 125, 121, 117, 113, 109, 105, 101, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 8, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2695 (i : ℕ) : ℕ := rowCredit 2695 2696 1314 (min 790 (prefix2695 i)) i

private theorem chunk2695_0 : ((List.range' 0 4).map selected2695).sum=20265132910 := by
  decide +kernel

private theorem paid2695_4 : (∑ i∈Ico 0 4,selected2695 i)=20265132910 :=
  @append_credit selected2695 0 0 4 0 20265132910 (by decide) (by simp only [Ico_self,sum_empty]) chunk2695_0

private theorem chunk2695_4 : ((List.range' 4 4).map selected2695).sum=17357793066 := by
  decide +kernel

private theorem paid2695_8 : (∑ i∈Ico 0 8,selected2695 i)=37622925976 :=
  @append_credit selected2695 0 4 4 20265132910 17357793066 (by decide) paid2695_4 chunk2695_4

private theorem chunk2695_8 : ((List.range' 8 4).map selected2695).sum=14709344577 := by
  decide +kernel

private theorem paid2695_12 : (∑ i∈Ico 0 12,selected2695 i)=52332270553 :=
  @append_credit selected2695 0 8 4 37622925976 14709344577 (by decide) paid2695_8 chunk2695_8

private theorem chunk2695_12 : ((List.range' 12 4).map selected2695).sum=12308526327 := by
  decide +kernel

private theorem paid2695_16 : (∑ i∈Ico 0 16,selected2695 i)=64640796880 :=
  @append_credit selected2695 0 12 4 52332270553 12308526327 (by decide) paid2695_12 chunk2695_12

private theorem chunk2695_16 : ((List.range' 16 4).map selected2695).sum=10146213236 := by
  decide +kernel

private theorem paid2695_20 : (∑ i∈Ico 0 20,selected2695 i)=74787010116 :=
  @append_credit selected2695 0 16 4 64640796880 10146213236 (by decide) paid2695_16 chunk2695_16

private theorem chunk2695_20 : ((List.range' 20 4).map selected2695).sum=8213585872 := by
  decide +kernel

private theorem paid2695_24 : (∑ i∈Ico 0 24,selected2695 i)=83000595988 :=
  @append_credit selected2695 0 20 4 74787010116 8213585872 (by decide) paid2695_20 chunk2695_20

private theorem chunk2695_24 : ((List.range' 24 4).map selected2695).sum=6501989807 := by
  decide +kernel

private theorem paid2695_28 : (∑ i∈Ico 0 28,selected2695 i)=89502585795 :=
  @append_credit selected2695 0 24 4 83000595988 6501989807 (by decide) paid2695_24 chunk2695_24

private theorem chunk2695_28 : ((List.range' 28 4).map selected2695).sum=5004269807 := by
  decide +kernel

private theorem paid2695_32 : (∑ i∈Ico 0 32,selected2695 i)=94506855602 :=
  @append_credit selected2695 0 28 4 89502585795 5004269807 (by decide) paid2695_28 chunk2695_28

private theorem chunk2695_32 : ((List.range' 32 4).map selected2695).sum=3713691458 := by
  decide +kernel

private theorem paid2695_36 : (∑ i∈Ico 0 36,selected2695 i)=98220547060 :=
  @append_credit selected2695 0 32 4 94506855602 3713691458 (by decide) paid2695_32 chunk2695_32

private theorem chunk2695_36 : ((List.range' 36 4).map selected2695).sum=2623988651 := by
  decide +kernel

private theorem paid2695_40 : (∑ i∈Ico 0 40,selected2695 i)=100844535711 :=
  @append_credit selected2695 0 36 4 98220547060 2623988651 (by decide) paid2695_36 chunk2695_36

private theorem chunk2695_40 : ((List.range' 40 4).map selected2695).sum=1729744164 := by
  decide +kernel

private theorem paid2695_44 : (∑ i∈Ico 0 44,selected2695 i)=102574279875 :=
  @append_credit selected2695 0 40 4 100844535711 1729744164 (by decide) paid2695_40 chunk2695_40

private theorem chunk2695_44 : ((List.range' 44 4).map selected2695).sum=1026135315 := by
  decide +kernel

private theorem paid2695_48 : (∑ i∈Ico 0 48,selected2695 i)=103600415190 :=
  @append_credit selected2695 0 44 4 102574279875 1026135315 (by decide) paid2695_44 chunk2695_44

private theorem chunk2695_48 : ((List.range' 48 4).map selected2695).sum=508869572 := by
  decide +kernel

private theorem paid2695_52 : (∑ i∈Ico 0 52,selected2695 i)=104109284762 :=
  @append_credit selected2695 0 48 4 103600415190 508869572 (by decide) paid2695_48 chunk2695_48

private theorem chunk2695_52 : ((List.range' 52 4).map selected2695).sum=174274400 := by
  decide +kernel

private theorem paid2695_56 : (∑ i∈Ico 0 56,selected2695 i)=104283559162 :=
  @append_credit selected2695 0 52 4 104109284762 174274400 (by decide) paid2695_52 chunk2695_52

private theorem chunk2695_56 : ((List.range' 56 4).map selected2695).sum=19253445 := by
  decide +kernel

private theorem paid2695_60 : (∑ i∈Ico 0 60,selected2695 i)=104302812607 :=
  @append_credit selected2695 0 56 4 104283559162 19253445 (by decide) paid2695_56 chunk2695_56

private theorem chunk2695_60 : ((List.range' 60 4).map selected2695).sum=0 := by
  decide +kernel

private theorem paid2695_64 : (∑ i∈Ico 0 64,selected2695 i)=104302812607 :=
  @append_credit selected2695 0 60 4 104302812607 0 (by decide) paid2695_60 chunk2695_60

private theorem chunk2695_64 : ((List.range' 64 4).map selected2695).sum=0 := by
  decide +kernel

private theorem paid2695_68 : (∑ i∈Ico 0 68,selected2695 i)=104302812607 :=
  @append_credit selected2695 0 64 4 104302812607 0 (by decide) paid2695_64 chunk2695_64

private theorem chunk2695_68 : ((List.range' 68 4).map selected2695).sum=0 := by
  decide +kernel

private theorem paid2695_72 : (∑ i∈Ico 0 72,selected2695 i)=104302812607 :=
  @append_credit selected2695 0 68 4 104302812607 0 (by decide) paid2695_68 chunk2695_68

private theorem chunk2695_72 : ((List.range' 72 4).map selected2695).sum=0 := by
  decide +kernel

private theorem paid2695_76 : (∑ i∈Ico 0 76,selected2695 i)=104302812607 :=
  @append_credit selected2695 0 72 4 104302812607 0 (by decide) paid2695_72 chunk2695_72

private theorem chunk2695_76 : ((List.range' 76 4).map selected2695).sum=0 := by
  decide +kernel

private theorem paid2695_80 : (∑ i∈Ico 0 80,selected2695 i)=104302812607 :=
  @append_credit selected2695 0 76 4 104302812607 0 (by decide) paid2695_76 chunk2695_76

private theorem chunk2695_80 : ((List.range' 80 4).map selected2695).sum=0 := by
  decide +kernel

private theorem paid2695_84 : (∑ i∈Ico 0 84,selected2695 i)=104302812607 :=
  @append_credit selected2695 0 80 4 104302812607 0 (by decide) paid2695_80 chunk2695_80

private theorem chunk2695_84 : ((List.range' 84 4).map selected2695).sum=0 := by
  decide +kernel

private theorem paid2695_88 : (∑ i∈Ico 0 88,selected2695 i)=104302812607 :=
  @append_credit selected2695 0 84 4 104302812607 0 (by decide) paid2695_84 chunk2695_84

private theorem chunk2695_88 : ((List.range' 88 4).map selected2695).sum=0 := by
  decide +kernel

private theorem paid2695_92 : (∑ i∈Ico 0 92,selected2695 i)=104302812607 :=
  @append_credit selected2695 0 88 4 104302812607 0 (by decide) paid2695_88 chunk2695_88

private theorem chunk2695_92 : ((List.range' 92 4).map selected2695).sum=0 := by
  decide +kernel

private theorem paid2695_96 : (∑ i∈Ico 0 96,selected2695 i)=104302812607 :=
  @append_credit selected2695 0 92 4 104302812607 0 (by decide) paid2695_92 chunk2695_92

private theorem chunk2695_96 : ((List.range' 96 4).map selected2695).sum=0 := by
  decide +kernel

private theorem paid2695_100 : (∑ i∈Ico 0 100,selected2695 i)=104302812607 :=
  @append_credit selected2695 0 96 4 104302812607 0 (by decide) paid2695_96 chunk2695_96

private theorem chunk2695_100 : ((List.range' 100 2).map selected2695).sum=0 := by
  decide +kernel

private theorem paid2695_102 : (∑ i∈Ico 0 102,selected2695 i)=104302812607 :=
  @append_credit selected2695 0 100 2 104302812607 0 (by decide) paid2695_100 chunk2695_100

theorem refund2695 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2695≤((n+1)^2-1)^4) (higher : 2696≤J) :
    (104302812607:ℝ)*1314*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1314 m :=
  @refund_from_read n A 2695 2696 J 1314 790 104302812607 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2695 2696 1314 790 prefix2695
      change (∑ i∈Ico 0 102,selected2695 i) ≤ _ at bound
      rwa [paid2695_102] at bound)

#print axioms refund2695

end OppermannP2.D9Terminal.H670
