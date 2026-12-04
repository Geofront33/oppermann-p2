import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H685

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2742 (i : ℕ) : ℕ := #[261, 257, 253, 249, 245, 241, 237, 233, 229, 225, 221, 217, 213, 209, 205, 201, 197, 193, 189, 185, 181, 177, 173, 169, 165, 161, 157, 153, 149, 145, 141, 137, 133, 129, 125, 121, 117, 113, 109, 105, 101, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 32, 28, 24, 20, 16, 12, 8, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2742 (i : ℕ) : ℕ := rowCredit 2742 2743 1344 (min 814 (prefix2742 i)) i

private theorem chunk2742_0 : ((List.range' 0 4).map selected2742).sum=23022904544 := by
  decide +kernel

private theorem paid2742_4 : (∑ i∈Ico 0 4,selected2742 i)=23022904544 :=
  @append_credit selected2742 0 0 4 0 23022904544 (by decide) (by simp only [Ico_self,sum_empty]) chunk2742_0

private theorem chunk2742_4 : ((List.range' 4 4).map selected2742).sum=19989850161 := by
  decide +kernel

private theorem paid2742_8 : (∑ i∈Ico 0 8,selected2742 i)=43012754705 :=
  @append_credit selected2742 0 4 4 23022904544 19989850161 (by decide) paid2742_4 chunk2742_4

private theorem chunk2742_8 : ((List.range' 8 4).map selected2742).sum=17208287915 := by
  decide +kernel

private theorem paid2742_12 : (∑ i∈Ico 0 12,selected2742 i)=60221042620 :=
  @append_credit selected2742 0 8 4 43012754705 17208287915 (by decide) paid2742_8 chunk2742_8

private theorem chunk2742_12 : ((List.range' 12 4).map selected2742).sum=14666799367 := by
  decide +kernel

private theorem paid2742_16 : (∑ i∈Ico 0 16,selected2742 i)=74887841987 :=
  @append_credit selected2742 0 12 4 60221042620 14666799367 (by decide) paid2742_12 chunk2742_12

private theorem chunk2742_16 : ((List.range' 16 4).map selected2742).sum=12356280363 := by
  decide +kernel

private theorem paid2742_20 : (∑ i∈Ico 0 20,selected2742 i)=87244122350 :=
  @append_credit selected2742 0 16 4 74887841987 12356280363 (by decide) paid2742_16 chunk2742_16

private theorem chunk2742_20 : ((List.range' 20 4).map selected2742).sum=10267850780 := by
  decide +kernel

private theorem paid2742_24 : (∑ i∈Ico 0 24,selected2742 i)=97511973130 :=
  @append_credit selected2742 0 20 4 87244122350 10267850780 (by decide) paid2742_20 chunk2742_20

private theorem chunk2742_24 : ((List.range' 24 4).map selected2742).sum=8392607348 := by
  decide +kernel

private theorem paid2742_28 : (∑ i∈Ico 0 28,selected2742 i)=105904580478 :=
  @append_credit selected2742 0 24 4 97511973130 8392607348 (by decide) paid2742_24 chunk2742_24

private theorem chunk2742_28 : ((List.range' 28 4).map selected2742).sum=6723289482 := by
  decide +kernel

private theorem paid2742_32 : (∑ i∈Ico 0 32,selected2742 i)=112627869960 :=
  @append_credit selected2742 0 28 4 105904580478 6723289482 (by decide) paid2742_28 chunk2742_28

private theorem chunk2742_32 : ((List.range' 32 4).map selected2742).sum=5252983459 := by
  decide +kernel

private theorem paid2742_36 : (∑ i∈Ico 0 36,selected2742 i)=117880853419 :=
  @append_credit selected2742 0 32 4 112627869960 5252983459 (by decide) paid2742_32 chunk2742_32

private theorem chunk2742_36 : ((List.range' 36 4).map selected2742).sum=3975123505 := by
  decide +kernel

private theorem paid2742_40 : (∑ i∈Ico 0 40,selected2742 i)=121855976924 :=
  @append_credit selected2742 0 36 4 117880853419 3975123505 (by decide) paid2742_36 chunk2742_36

private theorem chunk2742_40 : ((List.range' 40 4).map selected2742).sum=2884022717 := by
  decide +kernel

private theorem paid2742_44 : (∑ i∈Ico 0 44,selected2742 i)=124739999641 :=
  @append_credit selected2742 0 40 4 121855976924 2884022717 (by decide) paid2742_40 chunk2742_40

private theorem chunk2742_44 : ((List.range' 44 4).map selected2742).sum=1974558589 := by
  decide +kernel

private theorem paid2742_48 : (∑ i∈Ico 0 48,selected2742 i)=126714558230 :=
  @append_credit selected2742 0 44 4 124739999641 1974558589 (by decide) paid2742_44 chunk2742_44

private theorem chunk2742_48 : ((List.range' 48 4).map selected2742).sum=1242054968 := by
  decide +kernel

private theorem paid2742_52 : (∑ i∈Ico 0 52,selected2742 i)=127956613198 :=
  @append_credit selected2742 0 48 4 126714558230 1242054968 (by decide) paid2742_48 chunk2742_48

private theorem chunk2742_52 : ((List.range' 52 4).map selected2742).sum=682421544 := by
  decide +kernel

private theorem paid2742_56 : (∑ i∈Ico 0 56,selected2742 i)=128639034742 :=
  @append_credit selected2742 0 52 4 127956613198 682421544 (by decide) paid2742_52 chunk2742_52

private theorem chunk2742_56 : ((List.range' 56 4).map selected2742).sum=292102670 := by
  decide +kernel

private theorem paid2742_60 : (∑ i∈Ico 0 60,selected2742 i)=128931137412 :=
  @append_credit selected2742 0 56 4 128639034742 292102670 (by decide) paid2742_56 chunk2742_56

private theorem chunk2742_60 : ((List.range' 60 4).map selected2742).sum=68038500 := by
  decide +kernel

private theorem paid2742_64 : (∑ i∈Ico 0 64,selected2742 i)=128999175912 :=
  @append_credit selected2742 0 60 4 128931137412 68038500 (by decide) paid2742_60 chunk2742_60

private theorem chunk2742_64 : ((List.range' 64 4).map selected2742).sum=1231718 := by
  decide +kernel

private theorem paid2742_68 : (∑ i∈Ico 0 68,selected2742 i)=129000407630 :=
  @append_credit selected2742 0 64 4 128999175912 1231718 (by decide) paid2742_64 chunk2742_64

private theorem chunk2742_68 : ((List.range' 68 4).map selected2742).sum=0 := by
  decide +kernel

private theorem paid2742_72 : (∑ i∈Ico 0 72,selected2742 i)=129000407630 :=
  @append_credit selected2742 0 68 4 129000407630 0 (by decide) paid2742_68 chunk2742_68

private theorem chunk2742_72 : ((List.range' 72 4).map selected2742).sum=0 := by
  decide +kernel

private theorem paid2742_76 : (∑ i∈Ico 0 76,selected2742 i)=129000407630 :=
  @append_credit selected2742 0 72 4 129000407630 0 (by decide) paid2742_72 chunk2742_72

private theorem chunk2742_76 : ((List.range' 76 4).map selected2742).sum=0 := by
  decide +kernel

private theorem paid2742_80 : (∑ i∈Ico 0 80,selected2742 i)=129000407630 :=
  @append_credit selected2742 0 76 4 129000407630 0 (by decide) paid2742_76 chunk2742_76

private theorem chunk2742_80 : ((List.range' 80 4).map selected2742).sum=0 := by
  decide +kernel

private theorem paid2742_84 : (∑ i∈Ico 0 84,selected2742 i)=129000407630 :=
  @append_credit selected2742 0 80 4 129000407630 0 (by decide) paid2742_80 chunk2742_80

private theorem chunk2742_84 : ((List.range' 84 4).map selected2742).sum=0 := by
  decide +kernel

private theorem paid2742_88 : (∑ i∈Ico 0 88,selected2742 i)=129000407630 :=
  @append_credit selected2742 0 84 4 129000407630 0 (by decide) paid2742_84 chunk2742_84

private theorem chunk2742_88 : ((List.range' 88 4).map selected2742).sum=0 := by
  decide +kernel

private theorem paid2742_92 : (∑ i∈Ico 0 92,selected2742 i)=129000407630 :=
  @append_credit selected2742 0 88 4 129000407630 0 (by decide) paid2742_88 chunk2742_88

private theorem chunk2742_92 : ((List.range' 92 4).map selected2742).sum=0 := by
  decide +kernel

private theorem paid2742_96 : (∑ i∈Ico 0 96,selected2742 i)=129000407630 :=
  @append_credit selected2742 0 92 4 129000407630 0 (by decide) paid2742_92 chunk2742_92

private theorem chunk2742_96 : ((List.range' 96 4).map selected2742).sum=0 := by
  decide +kernel

private theorem paid2742_100 : (∑ i∈Ico 0 100,selected2742 i)=129000407630 :=
  @append_credit selected2742 0 96 4 129000407630 0 (by decide) paid2742_96 chunk2742_96

private theorem chunk2742_100 : ((List.range' 100 2).map selected2742).sum=0 := by
  decide +kernel

private theorem paid2742_102 : (∑ i∈Ico 0 102,selected2742 i)=129000407630 :=
  @append_credit selected2742 0 100 2 129000407630 0 (by decide) paid2742_100 chunk2742_100

theorem refund2742 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2742≤((n+1)^2-1)^4) (higher : 2743≤J) :
    (129000407630:ℝ)*1344*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1344 m :=
  @refund_from_read n A 2742 2743 J 1344 814 129000407630 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2742 2743 1344 814 prefix2742
      change (∑ i∈Ico 0 102,selected2742 i) ≤ _ at bound
      rwa [paid2742_102] at bound)

#print axioms refund2742

private def prefix2760 (i : ℕ) : ℕ := #[270, 266, 262, 258, 254, 250, 246, 242, 238, 234, 230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2760 (i : ℕ) : ℕ := rowCredit 2760 2761 1344 (min 823 (prefix2760 i)) i

private theorem chunk2760_0 : ((List.range' 0 4).map selected2760).sum=24626115357 := by
  decide +kernel

private theorem paid2760_4 : (∑ i∈Ico 0 4,selected2760 i)=24626115357 :=
  @append_credit selected2760 0 0 4 0 24626115357 (by decide) (by simp only [Ico_self,sum_empty]) chunk2760_0

private theorem chunk2760_4 : ((List.range' 4 4).map selected2760).sum=21477874198 := by
  decide +kernel

private theorem paid2760_8 : (∑ i∈Ico 0 8,selected2760 i)=46103989555 :=
  @append_credit selected2760 0 4 4 24626115357 21477874198 (by decide) paid2760_4 chunk2760_4

private theorem chunk2760_8 : ((List.range' 8 4).map selected2760).sum=18584232582 := by
  decide +kernel

private theorem paid2760_12 : (∑ i∈Ico 0 12,selected2760 i)=64688222137 :=
  @append_credit selected2760 0 8 4 46103989555 18584232582 (by decide) paid2760_8 chunk2760_8

private theorem chunk2760_12 : ((List.range' 12 4).map selected2760).sum=15933484587 := by
  decide +kernel

private theorem paid2760_16 : (∑ i∈Ico 0 16,selected2760 i)=80621706724 :=
  @append_credit selected2760 0 12 4 64688222137 15933484587 (by decide) paid2760_12 chunk2760_12

private theorem chunk2760_16 : ((List.range' 16 4).map selected2760).sum=13516361815 := by
  decide +kernel

private theorem paid2760_20 : (∑ i∈Ico 0 20,selected2760 i)=94138068539 :=
  @append_credit selected2760 0 16 4 80621706724 13516361815 (by decide) paid2760_16 chunk2760_16

private theorem chunk2760_20 : ((List.range' 20 4).map selected2760).sum=11323794756 := by
  decide +kernel

private theorem paid2760_24 : (∑ i∈Ico 0 24,selected2760 i)=105461863295 :=
  @append_credit selected2760 0 20 4 94138068539 11323794756 (by decide) paid2760_20 chunk2760_20

private theorem chunk2760_24 : ((List.range' 24 4).map selected2760).sum=9346616432 := by
  decide +kernel

private theorem paid2760_28 : (∑ i∈Ico 0 28,selected2760 i)=114808479727 :=
  @append_credit selected2760 0 24 4 105461863295 9346616432 (by decide) paid2760_24 chunk2760_24

private theorem chunk2760_28 : ((List.range' 28 4).map selected2760).sum=7577398898 := by
  decide +kernel

private theorem paid2760_32 : (∑ i∈Ico 0 32,selected2760 i)=122385878625 :=
  @append_credit selected2760 0 28 4 114808479727 7577398898 (by decide) paid2760_28 chunk2760_28

private theorem chunk2760_32 : ((List.range' 32 4).map selected2760).sum=6009042224 := by
  decide +kernel

private theorem paid2760_36 : (∑ i∈Ico 0 36,selected2760 i)=128394920849 :=
  @append_credit selected2760 0 32 4 122385878625 6009042224 (by decide) paid2760_32 chunk2760_32

private theorem chunk2760_36 : ((List.range' 36 4).map selected2760).sum=4634755663 := by
  decide +kernel

private theorem paid2760_40 : (∑ i∈Ico 0 40,selected2760 i)=133029676512 :=
  @append_credit selected2760 0 36 4 128394920849 4634755663 (by decide) paid2760_36 chunk2760_36

private theorem chunk2760_40 : ((List.range' 40 4).map selected2760).sum=3448662280 := by
  decide +kernel

private theorem paid2760_44 : (∑ i∈Ico 0 44,selected2760 i)=136478338792 :=
  @append_credit selected2760 0 40 4 133029676512 3448662280 (by decide) paid2760_40 chunk2760_40

private theorem chunk2760_44 : ((List.range' 44 4).map selected2760).sum=2445454523 := by
  decide +kernel

private theorem paid2760_48 : (∑ i∈Ico 0 48,selected2760 i)=138923793315 :=
  @append_credit selected2760 0 44 4 136478338792 2445454523 (by decide) paid2760_44 chunk2760_44

private theorem chunk2760_48 : ((List.range' 48 4).map selected2760).sum=1620250475 := by
  decide +kernel

private theorem paid2760_52 : (∑ i∈Ico 0 52,selected2760 i)=140544043790 :=
  @append_credit selected2760 0 48 4 138923793315 1620250475 (by decide) paid2760_48 chunk2760_48

private theorem chunk2760_52 : ((List.range' 52 4).map selected2760).sum=968757705 := by
  decide +kernel

private theorem paid2760_56 : (∑ i∈Ico 0 56,selected2760 i)=141512801495 :=
  @append_credit selected2760 0 52 4 140544043790 968757705 (by decide) paid2760_52 chunk2760_52

private theorem chunk2760_56 : ((List.range' 56 4).map selected2760).sum=487219671 := by
  decide +kernel

private theorem paid2760_60 : (∑ i∈Ico 0 60,selected2760 i)=142000021166 :=
  @append_credit selected2760 0 56 4 141512801495 487219671 (by decide) paid2760_56 chunk2760_56

private theorem chunk2760_60 : ((List.range' 60 4).map selected2760).sum=172360634 := by
  decide +kernel

private theorem paid2760_64 : (∑ i∈Ico 0 64,selected2760 i)=142172381800 :=
  @append_credit selected2760 0 60 4 142000021166 172360634 (by decide) paid2760_60 chunk2760_60

private theorem chunk2760_64 : ((List.range' 64 4).map selected2760).sum=21404506 := by
  decide +kernel

private theorem paid2760_68 : (∑ i∈Ico 0 68,selected2760 i)=142193786306 :=
  @append_credit selected2760 0 64 4 142172381800 21404506 (by decide) paid2760_64 chunk2760_64

private theorem chunk2760_68 : ((List.range' 68 4).map selected2760).sum=0 := by
  decide +kernel

private theorem paid2760_72 : (∑ i∈Ico 0 72,selected2760 i)=142193786306 :=
  @append_credit selected2760 0 68 4 142193786306 0 (by decide) paid2760_68 chunk2760_68

private theorem chunk2760_72 : ((List.range' 72 4).map selected2760).sum=0 := by
  decide +kernel

private theorem paid2760_76 : (∑ i∈Ico 0 76,selected2760 i)=142193786306 :=
  @append_credit selected2760 0 72 4 142193786306 0 (by decide) paid2760_72 chunk2760_72

private theorem chunk2760_76 : ((List.range' 76 4).map selected2760).sum=0 := by
  decide +kernel

private theorem paid2760_80 : (∑ i∈Ico 0 80,selected2760 i)=142193786306 :=
  @append_credit selected2760 0 76 4 142193786306 0 (by decide) paid2760_76 chunk2760_76

private theorem chunk2760_80 : ((List.range' 80 4).map selected2760).sum=0 := by
  decide +kernel

private theorem paid2760_84 : (∑ i∈Ico 0 84,selected2760 i)=142193786306 :=
  @append_credit selected2760 0 80 4 142193786306 0 (by decide) paid2760_80 chunk2760_80

private theorem chunk2760_84 : ((List.range' 84 4).map selected2760).sum=0 := by
  decide +kernel

private theorem paid2760_88 : (∑ i∈Ico 0 88,selected2760 i)=142193786306 :=
  @append_credit selected2760 0 84 4 142193786306 0 (by decide) paid2760_84 chunk2760_84

private theorem chunk2760_88 : ((List.range' 88 4).map selected2760).sum=0 := by
  decide +kernel

private theorem paid2760_92 : (∑ i∈Ico 0 92,selected2760 i)=142193786306 :=
  @append_credit selected2760 0 88 4 142193786306 0 (by decide) paid2760_88 chunk2760_88

private theorem chunk2760_92 : ((List.range' 92 4).map selected2760).sum=0 := by
  decide +kernel

private theorem paid2760_96 : (∑ i∈Ico 0 96,selected2760 i)=142193786306 :=
  @append_credit selected2760 0 92 4 142193786306 0 (by decide) paid2760_92 chunk2760_92

private theorem chunk2760_96 : ((List.range' 96 4).map selected2760).sum=0 := by
  decide +kernel

private theorem paid2760_100 : (∑ i∈Ico 0 100,selected2760 i)=142193786306 :=
  @append_credit selected2760 0 96 4 142193786306 0 (by decide) paid2760_96 chunk2760_96

private theorem chunk2760_100 : ((List.range' 100 2).map selected2760).sum=0 := by
  decide +kernel

private theorem paid2760_102 : (∑ i∈Ico 0 102,selected2760 i)=142193786306 :=
  @append_credit selected2760 0 100 2 142193786306 0 (by decide) paid2760_100 chunk2760_100

theorem refund2760 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2760≤((n+1)^2-1)^4) (higher : 2761≤J) :
    (142193786306:ℝ)*1344*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1344 m :=
  @refund_from_read n A 2760 2761 J 1344 823 142193786306 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2760 2761 1344 823 prefix2760
      change (∑ i∈Ico 0 102,selected2760 i) ≤ _ at bound
      rwa [paid2760_102] at bound)

#print axioms refund2760

end OppermannP2.D9Terminal.H685
