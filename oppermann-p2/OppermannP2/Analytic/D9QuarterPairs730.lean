import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H730

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2920 (i : ℕ) : ℕ := #[350, 346, 342, 338, 334, 330, 326, 322, 318, 314, 310, 306, 302, 298, 294, 290, 286, 282, 278, 274, 270, 266, 262, 258, 254, 250, 246, 242, 238, 234, 230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 121, 117, 113, 109, 105, 101, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2920 (i : ℕ) : ℕ := rowCredit 2920 2921 1438 (min 903 (prefix2920 i)) i

private theorem chunk2920_0 : ((List.range' 0 4).map selected2920).sum=34106244505 := by
  decide +kernel

private theorem paid2920_4 : (∑ i∈Ico 0 4,selected2920 i)=34106244505 :=
  @append_credit selected2920 0 0 4 0 34106244505 (by decide) (by simp only [Ico_self,sum_empty]) chunk2920_0

private theorem chunk2920_4 : ((List.range' 4 4).map selected2920).sum=30613246489 := by
  decide +kernel

private theorem paid2920_8 : (∑ i∈Ico 0 8,selected2920 i)=64719490994 :=
  @append_credit selected2920 0 4 4 34106244505 30613246489 (by decide) paid2920_4 chunk2920_4

private theorem chunk2920_8 : ((List.range' 8 4).map selected2920).sum=27358646923 := by
  decide +kernel

private theorem paid2920_12 : (∑ i∈Ico 0 12,selected2920 i)=92078137917 :=
  @append_credit selected2920 0 8 4 64719490994 27358646923 (by decide) paid2920_8 chunk2920_8

private theorem chunk2920_12 : ((List.range' 12 4).map selected2920).sum=24330307058 := by
  decide +kernel

private theorem paid2920_16 : (∑ i∈Ico 0 16,selected2920 i)=116408444975 :=
  @append_credit selected2920 0 12 4 92078137917 24330307058 (by decide) paid2920_12 chunk2920_12

private theorem chunk2920_16 : ((List.range' 16 4).map selected2920).sum=21519190209 := by
  decide +kernel

private theorem paid2920_20 : (∑ i∈Ico 0 20,selected2920 i)=137927635184 :=
  @append_credit selected2920 0 16 4 116408444975 21519190209 (by decide) paid2920_16 chunk2920_16

private theorem chunk2920_20 : ((List.range' 20 4).map selected2920).sum=18916236276 := by
  decide +kernel

private theorem paid2920_24 : (∑ i∈Ico 0 24,selected2920 i)=156843871460 :=
  @append_credit selected2920 0 20 4 137927635184 18916236276 (by decide) paid2920_20 chunk2920_20

private theorem chunk2920_24 : ((List.range' 24 4).map selected2920).sum=16511646718 := by
  decide +kernel

private theorem paid2920_28 : (∑ i∈Ico 0 28,selected2920 i)=173355518178 :=
  @append_credit selected2920 0 24 4 156843871460 16511646718 (by decide) paid2920_24 chunk2920_24

private theorem chunk2920_28 : ((List.range' 28 4).map selected2920).sum=14297938902 := by
  decide +kernel

private theorem paid2920_32 : (∑ i∈Ico 0 32,selected2920 i)=187653457080 :=
  @append_credit selected2920 0 28 4 173355518178 14297938902 (by decide) paid2920_28 chunk2920_28

private theorem chunk2920_32 : ((List.range' 32 4).map selected2920).sum=12267767679 := by
  decide +kernel

private theorem paid2920_36 : (∑ i∈Ico 0 36,selected2920 i)=199921224759 :=
  @append_credit selected2920 0 32 4 187653457080 12267767679 (by decide) paid2920_32 chunk2920_32

private theorem chunk2920_36 : ((List.range' 36 4).map selected2920).sum=10413689848 := by
  decide +kernel

private theorem paid2920_40 : (∑ i∈Ico 0 40,selected2920 i)=210334914607 :=
  @append_credit selected2920 0 36 4 199921224759 10413689848 (by decide) paid2920_36 chunk2920_36

private theorem chunk2920_40 : ((List.range' 40 4).map selected2920).sum=8729363183 := by
  decide +kernel

private theorem paid2920_44 : (∑ i∈Ico 0 44,selected2920 i)=219064277790 :=
  @append_credit selected2920 0 40 4 210334914607 8729363183 (by decide) paid2920_40 chunk2920_40

private theorem chunk2920_44 : ((List.range' 44 4).map selected2920).sum=7209003501 := by
  decide +kernel

private theorem paid2920_48 : (∑ i∈Ico 0 48,selected2920 i)=226273281291 :=
  @append_credit selected2920 0 44 4 219064277790 7209003501 (by decide) paid2920_44 chunk2920_44

private theorem chunk2920_48 : ((List.range' 48 4).map selected2920).sum=5847001822 := by
  decide +kernel

private theorem paid2920_52 : (∑ i∈Ico 0 52,selected2920 i)=232120283113 :=
  @append_credit selected2920 0 48 4 226273281291 5847001822 (by decide) paid2920_48 chunk2920_48

private theorem chunk2920_52 : ((List.range' 52 4).map selected2920).sum=4638296478 := by
  decide +kernel

private theorem paid2920_56 : (∑ i∈Ico 0 56,selected2920 i)=236758579591 :=
  @append_credit selected2920 0 52 4 232120283113 4638296478 (by decide) paid2920_52 chunk2920_52

private theorem chunk2920_56 : ((List.range' 56 4).map selected2920).sum=3578346801 := by
  decide +kernel

private theorem paid2920_60 : (∑ i∈Ico 0 60,selected2920 i)=240336926392 :=
  @append_credit selected2920 0 56 4 236758579591 3578346801 (by decide) paid2920_56 chunk2920_56

private theorem chunk2920_60 : ((List.range' 60 4).map selected2920).sum=2662887528 := by
  decide +kernel

private theorem paid2920_64 : (∑ i∈Ico 0 64,selected2920 i)=242999813920 :=
  @append_credit selected2920 0 60 4 240336926392 2662887528 (by decide) paid2920_60 chunk2920_60

private theorem chunk2920_64 : ((List.range' 64 4).map selected2920).sum=1888094000 := by
  decide +kernel

private theorem paid2920_68 : (∑ i∈Ico 0 68,selected2920 i)=244887907920 :=
  @append_credit selected2920 0 64 4 242999813920 1888094000 (by decide) paid2920_64 chunk2920_64

private theorem chunk2920_68 : ((List.range' 68 4).map selected2920).sum=1250512153 := by
  decide +kernel

private theorem paid2920_72 : (∑ i∈Ico 0 72,selected2920 i)=246138420073 :=
  @append_credit selected2920 0 68 4 244887907920 1250512153 (by decide) paid2920_68 chunk2920_68

private theorem chunk2920_72 : ((List.range' 72 4).map selected2920).sum=747080790 := by
  decide +kernel

private theorem paid2920_76 : (∑ i∈Ico 0 76,selected2920 i)=246885500863 :=
  @append_credit selected2920 0 72 4 246138420073 747080790 (by decide) paid2920_72 chunk2920_72

private theorem chunk2920_76 : ((List.range' 76 4).map selected2920).sum=375056327 := by
  decide +kernel

private theorem paid2920_80 : (∑ i∈Ico 0 80,selected2920 i)=247260557190 :=
  @append_credit selected2920 0 76 4 246885500863 375056327 (by decide) paid2920_76 chunk2920_76

private theorem chunk2920_80 : ((List.range' 80 4).map selected2920).sum=132085553 := by
  decide +kernel

private theorem paid2920_84 : (∑ i∈Ico 0 84,selected2920 i)=247392642743 :=
  @append_credit selected2920 0 80 4 247260557190 132085553 (by decide) paid2920_80 chunk2920_80

private theorem chunk2920_84 : ((List.range' 84 4).map selected2920).sum=16144423 := by
  decide +kernel

private theorem paid2920_88 : (∑ i∈Ico 0 88,selected2920 i)=247408787166 :=
  @append_credit selected2920 0 84 4 247392642743 16144423 (by decide) paid2920_84 chunk2920_84

private theorem chunk2920_88 : ((List.range' 88 4).map selected2920).sum=0 := by
  decide +kernel

private theorem paid2920_92 : (∑ i∈Ico 0 92,selected2920 i)=247408787166 :=
  @append_credit selected2920 0 88 4 247408787166 0 (by decide) paid2920_88 chunk2920_88

private theorem chunk2920_92 : ((List.range' 92 4).map selected2920).sum=0 := by
  decide +kernel

private theorem paid2920_96 : (∑ i∈Ico 0 96,selected2920 i)=247408787166 :=
  @append_credit selected2920 0 92 4 247408787166 0 (by decide) paid2920_92 chunk2920_92

private theorem chunk2920_96 : ((List.range' 96 4).map selected2920).sum=0 := by
  decide +kernel

private theorem paid2920_100 : (∑ i∈Ico 0 100,selected2920 i)=247408787166 :=
  @append_credit selected2920 0 96 4 247408787166 0 (by decide) paid2920_96 chunk2920_96

private theorem chunk2920_100 : ((List.range' 100 2).map selected2920).sum=0 := by
  decide +kernel

private theorem paid2920_102 : (∑ i∈Ico 0 102,selected2920 i)=247408787166 :=
  @append_credit selected2920 0 100 2 247408787166 0 (by decide) paid2920_100 chunk2920_100

theorem refund2920 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2920≤((n+1)^2-1)^4) (higher : 2921≤J) :
    (247408787166:ℝ)*1438*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1438 m :=
  @refund_from_read n A 2920 2921 J 1438 903 247408787166 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2920 2921 1438 903 prefix2920
      change (∑ i∈Ico 0 102,selected2920 i) ≤ _ at bound
      rwa [paid2920_102] at bound)

#print axioms refund2920

private def prefix2940 (i : ℕ) : ℕ := #[360, 356, 352, 348, 344, 340, 336, 332, 328, 324, 320, 316, 312, 308, 304, 300, 296, 292, 288, 284, 280, 276, 272, 268, 264, 260, 256, 252, 248, 244, 240, 236, 232, 228, 224, 220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2940 (i : ℕ) : ℕ := rowCredit 2940 2941 1438 (min 913 (prefix2940 i)) i

private theorem chunk2940_0 : ((List.range' 0 4).map selected2940).sum=36058522104 := by
  decide +kernel

private theorem paid2940_4 : (∑ i∈Ico 0 4,selected2940 i)=36058522104 :=
  @append_credit selected2940 0 0 4 0 36058522104 (by decide) (by simp only [Ico_self,sum_empty]) chunk2940_0

private theorem chunk2940_4 : ((List.range' 4 4).map selected2940).sum=32452534007 := by
  decide +kernel

private theorem paid2940_8 : (∑ i∈Ico 0 8,selected2940 i)=68511056111 :=
  @append_credit selected2940 0 4 4 36058522104 32452534007 (by decide) paid2940_4 chunk2940_4

private theorem chunk2940_8 : ((List.range' 8 4).map selected2940).sum=29088367817 := by
  decide +kernel

private theorem paid2940_12 : (∑ i∈Ico 0 12,selected2940 i)=97599423928 :=
  @append_credit selected2940 0 8 4 68511056111 29088367817 (by decide) paid2940_8 chunk2940_8

private theorem chunk2940_12 : ((List.range' 12 4).map selected2940).sum=25953597814 := by
  decide +kernel

private theorem paid2940_16 : (∑ i∈Ico 0 16,selected2940 i)=123553021742 :=
  @append_credit selected2940 0 12 4 97599423928 25953597814 (by decide) paid2940_12 chunk2940_12

private theorem chunk2940_16 : ((List.range' 16 4).map selected2940).sum=23039054428 := by
  decide +kernel

private theorem paid2940_20 : (∑ i∈Ico 0 20,selected2940 i)=146592076170 :=
  @append_credit selected2940 0 16 4 123553021742 23039054428 (by decide) paid2940_16 chunk2940_16

private theorem chunk2940_20 : ((List.range' 20 4).map selected2940).sum=20335518076 := by
  decide +kernel

private theorem paid2940_24 : (∑ i∈Ico 0 24,selected2940 i)=166927594246 :=
  @append_credit selected2940 0 20 4 146592076170 20335518076 (by decide) paid2940_20 chunk2940_20

private theorem chunk2940_24 : ((List.range' 24 4).map selected2940).sum=17832931266 := by
  decide +kernel

private theorem paid2940_28 : (∑ i∈Ico 0 28,selected2940 i)=184760525512 :=
  @append_credit selected2940 0 24 4 166927594246 17832931266 (by decide) paid2940_24 chunk2940_24

private theorem chunk2940_28 : ((List.range' 28 4).map selected2940).sum=15523680825 := by
  decide +kernel

private theorem paid2940_32 : (∑ i∈Ico 0 32,selected2940 i)=200284206337 :=
  @append_credit selected2940 0 28 4 184760525512 15523680825 (by decide) paid2940_28 chunk2940_28

private theorem chunk2940_32 : ((List.range' 32 4).map selected2940).sum=13400272477 := by
  decide +kernel

private theorem paid2940_36 : (∑ i∈Ico 0 36,selected2940 i)=213684478814 :=
  @append_credit selected2940 0 32 4 200284206337 13400272477 (by decide) paid2940_32 chunk2940_32

private theorem chunk2940_36 : ((List.range' 36 4).map selected2940).sum=11455058506 := by
  decide +kernel

private theorem paid2940_40 : (∑ i∈Ico 0 40,selected2940 i)=225139537320 :=
  @append_credit selected2940 0 36 4 213684478814 11455058506 (by decide) paid2940_36 chunk2940_36

private theorem chunk2940_40 : ((List.range' 40 4).map selected2940).sum=9681544471 := by
  decide +kernel

private theorem paid2940_44 : (∑ i∈Ico 0 44,selected2940 i)=234821081791 :=
  @append_credit selected2940 0 40 4 225139537320 9681544471 (by decide) paid2940_40 chunk2940_40

private theorem chunk2940_44 : ((List.range' 44 4).map selected2940).sum=8073809415 := by
  decide +kernel

private theorem paid2940_48 : (∑ i∈Ico 0 48,selected2940 i)=242894891206 :=
  @append_credit selected2940 0 44 4 234821081791 8073809415 (by decide) paid2940_44 chunk2940_44

private theorem chunk2940_48 : ((List.range' 48 4).map selected2940).sum=6626080184 := by
  decide +kernel

private theorem paid2940_52 : (∑ i∈Ico 0 52,selected2940 i)=249520971390 :=
  @append_credit selected2940 0 48 4 242894891206 6626080184 (by decide) paid2940_48 chunk2940_48

private theorem chunk2940_52 : ((List.range' 52 4).map selected2940).sum=5333141171 := by
  decide +kernel

private theorem paid2940_56 : (∑ i∈Ico 0 56,selected2940 i)=254854112561 :=
  @append_credit selected2940 0 52 4 249520971390 5333141171 (by decide) paid2940_52 chunk2940_52

private theorem chunk2940_56 : ((List.range' 56 4).map selected2940).sum=4190314154 := by
  decide +kernel

private theorem paid2940_60 : (∑ i∈Ico 0 60,selected2940 i)=259044426715 :=
  @append_credit selected2940 0 56 4 254854112561 4190314154 (by decide) paid2940_56 chunk2940_56

private theorem chunk2940_60 : ((List.range' 60 4).map selected2940).sum=3193178226 := by
  decide +kernel

private theorem paid2940_64 : (∑ i∈Ico 0 64,selected2940 i)=262237604941 :=
  @append_credit selected2940 0 60 4 259044426715 3193178226 (by decide) paid2940_60 chunk2940_60

private theorem chunk2940_64 : ((List.range' 64 4).map selected2940).sum=2337761218 := by
  decide +kernel

private theorem paid2940_68 : (∑ i∈Ico 0 68,selected2940 i)=264575366159 :=
  @append_credit selected2940 0 64 4 262237604941 2337761218 (by decide) paid2940_64 chunk2940_64

private theorem chunk2940_68 : ((List.range' 68 4).map selected2940).sum=1620457356 := by
  decide +kernel

private theorem paid2940_72 : (∑ i∈Ico 0 72,selected2940 i)=266195823515 :=
  @append_credit selected2940 0 68 4 264575366159 1620457356 (by decide) paid2940_68 chunk2940_68

private theorem chunk2940_72 : ((List.range' 72 4).map selected2940).sum=1038059893 := by
  decide +kernel

private theorem paid2940_76 : (∑ i∈Ico 0 76,selected2940 i)=267233883408 :=
  @append_credit selected2940 0 72 4 266195823515 1038059893 (by decide) paid2940_72 chunk2940_72

private theorem chunk2940_76 : ((List.range' 76 4).map selected2940).sum=587662923 := by
  decide +kernel

private theorem paid2940_80 : (∑ i∈Ico 0 80,selected2940 i)=267821546331 :=
  @append_credit selected2940 0 76 4 267233883408 587662923 (by decide) paid2940_76 chunk2940_76

private theorem chunk2940_80 : ((List.range' 80 4).map selected2940).sum=266759668 := by
  decide +kernel

private theorem paid2940_84 : (∑ i∈Ico 0 84,selected2940 i)=268088305999 :=
  @append_credit selected2940 0 80 4 267821546331 266759668 (by decide) paid2940_80 chunk2940_80

private theorem chunk2940_84 : ((List.range' 84 4).map selected2940).sum=73161999 := by
  decide +kernel

private theorem paid2940_88 : (∑ i∈Ico 0 88,selected2940 i)=268161467998 :=
  @append_credit selected2940 0 84 4 268088305999 73161999 (by decide) paid2940_84 chunk2940_84

private theorem chunk2940_88 : ((List.range' 88 4).map selected2940).sum=3250663 := by
  decide +kernel

private theorem paid2940_92 : (∑ i∈Ico 0 92,selected2940 i)=268164718661 :=
  @append_credit selected2940 0 88 4 268161467998 3250663 (by decide) paid2940_88 chunk2940_88

private theorem chunk2940_92 : ((List.range' 92 4).map selected2940).sum=0 := by
  decide +kernel

private theorem paid2940_96 : (∑ i∈Ico 0 96,selected2940 i)=268164718661 :=
  @append_credit selected2940 0 92 4 268164718661 0 (by decide) paid2940_92 chunk2940_92

private theorem chunk2940_96 : ((List.range' 96 4).map selected2940).sum=0 := by
  decide +kernel

private theorem paid2940_100 : (∑ i∈Ico 0 100,selected2940 i)=268164718661 :=
  @append_credit selected2940 0 96 4 268164718661 0 (by decide) paid2940_96 chunk2940_96

private theorem chunk2940_100 : ((List.range' 100 2).map selected2940).sum=0 := by
  decide +kernel

private theorem paid2940_102 : (∑ i∈Ico 0 102,selected2940 i)=268164718661 :=
  @append_credit selected2940 0 100 2 268164718661 0 (by decide) paid2940_100 chunk2940_100

theorem refund2940 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2940≤((n+1)^2-1)^4) (higher : 2941≤J) :
    (268164718661:ℝ)*1438*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1438 m :=
  @refund_from_read n A 2940 2941 J 1438 913 268164718661 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2940 2941 1438 913 prefix2940
      change (∑ i∈Ico 0 102,selected2940 i) ≤ _ at bound
      rwa [paid2940_102] at bound)

#print axioms refund2940

end OppermannP2.D9Terminal.H730
