import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H676

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2704 (i : ℕ) : ℕ := #[242, 238, 234, 230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 13, 9, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2704 (i : ℕ) : ℕ := rowCredit 2704 2705 1326 (min 795 (prefix2704 i)) i

private theorem chunk2704_0 : ((List.range' 0 4).map selected2704).sum=20567598493 := by
  decide +kernel

private theorem paid2704_4 : (∑ i∈Ico 0 4,selected2704 i)=20567598493 :=
  @append_credit selected2704 0 0 4 0 20567598493 (by decide) (by simp only [Ico_self,sum_empty]) chunk2704_0

private theorem chunk2704_4 : ((List.range' 4 4).map selected2704).sum=17670532082 := by
  decide +kernel

private theorem paid2704_8 : (∑ i∈Ico 0 8,selected2704 i)=38238130575 :=
  @append_credit selected2704 0 4 4 20567598493 17670532082 (by decide) paid2704_4 chunk2704_4

private theorem chunk2704_8 : ((List.range' 8 4).map selected2704).sum=15027525001 := by
  decide +kernel

private theorem paid2704_12 : (∑ i∈Ico 0 12,selected2704 i)=53265655576 :=
  @append_credit selected2704 0 8 4 38238130575 15027525001 (by decide) paid2704_8 chunk2704_8

private theorem chunk2704_12 : ((List.range' 12 4).map selected2704).sum=12627406594 := by
  decide +kernel

private theorem paid2704_16 : (∑ i∈Ico 0 16,selected2704 i)=65893062170 :=
  @append_credit selected2704 0 12 4 53265655576 12627406594 (by decide) paid2704_12 chunk2704_12

private theorem chunk2704_16 : ((List.range' 16 4).map selected2704).sum=10461151238 := by
  decide +kernel

private theorem paid2704_20 : (∑ i∈Ico 0 20,selected2704 i)=76354213408 :=
  @append_credit selected2704 0 16 4 65893062170 10461151238 (by decide) paid2704_16 chunk2704_16

private theorem chunk2704_20 : ((List.range' 20 4).map selected2704).sum=8520018215 := by
  decide +kernel

private theorem paid2704_24 : (∑ i∈Ico 0 24,selected2704 i)=84874231623 :=
  @append_credit selected2704 0 20 4 76354213408 8520018215 (by decide) paid2704_20 chunk2704_20

private theorem chunk2704_24 : ((List.range' 24 4).map selected2704).sum=6795391831 := by
  decide +kernel

private theorem paid2704_28 : (∑ i∈Ico 0 28,selected2704 i)=91669623454 :=
  @append_credit selected2704 0 24 4 84874231623 6795391831 (by decide) paid2704_24 chunk2704_24

private theorem chunk2704_28 : ((List.range' 28 4).map selected2704).sum=5280164823 := by
  decide +kernel

private theorem paid2704_32 : (∑ i∈Ico 0 32,selected2704 i)=96949788277 :=
  @append_credit selected2704 0 28 4 91669623454 5280164823 (by decide) paid2704_28 chunk2704_28

private theorem chunk2704_32 : ((List.range' 32 4).map selected2704).sum=3967629905 := by
  decide +kernel

private theorem paid2704_36 : (∑ i∈Ico 0 36,selected2704 i)=100917418182 :=
  @append_credit selected2704 0 32 4 96949788277 3967629905 (by decide) paid2704_32 chunk2704_32

private theorem chunk2704_36 : ((List.range' 36 4).map selected2704).sum=2851517582 := by
  decide +kernel

private theorem paid2704_40 : (∑ i∈Ico 0 40,selected2704 i)=103768935764 :=
  @append_credit selected2704 0 36 4 100917418182 2851517582 (by decide) paid2704_36 chunk2704_36

private theorem chunk2704_40 : ((List.range' 40 4).map selected2704).sum=1926401506 := by
  decide +kernel

private theorem paid2704_44 : (∑ i∈Ico 0 44,selected2704 i)=105695337270 :=
  @append_credit selected2704 0 40 4 103768935764 1926401506 (by decide) paid2704_40 chunk2704_40

private theorem chunk2704_44 : ((List.range' 44 4).map selected2704).sum=1187434918 := by
  decide +kernel

private theorem paid2704_48 : (∑ i∈Ico 0 48,selected2704 i)=106882772188 :=
  @append_credit selected2704 0 44 4 105695337270 1187434918 (by decide) paid2704_44 chunk2704_44

private theorem chunk2704_48 : ((List.range' 48 4).map selected2704).sum=630276654 := by
  decide +kernel

private theorem paid2704_52 : (∑ i∈Ico 0 52,selected2704 i)=107513048842 :=
  @append_credit selected2704 0 48 4 106882772188 630276654 (by decide) paid2704_48 chunk2704_48

private theorem chunk2704_52 : ((List.range' 52 4).map selected2704).sum=251189528 := by
  decide +kernel

private theorem paid2704_56 : (∑ i∈Ico 0 56,selected2704 i)=107764238370 :=
  @append_credit selected2704 0 52 4 107513048842 251189528 (by decide) paid2704_52 chunk2704_52

private theorem chunk2704_56 : ((List.range' 56 4).map selected2704).sum=46995622 := by
  decide +kernel

private theorem paid2704_60 : (∑ i∈Ico 0 60,selected2704 i)=107811233992 :=
  @append_credit selected2704 0 56 4 107764238370 46995622 (by decide) paid2704_56 chunk2704_56

private theorem chunk2704_60 : ((List.range' 60 4).map selected2704).sum=81128 := by
  decide +kernel

private theorem paid2704_64 : (∑ i∈Ico 0 64,selected2704 i)=107811315120 :=
  @append_credit selected2704 0 60 4 107811233992 81128 (by decide) paid2704_60 chunk2704_60

private theorem chunk2704_64 : ((List.range' 64 4).map selected2704).sum=0 := by
  decide +kernel

private theorem paid2704_68 : (∑ i∈Ico 0 68,selected2704 i)=107811315120 :=
  @append_credit selected2704 0 64 4 107811315120 0 (by decide) paid2704_64 chunk2704_64

private theorem chunk2704_68 : ((List.range' 68 4).map selected2704).sum=0 := by
  decide +kernel

private theorem paid2704_72 : (∑ i∈Ico 0 72,selected2704 i)=107811315120 :=
  @append_credit selected2704 0 68 4 107811315120 0 (by decide) paid2704_68 chunk2704_68

private theorem chunk2704_72 : ((List.range' 72 4).map selected2704).sum=0 := by
  decide +kernel

private theorem paid2704_76 : (∑ i∈Ico 0 76,selected2704 i)=107811315120 :=
  @append_credit selected2704 0 72 4 107811315120 0 (by decide) paid2704_72 chunk2704_72

private theorem chunk2704_76 : ((List.range' 76 4).map selected2704).sum=0 := by
  decide +kernel

private theorem paid2704_80 : (∑ i∈Ico 0 80,selected2704 i)=107811315120 :=
  @append_credit selected2704 0 76 4 107811315120 0 (by decide) paid2704_76 chunk2704_76

private theorem chunk2704_80 : ((List.range' 80 4).map selected2704).sum=0 := by
  decide +kernel

private theorem paid2704_84 : (∑ i∈Ico 0 84,selected2704 i)=107811315120 :=
  @append_credit selected2704 0 80 4 107811315120 0 (by decide) paid2704_80 chunk2704_80

private theorem chunk2704_84 : ((List.range' 84 4).map selected2704).sum=0 := by
  decide +kernel

private theorem paid2704_88 : (∑ i∈Ico 0 88,selected2704 i)=107811315120 :=
  @append_credit selected2704 0 84 4 107811315120 0 (by decide) paid2704_84 chunk2704_84

private theorem chunk2704_88 : ((List.range' 88 4).map selected2704).sum=0 := by
  decide +kernel

private theorem paid2704_92 : (∑ i∈Ico 0 92,selected2704 i)=107811315120 :=
  @append_credit selected2704 0 88 4 107811315120 0 (by decide) paid2704_88 chunk2704_88

private theorem chunk2704_92 : ((List.range' 92 4).map selected2704).sum=0 := by
  decide +kernel

private theorem paid2704_96 : (∑ i∈Ico 0 96,selected2704 i)=107811315120 :=
  @append_credit selected2704 0 92 4 107811315120 0 (by decide) paid2704_92 chunk2704_92

private theorem chunk2704_96 : ((List.range' 96 4).map selected2704).sum=0 := by
  decide +kernel

private theorem paid2704_100 : (∑ i∈Ico 0 100,selected2704 i)=107811315120 :=
  @append_credit selected2704 0 96 4 107811315120 0 (by decide) paid2704_96 chunk2704_96

private theorem chunk2704_100 : ((List.range' 100 2).map selected2704).sum=0 := by
  decide +kernel

private theorem paid2704_102 : (∑ i∈Ico 0 102,selected2704 i)=107811315120 :=
  @append_credit selected2704 0 100 2 107811315120 0 (by decide) paid2704_100 chunk2704_100

theorem refund2704 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2704≤((n+1)^2-1)^4) (higher : 2705≤J) :
    (107811315120:ℝ)*1326*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1326 m :=
  @refund_from_read n A 2704 2705 J 1326 795 107811315120 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2704 2705 1326 795 prefix2704
      change (∑ i∈Ico 0 102,selected2704 i) ≤ _ at bound
      rwa [paid2704_102] at bound)

#print axioms refund2704

private def prefix2720 (i : ℕ) : ℕ := #[250, 246, 242, 238, 234, 230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 21, 17, 13, 9, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2720 (i : ℕ) : ℕ := rowCredit 2720 2721 1326 (min 803 (prefix2720 i)) i

private theorem chunk2720_0 : ((List.range' 0 4).map selected2720).sum=21943990191 := by
  decide +kernel

private theorem paid2720_4 : (∑ i∈Ico 0 4,selected2720 i)=21943990191 :=
  @append_credit selected2720 0 0 4 0 21943990191 (by decide) (by simp only [Ico_self,sum_empty]) chunk2720_0

private theorem chunk2720_4 : ((List.range' 4 4).map selected2720).sum=18941717523 := by
  decide +kernel

private theorem paid2720_8 : (∑ i∈Ico 0 8,selected2720 i)=40885707714 :=
  @append_credit selected2720 0 4 4 21943990191 18941717523 (by decide) paid2720_4 chunk2720_4

private theorem chunk2720_8 : ((List.range' 8 4).map selected2720).sum=16196248279 := by
  decide +kernel

private theorem paid2720_12 : (∑ i∈Ico 0 12,selected2720 i)=57081955993 :=
  @append_credit selected2720 0 8 4 40885707714 16196248279 (by decide) paid2720_8 chunk2720_8

private theorem chunk2720_12 : ((List.range' 12 4).map selected2720).sum=13696148781 := by
  decide +kernel

private theorem paid2720_16 : (∑ i∈Ico 0 16,selected2720 i)=70778104774 :=
  @append_credit selected2720 0 12 4 57081955993 13696148781 (by decide) paid2720_12 chunk2720_12

private theorem chunk2720_16 : ((List.range' 16 4).map selected2720).sum=11432235400 := by
  decide +kernel

private theorem paid2720_20 : (∑ i∈Ico 0 20,selected2720 i)=82210340174 :=
  @append_credit selected2720 0 16 4 70778104774 11432235400 (by decide) paid2720_16 chunk2720_16

private theorem chunk2720_20 : ((List.range' 20 4).map selected2720).sum=9395586681 := by
  decide +kernel

private theorem paid2720_24 : (∑ i∈Ico 0 24,selected2720 i)=91605926855 :=
  @append_credit selected2720 0 20 4 82210340174 9395586681 (by decide) paid2720_20 chunk2720_20

private theorem chunk2720_24 : ((List.range' 24 4).map selected2720).sum=7577344189 := by
  decide +kernel

private theorem paid2720_28 : (∑ i∈Ico 0 28,selected2720 i)=99183271044 :=
  @append_credit selected2720 0 24 4 91605926855 7577344189 (by decide) paid2720_24 chunk2720_24

private theorem chunk2720_28 : ((List.range' 28 4).map selected2720).sum=5970237871 := by
  decide +kernel

private theorem paid2720_32 : (∑ i∈Ico 0 32,selected2720 i)=105153508915 :=
  @append_credit selected2720 0 28 4 99183271044 5970237871 (by decide) paid2720_28 chunk2720_28

private theorem chunk2720_32 : ((List.range' 32 4).map selected2720).sum=4567380145 := by
  decide +kernel

private theorem paid2720_36 : (∑ i∈Ico 0 36,selected2720 i)=109720889060 :=
  @append_credit selected2720 0 32 4 105153508915 4567380145 (by decide) paid2720_32 chunk2720_32

private theorem chunk2720_36 : ((List.range' 36 4).map selected2720).sum=3362289646 := by
  decide +kernel

private theorem paid2720_40 : (∑ i∈Ico 0 40,selected2720 i)=113083178706 :=
  @append_credit selected2720 0 36 4 109720889060 3362289646 (by decide) paid2720_36 chunk2720_36

private theorem chunk2720_40 : ((List.range' 40 4).map selected2720).sum=2349355478 := by
  decide +kernel

private theorem paid2720_44 : (∑ i∈Ico 0 44,selected2720 i)=115432534184 :=
  @append_credit selected2720 0 40 4 113083178706 2349355478 (by decide) paid2720_40 chunk2720_40

private theorem chunk2720_44 : ((List.range' 44 4).map selected2720).sum=1523547998 := by
  decide +kernel

private theorem paid2720_48 : (∑ i∈Ico 0 48,selected2720 i)=116956082182 :=
  @append_credit selected2720 0 44 4 115432534184 1523547998 (by decide) paid2720_44 chunk2720_44

private theorem chunk2720_48 : ((List.range' 48 4).map selected2720).sum=880325423 := by
  decide +kernel

private theorem paid2720_52 : (∑ i∈Ico 0 52,selected2720 i)=117836407605 :=
  @append_credit selected2720 0 48 4 116956082182 880325423 (by decide) paid2720_48 chunk2720_48

private theorem chunk2720_52 : ((List.range' 52 4).map selected2720).sum=415751052 := by
  decide +kernel

private theorem paid2720_56 : (∑ i∈Ico 0 56,selected2720 i)=118252158657 :=
  @append_credit selected2720 0 52 4 117836407605 415751052 (by decide) paid2720_52 chunk2720_52

private theorem chunk2720_56 : ((List.range' 56 4).map selected2720).sum=126444345 := by
  decide +kernel

private theorem paid2720_60 : (∑ i∈Ico 0 60,selected2720 i)=118378603002 :=
  @append_credit selected2720 0 56 4 118252158657 126444345 (by decide) paid2720_56 chunk2720_56

private theorem chunk2720_60 : ((List.range' 60 4).map selected2720).sum=8790281 := by
  decide +kernel

private theorem paid2720_64 : (∑ i∈Ico 0 64,selected2720 i)=118387393283 :=
  @append_credit selected2720 0 60 4 118378603002 8790281 (by decide) paid2720_60 chunk2720_60

private theorem chunk2720_64 : ((List.range' 64 4).map selected2720).sum=0 := by
  decide +kernel

private theorem paid2720_68 : (∑ i∈Ico 0 68,selected2720 i)=118387393283 :=
  @append_credit selected2720 0 64 4 118387393283 0 (by decide) paid2720_64 chunk2720_64

private theorem chunk2720_68 : ((List.range' 68 4).map selected2720).sum=0 := by
  decide +kernel

private theorem paid2720_72 : (∑ i∈Ico 0 72,selected2720 i)=118387393283 :=
  @append_credit selected2720 0 68 4 118387393283 0 (by decide) paid2720_68 chunk2720_68

private theorem chunk2720_72 : ((List.range' 72 4).map selected2720).sum=0 := by
  decide +kernel

private theorem paid2720_76 : (∑ i∈Ico 0 76,selected2720 i)=118387393283 :=
  @append_credit selected2720 0 72 4 118387393283 0 (by decide) paid2720_72 chunk2720_72

private theorem chunk2720_76 : ((List.range' 76 4).map selected2720).sum=0 := by
  decide +kernel

private theorem paid2720_80 : (∑ i∈Ico 0 80,selected2720 i)=118387393283 :=
  @append_credit selected2720 0 76 4 118387393283 0 (by decide) paid2720_76 chunk2720_76

private theorem chunk2720_80 : ((List.range' 80 4).map selected2720).sum=0 := by
  decide +kernel

private theorem paid2720_84 : (∑ i∈Ico 0 84,selected2720 i)=118387393283 :=
  @append_credit selected2720 0 80 4 118387393283 0 (by decide) paid2720_80 chunk2720_80

private theorem chunk2720_84 : ((List.range' 84 4).map selected2720).sum=0 := by
  decide +kernel

private theorem paid2720_88 : (∑ i∈Ico 0 88,selected2720 i)=118387393283 :=
  @append_credit selected2720 0 84 4 118387393283 0 (by decide) paid2720_84 chunk2720_84

private theorem chunk2720_88 : ((List.range' 88 4).map selected2720).sum=0 := by
  decide +kernel

private theorem paid2720_92 : (∑ i∈Ico 0 92,selected2720 i)=118387393283 :=
  @append_credit selected2720 0 88 4 118387393283 0 (by decide) paid2720_88 chunk2720_88

private theorem chunk2720_92 : ((List.range' 92 4).map selected2720).sum=0 := by
  decide +kernel

private theorem paid2720_96 : (∑ i∈Ico 0 96,selected2720 i)=118387393283 :=
  @append_credit selected2720 0 92 4 118387393283 0 (by decide) paid2720_92 chunk2720_92

private theorem chunk2720_96 : ((List.range' 96 4).map selected2720).sum=0 := by
  decide +kernel

private theorem paid2720_100 : (∑ i∈Ico 0 100,selected2720 i)=118387393283 :=
  @append_credit selected2720 0 96 4 118387393283 0 (by decide) paid2720_96 chunk2720_96

private theorem chunk2720_100 : ((List.range' 100 2).map selected2720).sum=0 := by
  decide +kernel

private theorem paid2720_102 : (∑ i∈Ico 0 102,selected2720 i)=118387393283 :=
  @append_credit selected2720 0 100 2 118387393283 0 (by decide) paid2720_100 chunk2720_100

theorem refund2720 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2720≤((n+1)^2-1)^4) (higher : 2721≤J) :
    (118387393283:ℝ)*1326*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1326 m :=
  @refund_from_read n A 2720 2721 J 1326 803 118387393283 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2720 2721 1326 803 prefix2720
      change (∑ i∈Ico 0 102,selected2720 i) ≤ _ at bound
      rwa [paid2720_102] at bound)

#print axioms refund2720

end OppermannP2.D9Terminal.H676
