import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H697

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2788 (i : ℕ) : ℕ := #[284, 280, 276, 272, 268, 264, 260, 256, 252, 248, 244, 240, 236, 232, 228, 224, 220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2788 (i : ℕ) : ℕ := rowCredit 2788 2789 1372 (min 837 (prefix2788 i)) i

private theorem chunk2788_0 : ((List.range' 0 4).map selected2788).sum=25702817002 := by
  decide +kernel

private theorem paid2788_4 : (∑ i∈Ico 0 4,selected2788 i)=25702817002 :=
  @append_credit selected2788 0 0 4 0 25702817002 (by decide) (by simp only [Ico_self,sum_empty]) chunk2788_0

private theorem chunk2788_4 : ((List.range' 4 4).map selected2788).sum=22557211796 := by
  decide +kernel

private theorem paid2788_8 : (∑ i∈Ico 0 8,selected2788 i)=48260028798 :=
  @append_credit selected2788 0 4 4 25702817002 22557211796 (by decide) paid2788_4 chunk2788_4

private theorem chunk2788_8 : ((List.range' 8 4).map selected2788).sum=19657386664 := by
  decide +kernel

private theorem paid2788_12 : (∑ i∈Ico 0 12,selected2788 i)=67917415462 :=
  @append_credit selected2788 0 8 4 48260028798 19657386664 (by decide) paid2788_8 chunk2788_8

private theorem chunk2788_12 : ((List.range' 12 4).map selected2788).sum=16991780677 := by
  decide +kernel

private theorem paid2788_16 : (∑ i∈Ico 0 16,selected2788 i)=84909196139 :=
  @append_credit selected2788 0 12 4 67917415462 16991780677 (by decide) paid2788_12 chunk2788_12

private theorem chunk2788_16 : ((List.range' 16 4).map selected2788).sum=14551327562 := by
  decide +kernel

private theorem paid2788_20 : (∑ i∈Ico 0 20,selected2788 i)=99460523701 :=
  @append_credit selected2788 0 16 4 84909196139 14551327562 (by decide) paid2788_16 chunk2788_16

private theorem chunk2788_20 : ((List.range' 20 4).map selected2788).sum=12327114621 := by
  decide +kernel

private theorem paid2788_24 : (∑ i∈Ico 0 24,selected2788 i)=111787638322 :=
  @append_credit selected2788 0 20 4 99460523701 12327114621 (by decide) paid2788_20 chunk2788_20

private theorem chunk2788_24 : ((List.range' 24 4).map selected2788).sum=10310025224 := by
  decide +kernel

private theorem paid2788_28 : (∑ i∈Ico 0 28,selected2788 i)=122097663546 :=
  @append_credit selected2788 0 24 4 111787638322 10310025224 (by decide) paid2788_24 chunk2788_24

private theorem chunk2788_28 : ((List.range' 28 4).map selected2788).sum=8492736672 := by
  decide +kernel

private theorem paid2788_32 : (∑ i∈Ico 0 32,selected2788 i)=130590400218 :=
  @append_credit selected2788 0 28 4 122097663546 8492736672 (by decide) paid2788_28 chunk2788_28

private theorem chunk2788_32 : ((List.range' 32 4).map selected2788).sum=6868210635 := by
  decide +kernel

private theorem paid2788_36 : (∑ i∈Ico 0 36,selected2788 i)=137458610853 :=
  @append_credit selected2788 0 32 4 130590400218 6868210635 (by decide) paid2788_32 chunk2788_32

private theorem chunk2788_36 : ((List.range' 36 4).map selected2788).sum=5429642323 := by
  decide +kernel

private theorem paid2788_40 : (∑ i∈Ico 0 40,selected2788 i)=142888253176 :=
  @append_credit selected2788 0 36 4 137458610853 5429642323 (by decide) paid2788_36 chunk2788_36

private theorem chunk2788_40 : ((List.range' 40 4).map selected2788).sum=4171146888 := by
  decide +kernel

private theorem paid2788_44 : (∑ i∈Ico 0 44,selected2788 i)=147059400064 :=
  @append_credit selected2788 0 40 4 142888253176 4171146888 (by decide) paid2788_40 chunk2788_40

private theorem chunk2788_44 : ((List.range' 44 4).map selected2788).sum=3087388103 := by
  decide +kernel

private theorem paid2788_48 : (∑ i∈Ico 0 48,selected2788 i)=150146788167 :=
  @append_credit selected2788 0 44 4 147059400064 3087388103 (by decide) paid2788_44 chunk2788_44

private theorem chunk2788_48 : ((List.range' 48 4).map selected2788).sum=2173401236 := by
  decide +kernel

private theorem paid2788_52 : (∑ i∈Ico 0 52,selected2788 i)=152320189403 :=
  @append_credit selected2788 0 48 4 150146788167 2173401236 (by decide) paid2788_48 chunk2788_48

private theorem chunk2788_52 : ((List.range' 52 4).map selected2788).sum=1424785775 := by
  decide +kernel

private theorem paid2788_56 : (∑ i∈Ico 0 56,selected2788 i)=153744975178 :=
  @append_credit selected2788 0 52 4 152320189403 1424785775 (by decide) paid2788_52 chunk2788_52

private theorem chunk2788_56 : ((List.range' 56 4).map selected2788).sum=837653330 := by
  decide +kernel

private theorem paid2788_60 : (∑ i∈Ico 0 60,selected2788 i)=154582628508 :=
  @append_credit selected2788 0 56 4 153744975178 837653330 (by decide) paid2788_56 chunk2788_56

private theorem chunk2788_60 : ((List.range' 60 4).map selected2788).sum=408547021 := by
  decide +kernel

private theorem paid2788_64 : (∑ i∈Ico 0 64,selected2788 i)=154991175529 :=
  @append_credit selected2788 0 60 4 154582628508 408547021 (by decide) paid2788_60 chunk2788_60

private theorem chunk2788_64 : ((List.range' 64 4).map selected2788).sum=134480009 := by
  decide +kernel

private theorem paid2788_68 : (∑ i∈Ico 0 68,selected2788 i)=155125655538 :=
  @append_credit selected2788 0 64 4 154991175529 134480009 (by decide) paid2788_64 chunk2788_64

private theorem chunk2788_68 : ((List.range' 68 4).map selected2788).sum=12833524 := by
  decide +kernel

private theorem paid2788_72 : (∑ i∈Ico 0 72,selected2788 i)=155138489062 :=
  @append_credit selected2788 0 68 4 155125655538 12833524 (by decide) paid2788_68 chunk2788_68

private theorem chunk2788_72 : ((List.range' 72 4).map selected2788).sum=0 := by
  decide +kernel

private theorem paid2788_76 : (∑ i∈Ico 0 76,selected2788 i)=155138489062 :=
  @append_credit selected2788 0 72 4 155138489062 0 (by decide) paid2788_72 chunk2788_72

private theorem chunk2788_76 : ((List.range' 76 4).map selected2788).sum=0 := by
  decide +kernel

private theorem paid2788_80 : (∑ i∈Ico 0 80,selected2788 i)=155138489062 :=
  @append_credit selected2788 0 76 4 155138489062 0 (by decide) paid2788_76 chunk2788_76

private theorem chunk2788_80 : ((List.range' 80 4).map selected2788).sum=0 := by
  decide +kernel

private theorem paid2788_84 : (∑ i∈Ico 0 84,selected2788 i)=155138489062 :=
  @append_credit selected2788 0 80 4 155138489062 0 (by decide) paid2788_80 chunk2788_80

private theorem chunk2788_84 : ((List.range' 84 4).map selected2788).sum=0 := by
  decide +kernel

private theorem paid2788_88 : (∑ i∈Ico 0 88,selected2788 i)=155138489062 :=
  @append_credit selected2788 0 84 4 155138489062 0 (by decide) paid2788_84 chunk2788_84

private theorem chunk2788_88 : ((List.range' 88 4).map selected2788).sum=0 := by
  decide +kernel

private theorem paid2788_92 : (∑ i∈Ico 0 92,selected2788 i)=155138489062 :=
  @append_credit selected2788 0 88 4 155138489062 0 (by decide) paid2788_88 chunk2788_88

private theorem chunk2788_92 : ((List.range' 92 4).map selected2788).sum=0 := by
  decide +kernel

private theorem paid2788_96 : (∑ i∈Ico 0 96,selected2788 i)=155138489062 :=
  @append_credit selected2788 0 92 4 155138489062 0 (by decide) paid2788_92 chunk2788_92

private theorem chunk2788_96 : ((List.range' 96 4).map selected2788).sum=0 := by
  decide +kernel

private theorem paid2788_100 : (∑ i∈Ico 0 100,selected2788 i)=155138489062 :=
  @append_credit selected2788 0 96 4 155138489062 0 (by decide) paid2788_96 chunk2788_96

private theorem chunk2788_100 : ((List.range' 100 2).map selected2788).sum=0 := by
  decide +kernel

private theorem paid2788_102 : (∑ i∈Ico 0 102,selected2788 i)=155138489062 :=
  @append_credit selected2788 0 100 2 155138489062 0 (by decide) paid2788_100 chunk2788_100

theorem refund2788 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2788≤((n+1)^2-1)^4) (higher : 2789≤J) :
    (155138489062:ℝ)*1372*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1372 m :=
  @refund_from_read n A 2788 2789 J 1372 837 155138489062 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2788 2789 1372 837 prefix2788
      change (∑ i∈Ico 0 102,selected2788 i) ≤ _ at bound
      rwa [paid2788_102] at bound)

#print axioms refund2788

private def prefix2809 (i : ℕ) : ℕ := #[294, 290, 286, 282, 278, 274, 270, 266, 262, 258, 254, 250, 246, 242, 238, 234, 230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2809 (i : ℕ) : ℕ := rowCredit 2809 2810 1372 (min 847 (prefix2809 i)) i

private theorem chunk2809_0 : ((List.range' 0 4).map selected2809).sum=27565687986 := by
  decide +kernel

private theorem paid2809_4 : (∑ i∈Ico 0 4,selected2809 i)=27565687986 :=
  @append_credit selected2809 0 0 4 0 27565687986 (by decide) (by simp only [Ico_self,sum_empty]) chunk2809_0

private theorem chunk2809_4 : ((List.range' 4 4).map selected2809).sum=24292900409 := by
  decide +kernel

private theorem paid2809_8 : (∑ i∈Ico 0 8,selected2809 i)=51858588395 :=
  @append_credit selected2809 0 4 4 27565687986 24292900409 (by decide) paid2809_4 chunk2809_4

private theorem chunk2809_8 : ((List.range' 8 4).map selected2809).sum=21269652660 := by
  decide +kernel

private theorem paid2809_12 : (∑ i∈Ico 0 12,selected2809 i)=73128241055 :=
  @append_credit selected2809 0 8 4 51858588395 21269652660 (by decide) paid2809_8 chunk2809_8

private theorem chunk2809_12 : ((List.range' 12 4).map selected2809).sum=18484063494 := by
  decide +kernel

private theorem paid2809_16 : (∑ i∈Ico 0 16,selected2809 i)=91612304549 :=
  @append_credit selected2809 0 12 4 73128241055 18484063494 (by decide) paid2809_12 chunk2809_12

private theorem chunk2809_16 : ((List.range' 16 4).map selected2809).sum=15926891906 := by
  decide +kernel

private theorem paid2809_20 : (∑ i∈Ico 0 20,selected2809 i)=107539196455 :=
  @append_credit selected2809 0 16 4 91612304549 15926891906 (by decide) paid2809_16 chunk2809_16

private theorem chunk2809_20 : ((List.range' 20 4).map selected2809).sum=13589022991 := by
  decide +kernel

private theorem paid2809_24 : (∑ i∈Ico 0 24,selected2809 i)=121128219446 :=
  @append_credit selected2809 0 20 4 107539196455 13589022991 (by decide) paid2809_20 chunk2809_20

private theorem chunk2809_24 : ((List.range' 24 4).map selected2809).sum=11461050335 := by
  decide +kernel

private theorem paid2809_28 : (∑ i∈Ico 0 28,selected2809 i)=132589269781 :=
  @append_credit selected2809 0 24 4 121128219446 11461050335 (by decide) paid2809_24 chunk2809_24

private theorem chunk2809_28 : ((List.range' 28 4).map selected2809).sum=9535477170 := by
  decide +kernel

private theorem paid2809_32 : (∑ i∈Ico 0 32,selected2809 i)=142124746951 :=
  @append_credit selected2809 0 28 4 132589269781 9535477170 (by decide) paid2809_28 chunk2809_28

private theorem chunk2809_32 : ((List.range' 32 4).map selected2809).sum=7805071553 := by
  decide +kernel

private theorem paid2809_36 : (∑ i∈Ico 0 36,selected2809 i)=149929818504 :=
  @append_credit selected2809 0 32 4 142124746951 7805071553 (by decide) paid2809_32 chunk2809_32

private theorem chunk2809_36 : ((List.range' 36 4).map selected2809).sum=6262788796 := by
  decide +kernel

private theorem paid2809_40 : (∑ i∈Ico 0 40,selected2809 i)=156192607300 :=
  @append_credit selected2809 0 36 4 149929818504 6262788796 (by decide) paid2809_36 chunk2809_36

private theorem chunk2809_40 : ((List.range' 40 4).map selected2809).sum=4902548610 := by
  decide +kernel

private theorem paid2809_44 : (∑ i∈Ico 0 44,selected2809 i)=161095155910 :=
  @append_credit selected2809 0 40 4 156192607300 4902548610 (by decide) paid2809_40 chunk2809_40

private theorem chunk2809_44 : ((List.range' 44 4).map selected2809).sum=3718828754 := by
  decide +kernel

private theorem paid2809_48 : (∑ i∈Ico 0 48,selected2809 i)=164813984664 :=
  @append_credit selected2809 0 44 4 161095155910 3718828754 (by decide) paid2809_44 chunk2809_44

private theorem chunk2809_48 : ((List.range' 48 4).map selected2809).sum=2706455195 := by
  decide +kernel

private theorem paid2809_52 : (∑ i∈Ico 0 52,selected2809 i)=167520439859 :=
  @append_credit selected2809 0 48 4 164813984664 2706455195 (by decide) paid2809_48 chunk2809_48

private theorem chunk2809_52 : ((List.range' 52 4).map selected2809).sum=1860825167 := by
  decide +kernel

private theorem paid2809_56 : (∑ i∈Ico 0 56,selected2809 i)=169381265026 :=
  @append_credit selected2809 0 52 4 167520439859 1860825167 (by decide) paid2809_52 chunk2809_52

private theorem chunk2809_56 : ((List.range' 56 4).map selected2809).sum=1177855315 := by
  decide +kernel

private theorem paid2809_60 : (∑ i∈Ico 0 60,selected2809 i)=170559120341 :=
  @append_credit selected2809 0 56 4 169381265026 1177855315 (by decide) paid2809_56 chunk2809_56

private theorem chunk2809_60 : ((List.range' 60 4).map selected2809).sum=653877902 := by
  decide +kernel

private theorem paid2809_64 : (∑ i∈Ico 0 64,selected2809 i)=171212998243 :=
  @append_credit selected2809 0 60 4 170559120341 653877902 (by decide) paid2809_60 chunk2809_60

private theorem chunk2809_64 : ((List.range' 64 4).map selected2809).sum=285696568 := by
  decide +kernel

private theorem paid2809_68 : (∑ i∈Ico 0 68,selected2809 i)=171498694811 :=
  @append_credit selected2809 0 64 4 171212998243 285696568 (by decide) paid2809_64 chunk2809_64

private theorem chunk2809_68 : ((List.range' 68 4).map selected2809).sum=70571318 := by
  decide +kernel

private theorem paid2809_72 : (∑ i∈Ico 0 72,selected2809 i)=171569266129 :=
  @append_credit selected2809 0 68 4 171498694811 70571318 (by decide) paid2809_68 chunk2809_68

private theorem chunk2809_72 : ((List.range' 72 4).map selected2809).sum=1805237 := by
  decide +kernel

private theorem paid2809_76 : (∑ i∈Ico 0 76,selected2809 i)=171571071366 :=
  @append_credit selected2809 0 72 4 171569266129 1805237 (by decide) paid2809_72 chunk2809_72

private theorem chunk2809_76 : ((List.range' 76 4).map selected2809).sum=0 := by
  decide +kernel

private theorem paid2809_80 : (∑ i∈Ico 0 80,selected2809 i)=171571071366 :=
  @append_credit selected2809 0 76 4 171571071366 0 (by decide) paid2809_76 chunk2809_76

private theorem chunk2809_80 : ((List.range' 80 4).map selected2809).sum=0 := by
  decide +kernel

private theorem paid2809_84 : (∑ i∈Ico 0 84,selected2809 i)=171571071366 :=
  @append_credit selected2809 0 80 4 171571071366 0 (by decide) paid2809_80 chunk2809_80

private theorem chunk2809_84 : ((List.range' 84 4).map selected2809).sum=0 := by
  decide +kernel

private theorem paid2809_88 : (∑ i∈Ico 0 88,selected2809 i)=171571071366 :=
  @append_credit selected2809 0 84 4 171571071366 0 (by decide) paid2809_84 chunk2809_84

private theorem chunk2809_88 : ((List.range' 88 4).map selected2809).sum=0 := by
  decide +kernel

private theorem paid2809_92 : (∑ i∈Ico 0 92,selected2809 i)=171571071366 :=
  @append_credit selected2809 0 88 4 171571071366 0 (by decide) paid2809_88 chunk2809_88

private theorem chunk2809_92 : ((List.range' 92 4).map selected2809).sum=0 := by
  decide +kernel

private theorem paid2809_96 : (∑ i∈Ico 0 96,selected2809 i)=171571071366 :=
  @append_credit selected2809 0 92 4 171571071366 0 (by decide) paid2809_92 chunk2809_92

private theorem chunk2809_96 : ((List.range' 96 4).map selected2809).sum=0 := by
  decide +kernel

private theorem paid2809_100 : (∑ i∈Ico 0 100,selected2809 i)=171571071366 :=
  @append_credit selected2809 0 96 4 171571071366 0 (by decide) paid2809_96 chunk2809_96

private theorem chunk2809_100 : ((List.range' 100 2).map selected2809).sum=0 := by
  decide +kernel

private theorem paid2809_102 : (∑ i∈Ico 0 102,selected2809 i)=171571071366 :=
  @append_credit selected2809 0 100 2 171571071366 0 (by decide) paid2809_100 chunk2809_100

theorem refund2809 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2809≤((n+1)^2-1)^4) (higher : 2810≤J) :
    (171571071366:ℝ)*1372*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1372 m :=
  @refund_from_read n A 2809 2810 J 1372 847 171571071366 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2809 2810 1372 847 prefix2809
      change (∑ i∈Ico 0 102,selected2809 i) ≤ _ at bound
      rwa [paid2809_102] at bound)

#print axioms refund2809

end OppermannP2.D9Terminal.H697
