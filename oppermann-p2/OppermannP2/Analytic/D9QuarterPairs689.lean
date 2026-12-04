import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H689

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2756 (i : ℕ) : ℕ := #[268, 264, 260, 256, 252, 248, 244, 240, 236, 232, 228, 224, 220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2756 (i : ℕ) : ℕ := rowCredit 2756 2757 1352 (min 821 (prefix2756 i)) i

private theorem chunk2756_0 : ((List.range' 0 4).map selected2756).sum=23867318087 := by
  decide +kernel

private theorem paid2756_4 : (∑ i∈Ico 0 4,selected2756 i)=23867318087 :=
  @append_credit selected2756 0 0 4 0 23867318087 (by decide) (by simp only [Ico_self,sum_empty]) chunk2756_0

private theorem chunk2756_4 : ((List.range' 4 4).map selected2756).sum=20795165875 := by
  decide +kernel

private theorem paid2756_8 : (∑ i∈Ico 0 8,selected2756 i)=44662483962 :=
  @append_credit selected2756 0 4 4 23867318087 20795165875 (by decide) paid2756_4 chunk2756_4

private theorem chunk2756_8 : ((List.range' 8 4).map selected2756).sum=17972959690 := by
  decide +kernel

private theorem paid2756_12 : (∑ i∈Ico 0 12,selected2756 i)=62635443652 :=
  @append_credit selected2756 0 8 4 44662483962 17972959690 (by decide) paid2756_8 chunk2756_8

private theorem chunk2756_12 : ((List.range' 12 4).map selected2756).sum=15389223796 := by
  decide +kernel

private theorem paid2756_16 : (∑ i∈Ico 0 16,selected2756 i)=78024667448 :=
  @append_credit selected2756 0 12 4 62635443652 15389223796 (by decide) paid2756_12 chunk2756_12

private theorem chunk2756_16 : ((List.range' 16 4).map selected2756).sum=13034853709 := by
  decide +kernel

private theorem paid2756_20 : (∑ i∈Ico 0 20,selected2756 i)=91059521157 :=
  @append_credit selected2756 0 16 4 78024667448 13034853709 (by decide) paid2756_16 chunk2756_16

private theorem chunk2756_20 : ((List.range' 20 4).map selected2756).sum=10900947104 := by
  decide +kernel

private theorem paid2756_24 : (∑ i∈Ico 0 24,selected2756 i)=101960468261 :=
  @append_credit selected2756 0 20 4 91059521157 10900947104 (by decide) paid2756_20 chunk2756_20

private theorem chunk2756_24 : ((List.range' 24 4).map selected2756).sum=8978523292 := by
  decide +kernel

private theorem paid2756_28 : (∑ i∈Ico 0 28,selected2756 i)=110938991553 :=
  @append_credit selected2756 0 24 4 101960468261 8978523292 (by decide) paid2756_24 chunk2756_24

private theorem chunk2756_28 : ((List.range' 28 4).map selected2756).sum=7260291319 := by
  decide +kernel

private theorem paid2756_32 : (∑ i∈Ico 0 32,selected2756 i)=118199282872 :=
  @append_credit selected2756 0 28 4 110938991553 7260291319 (by decide) paid2756_28 chunk2756_28

private theorem chunk2756_32 : ((List.range' 32 4).map selected2756).sum=5739287701 := by
  decide +kernel

private theorem paid2756_36 : (∑ i∈Ico 0 36,selected2756 i)=123938570573 :=
  @append_credit selected2756 0 32 4 118199282872 5739287701 (by decide) paid2756_32 chunk2756_32

private theorem chunk2756_36 : ((List.range' 36 4).map selected2756).sum=4408862328 := by
  decide +kernel

private theorem paid2756_40 : (∑ i∈Ico 0 40,selected2756 i)=128347432901 :=
  @append_credit selected2756 0 36 4 123938570573 4408862328 (by decide) paid2756_36 chunk2756_36

private theorem chunk2756_40 : ((List.range' 40 4).map selected2756).sum=3263256548 := by
  decide +kernel

private theorem paid2756_44 : (∑ i∈Ico 0 44,selected2756 i)=131610689449 :=
  @append_credit selected2756 0 40 4 128347432901 3263256548 (by decide) paid2756_40 chunk2756_40

private theorem chunk2756_44 : ((List.range' 44 4).map selected2756).sum=2297270876 := by
  decide +kernel

private theorem paid2756_48 : (∑ i∈Ico 0 48,selected2756 i)=133907960325 :=
  @append_credit selected2756 0 44 4 131610689449 2297270876 (by decide) paid2756_44 chunk2756_44

private theorem chunk2756_48 : ((List.range' 48 4).map selected2756).sum=1506129399 := by
  decide +kernel

private theorem paid2756_52 : (∑ i∈Ico 0 52,selected2756 i)=135414089724 :=
  @append_credit selected2756 0 48 4 133907960325 1506129399 (by decide) paid2756_48 chunk2756_48

private theorem chunk2756_52 : ((List.range' 52 4).map selected2756).sum=885635366 := by
  decide +kernel

private theorem paid2756_56 : (∑ i∈Ico 0 56,selected2756 i)=136299725090 :=
  @append_credit selected2756 0 52 4 135414089724 885635366 (by decide) paid2756_52 chunk2756_52

private theorem chunk2756_56 : ((List.range' 56 4).map selected2756).sum=432118718 := by
  decide +kernel

private theorem paid2756_60 : (∑ i∈Ico 0 60,selected2756 i)=136731843808 :=
  @append_credit selected2756 0 56 4 136299725090 432118718 (by decide) paid2756_56 chunk2756_56

private theorem chunk2756_60 : ((List.range' 60 4).map selected2756).sum=142385675 := by
  decide +kernel

private theorem paid2756_64 : (∑ i∈Ico 0 64,selected2756 i)=136874229483 :=
  @append_credit selected2756 0 60 4 136731843808 142385675 (by decide) paid2756_60 chunk2756_60

private theorem chunk2756_64 : ((List.range' 64 4).map selected2756).sum=13640159 := by
  decide +kernel

private theorem paid2756_68 : (∑ i∈Ico 0 68,selected2756 i)=136887869642 :=
  @append_credit selected2756 0 64 4 136874229483 13640159 (by decide) paid2756_64 chunk2756_64

private theorem chunk2756_68 : ((List.range' 68 4).map selected2756).sum=0 := by
  decide +kernel

private theorem paid2756_72 : (∑ i∈Ico 0 72,selected2756 i)=136887869642 :=
  @append_credit selected2756 0 68 4 136887869642 0 (by decide) paid2756_68 chunk2756_68

private theorem chunk2756_72 : ((List.range' 72 4).map selected2756).sum=0 := by
  decide +kernel

private theorem paid2756_76 : (∑ i∈Ico 0 76,selected2756 i)=136887869642 :=
  @append_credit selected2756 0 72 4 136887869642 0 (by decide) paid2756_72 chunk2756_72

private theorem chunk2756_76 : ((List.range' 76 4).map selected2756).sum=0 := by
  decide +kernel

private theorem paid2756_80 : (∑ i∈Ico 0 80,selected2756 i)=136887869642 :=
  @append_credit selected2756 0 76 4 136887869642 0 (by decide) paid2756_76 chunk2756_76

private theorem chunk2756_80 : ((List.range' 80 4).map selected2756).sum=0 := by
  decide +kernel

private theorem paid2756_84 : (∑ i∈Ico 0 84,selected2756 i)=136887869642 :=
  @append_credit selected2756 0 80 4 136887869642 0 (by decide) paid2756_80 chunk2756_80

private theorem chunk2756_84 : ((List.range' 84 4).map selected2756).sum=0 := by
  decide +kernel

private theorem paid2756_88 : (∑ i∈Ico 0 88,selected2756 i)=136887869642 :=
  @append_credit selected2756 0 84 4 136887869642 0 (by decide) paid2756_84 chunk2756_84

private theorem chunk2756_88 : ((List.range' 88 4).map selected2756).sum=0 := by
  decide +kernel

private theorem paid2756_92 : (∑ i∈Ico 0 92,selected2756 i)=136887869642 :=
  @append_credit selected2756 0 88 4 136887869642 0 (by decide) paid2756_88 chunk2756_88

private theorem chunk2756_92 : ((List.range' 92 4).map selected2756).sum=0 := by
  decide +kernel

private theorem paid2756_96 : (∑ i∈Ico 0 96,selected2756 i)=136887869642 :=
  @append_credit selected2756 0 92 4 136887869642 0 (by decide) paid2756_92 chunk2756_92

private theorem chunk2756_96 : ((List.range' 96 4).map selected2756).sum=0 := by
  decide +kernel

private theorem paid2756_100 : (∑ i∈Ico 0 100,selected2756 i)=136887869642 :=
  @append_credit selected2756 0 96 4 136887869642 0 (by decide) paid2756_96 chunk2756_96

private theorem chunk2756_100 : ((List.range' 100 2).map selected2756).sum=0 := by
  decide +kernel

private theorem paid2756_102 : (∑ i∈Ico 0 102,selected2756 i)=136887869642 :=
  @append_credit selected2756 0 100 2 136887869642 0 (by decide) paid2756_100 chunk2756_100

theorem refund2756 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2756≤((n+1)^2-1)^4) (higher : 2757≤J) :
    (136887869642:ℝ)*1352*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1352 m :=
  @refund_from_read n A 2756 2757 J 1352 821 136887869642 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2756 2757 1352 821 prefix2756
      change (∑ i∈Ico 0 102,selected2756 i) ≤ _ at bound
      rwa [paid2756_102] at bound)

#print axioms refund2756

private def prefix2776 (i : ℕ) : ℕ := #[278, 274, 270, 266, 262, 258, 254, 250, 246, 242, 238, 234, 230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2776 (i : ℕ) : ℕ := rowCredit 2776 2777 1352 (min 831 (prefix2776 i)) i

private theorem chunk2776_0 : ((List.range' 0 4).map selected2776).sum=25667054428 := by
  decide +kernel

private theorem paid2776_4 : (∑ i∈Ico 0 4,selected2776 i)=25667054428 :=
  @append_credit selected2776 0 0 4 0 25667054428 (by decide) (by simp only [Ico_self,sum_empty]) chunk2776_0

private theorem chunk2776_4 : ((List.range' 4 4).map selected2776).sum=22468387338 := by
  decide +kernel

private theorem paid2776_8 : (∑ i∈Ico 0 8,selected2776 i)=48135441766 :=
  @append_credit selected2776 0 4 4 25667054428 22468387338 (by decide) paid2776_4 chunk2776_4

private theorem chunk2776_8 : ((List.range' 8 4).map selected2776).sum=19523124476 := by
  decide +kernel

private theorem paid2776_12 : (∑ i∈Ico 0 12,selected2776 i)=67658566242 :=
  @append_credit selected2776 0 8 4 48135441766 19523124476 (by decide) paid2776_8 chunk2776_8

private theorem chunk2776_12 : ((List.range' 12 4).map selected2776).sum=16819474059 := by
  decide +kernel

private theorem paid2776_16 : (∑ i∈Ico 0 16,selected2776 i)=84478040301 :=
  @append_credit selected2776 0 12 4 67658566242 16819474059 (by decide) paid2776_12 chunk2776_12

private theorem chunk2776_16 : ((List.range' 16 4).map selected2776).sum=14348154791 := by
  decide +kernel

private theorem paid2776_20 : (∑ i∈Ico 0 20,selected2776 i)=98826195092 :=
  @append_credit selected2776 0 16 4 84478040301 14348154791 (by decide) paid2776_16 chunk2776_16

private theorem chunk2776_20 : ((List.range' 20 4).map selected2776).sum=12100059539 := by
  decide +kernel

private theorem paid2776_24 : (∑ i∈Ico 0 24,selected2776 i)=110926254631 :=
  @append_credit selected2776 0 20 4 98826195092 12100059539 (by decide) paid2776_20 chunk2776_20

private theorem chunk2776_24 : ((List.range' 24 4).map selected2776).sum=10065918563 := by
  decide +kernel

private theorem paid2776_28 : (∑ i∈Ico 0 28,selected2776 i)=120992173194 :=
  @append_credit selected2776 0 24 4 110926254631 10065918563 (by decide) paid2776_24 chunk2776_24

private theorem chunk2776_28 : ((List.range' 28 4).map selected2776).sum=8238261251 := by
  decide +kernel

private theorem paid2776_32 : (∑ i∈Ico 0 32,selected2776 i)=129230434445 :=
  @append_credit selected2776 0 28 4 120992173194 8238261251 (by decide) paid2776_28 chunk2776_28

private theorem chunk2776_32 : ((List.range' 32 4).map selected2776).sum=6609923884 := by
  decide +kernel

private theorem paid2776_36 : (∑ i∈Ico 0 36,selected2776 i)=135840358329 :=
  @append_credit selected2776 0 32 4 129230434445 6609923884 (by decide) paid2776_32 chunk2776_32

private theorem chunk2776_36 : ((List.range' 36 4).map selected2776).sum=5174011832 := by
  decide +kernel

private theorem paid2776_40 : (∑ i∈Ico 0 40,selected2776 i)=141014370161 :=
  @append_credit selected2776 0 36 4 135840358329 5174011832 (by decide) paid2776_36 chunk2776_36

private theorem chunk2776_40 : ((List.range' 40 4).map selected2776).sum=3924562315 := by
  decide +kernel

private theorem paid2776_44 : (∑ i∈Ico 0 44,selected2776 i)=144938932476 :=
  @append_credit selected2776 0 40 4 141014370161 3924562315 (by decide) paid2776_40 chunk2776_40

private theorem chunk2776_44 : ((List.range' 44 4).map selected2776).sum=2856178350 := by
  decide +kernel

private theorem paid2776_48 : (∑ i∈Ico 0 48,selected2776 i)=147795110826 :=
  @append_credit selected2776 0 44 4 144938932476 2856178350 (by decide) paid2776_44 chunk2776_44

private theorem chunk2776_48 : ((List.range' 48 4).map selected2776).sum=1963863324 := by
  decide +kernel

private theorem paid2776_52 : (∑ i∈Ico 0 52,selected2776 i)=149758974150 :=
  @append_credit selected2776 0 48 4 147795110826 1963863324 (by decide) paid2776_48 chunk2776_48

private theorem chunk2776_52 : ((List.range' 52 4).map selected2776).sum=1243204511 := by
  decide +kernel

private theorem paid2776_56 : (∑ i∈Ico 0 56,selected2776 i)=151002178661 :=
  @append_credit selected2776 0 52 4 149758974150 1243204511 (by decide) paid2776_52 chunk2776_52

private theorem chunk2776_56 : ((List.range' 56 4).map selected2776).sum=690319238 := by
  decide +kernel

private theorem paid2776_60 : (∑ i∈Ico 0 60,selected2776 i)=151692497899 :=
  @append_credit selected2776 0 56 4 151002178661 690319238 (by decide) paid2776_56 chunk2776_56

private theorem chunk2776_60 : ((List.range' 60 4).map selected2776).sum=301784359 := by
  decide +kernel

private theorem paid2776_64 : (∑ i∈Ico 0 64,selected2776 i)=151994282258 :=
  @append_credit selected2776 0 60 4 151692497899 301784359 (by decide) paid2776_60 chunk2776_60

private theorem chunk2776_64 : ((List.range' 64 4).map selected2776).sum=74666717 := by
  decide +kernel

private theorem paid2776_68 : (∑ i∈Ico 0 68,selected2776 i)=152068948975 :=
  @append_credit selected2776 0 64 4 151994282258 74666717 (by decide) paid2776_64 chunk2776_64

private theorem chunk2776_68 : ((List.range' 68 4).map selected2776).sum=1925627 := by
  decide +kernel

private theorem paid2776_72 : (∑ i∈Ico 0 72,selected2776 i)=152070874602 :=
  @append_credit selected2776 0 68 4 152068948975 1925627 (by decide) paid2776_68 chunk2776_68

private theorem chunk2776_72 : ((List.range' 72 4).map selected2776).sum=0 := by
  decide +kernel

private theorem paid2776_76 : (∑ i∈Ico 0 76,selected2776 i)=152070874602 :=
  @append_credit selected2776 0 72 4 152070874602 0 (by decide) paid2776_72 chunk2776_72

private theorem chunk2776_76 : ((List.range' 76 4).map selected2776).sum=0 := by
  decide +kernel

private theorem paid2776_80 : (∑ i∈Ico 0 80,selected2776 i)=152070874602 :=
  @append_credit selected2776 0 76 4 152070874602 0 (by decide) paid2776_76 chunk2776_76

private theorem chunk2776_80 : ((List.range' 80 4).map selected2776).sum=0 := by
  decide +kernel

private theorem paid2776_84 : (∑ i∈Ico 0 84,selected2776 i)=152070874602 :=
  @append_credit selected2776 0 80 4 152070874602 0 (by decide) paid2776_80 chunk2776_80

private theorem chunk2776_84 : ((List.range' 84 4).map selected2776).sum=0 := by
  decide +kernel

private theorem paid2776_88 : (∑ i∈Ico 0 88,selected2776 i)=152070874602 :=
  @append_credit selected2776 0 84 4 152070874602 0 (by decide) paid2776_84 chunk2776_84

private theorem chunk2776_88 : ((List.range' 88 4).map selected2776).sum=0 := by
  decide +kernel

private theorem paid2776_92 : (∑ i∈Ico 0 92,selected2776 i)=152070874602 :=
  @append_credit selected2776 0 88 4 152070874602 0 (by decide) paid2776_88 chunk2776_88

private theorem chunk2776_92 : ((List.range' 92 4).map selected2776).sum=0 := by
  decide +kernel

private theorem paid2776_96 : (∑ i∈Ico 0 96,selected2776 i)=152070874602 :=
  @append_credit selected2776 0 92 4 152070874602 0 (by decide) paid2776_92 chunk2776_92

private theorem chunk2776_96 : ((List.range' 96 4).map selected2776).sum=0 := by
  decide +kernel

private theorem paid2776_100 : (∑ i∈Ico 0 100,selected2776 i)=152070874602 :=
  @append_credit selected2776 0 96 4 152070874602 0 (by decide) paid2776_96 chunk2776_96

private theorem chunk2776_100 : ((List.range' 100 2).map selected2776).sum=0 := by
  decide +kernel

private theorem paid2776_102 : (∑ i∈Ico 0 102,selected2776 i)=152070874602 :=
  @append_credit selected2776 0 100 2 152070874602 0 (by decide) paid2776_100 chunk2776_100

theorem refund2776 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2776≤((n+1)^2-1)^4) (higher : 2777≤J) :
    (152070874602:ℝ)*1352*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1352 m :=
  @refund_from_read n A 2776 2777 J 1352 831 152070874602 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2776 2777 1352 831 prefix2776
      change (∑ i∈Ico 0 102,selected2776 i) ≤ _ at bound
      rwa [paid2776_102] at bound)

#print axioms refund2776

end OppermannP2.D9Terminal.H689
