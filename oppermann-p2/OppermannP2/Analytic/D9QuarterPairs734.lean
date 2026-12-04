import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H734

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2936 (i : ℕ) : ℕ := #[358, 354, 350, 346, 342, 338, 334, 330, 326, 322, 318, 314, 310, 306, 302, 298, 294, 290, 286, 282, 278, 274, 270, 266, 262, 258, 254, 250, 246, 242, 238, 234, 230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 129, 125, 121, 117, 113, 109, 105, 101, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2936 (i : ℕ) : ℕ := rowCredit 2936 2937 1446 (min 911 (prefix2936 i)) i

private theorem chunk2936_0 : ((List.range' 0 4).map selected2936).sum=35118223475 := by
  decide +kernel

private theorem paid2936_4 : (∑ i∈Ico 0 4,selected2936 i)=35118223475 :=
  @append_credit selected2936 0 0 4 0 35118223475 (by decide) (by simp only [Ico_self,sum_empty]) chunk2936_0

private theorem chunk2936_4 : ((List.range' 4 4).map selected2936).sum=31588688204 := by
  decide +kernel

private theorem paid2936_8 : (∑ i∈Ico 0 8,selected2936 i)=66706911679 :=
  @append_credit selected2936 0 4 4 35118223475 31588688204 (by decide) paid2936_4 chunk2936_4

private theorem chunk2936_8 : ((List.range' 8 4).map selected2936).sum=28296805026 := by
  decide +kernel

private theorem paid2936_12 : (∑ i∈Ico 0 12,selected2936 i)=95003716705 :=
  @append_credit selected2936 0 8 4 66706911679 28296805026 (by decide) paid2936_8 chunk2936_8

private theorem chunk2936_12 : ((List.range' 12 4).map selected2936).sum=25230374956 := by
  decide +kernel

private theorem paid2936_16 : (∑ i∈Ico 0 16,selected2936 i)=120234091661 :=
  @append_credit selected2936 0 12 4 95003716705 25230374956 (by decide) paid2936_12 chunk2936_12

private theorem chunk2936_16 : ((List.range' 16 4).map selected2936).sum=22380375689 := by
  decide +kernel

private theorem paid2936_20 : (∑ i∈Ico 0 20,selected2936 i)=142614467350 :=
  @append_credit selected2936 0 16 4 120234091661 22380375689 (by decide) paid2936_16 chunk2936_16

private theorem chunk2936_20 : ((List.range' 20 4).map selected2936).sum=19737741842 := by
  decide +kernel

private theorem paid2936_24 : (∑ i∈Ico 0 24,selected2936 i)=162352209192 :=
  @append_credit selected2936 0 20 4 142614467350 19737741842 (by decide) paid2936_20 chunk2936_20

private theorem chunk2936_24 : ((List.range' 24 4).map selected2936).sum=17292603884 := by
  decide +kernel

private theorem paid2936_28 : (∑ i∈Ico 0 28,selected2936 i)=179644813076 :=
  @append_credit selected2936 0 24 4 162352209192 17292603884 (by decide) paid2936_24 chunk2936_24

private theorem chunk2936_28 : ((List.range' 28 4).map selected2936).sum=15037474107 := by
  decide +kernel

private theorem paid2936_32 : (∑ i∈Ico 0 32,selected2936 i)=194682287183 :=
  @append_credit selected2936 0 28 4 179644813076 15037474107 (by decide) paid2936_28 chunk2936_28

private theorem chunk2936_32 : ((List.range' 32 4).map selected2936).sum=12964986332 := by
  decide +kernel

private theorem paid2936_36 : (∑ i∈Ico 0 36,selected2936 i)=207647273515 :=
  @append_credit selected2936 0 32 4 194682287183 12964986332 (by decide) paid2936_32 chunk2936_32

private theorem chunk2936_36 : ((List.range' 36 4).map selected2936).sum=11067635143 := by
  decide +kernel

private theorem paid2936_40 : (∑ i∈Ico 0 40,selected2936 i)=218714908658 :=
  @append_credit selected2936 0 36 4 207647273515 11067635143 (by decide) paid2936_36 chunk2936_36

private theorem chunk2936_40 : ((List.range' 40 4).map selected2936).sum=9339040817 := by
  decide +kernel

private theorem paid2936_44 : (∑ i∈Ico 0 44,selected2936 i)=228053949475 :=
  @append_credit selected2936 0 40 4 218714908658 9339040817 (by decide) paid2936_40 chunk2936_40

private theorem chunk2936_44 : ((List.range' 44 4).map selected2936).sum=7773385550 := by
  decide +kernel

private theorem paid2936_48 : (∑ i∈Ico 0 48,selected2936 i)=235827335025 :=
  @append_credit selected2936 0 44 4 228053949475 7773385550 (by decide) paid2936_44 chunk2936_44

private theorem chunk2936_48 : ((List.range' 48 4).map selected2936).sum=6365003104 := by
  decide +kernel

private theorem paid2936_52 : (∑ i∈Ico 0 52,selected2936 i)=242192338129 :=
  @append_credit selected2936 0 48 4 235827335025 6365003104 (by decide) paid2936_48 chunk2936_48

private theorem chunk2936_52 : ((List.range' 52 4).map selected2936).sum=5108774580 := by
  decide +kernel

private theorem paid2936_56 : (∑ i∈Ico 0 56,selected2936 i)=247301112709 :=
  @append_credit selected2936 0 52 4 242192338129 5108774580 (by decide) paid2936_52 chunk2936_52

private theorem chunk2936_56 : ((List.range' 56 4).map selected2936).sum=4000107189 := by
  decide +kernel

private theorem paid2936_60 : (∑ i∈Ico 0 60,selected2936 i)=251301219898 :=
  @append_credit selected2936 0 56 4 247301112709 4000107189 (by decide) paid2936_56 chunk2936_56

private theorem chunk2936_60 : ((List.range' 60 4).map selected2936).sum=3034665370 := by
  decide +kernel

private theorem paid2936_64 : (∑ i∈Ico 0 64,selected2936 i)=254335885268 :=
  @append_credit selected2936 0 60 4 251301219898 3034665370 (by decide) paid2936_60 chunk2936_60

private theorem chunk2936_64 : ((List.range' 64 4).map selected2936).sum=2208554011 := by
  decide +kernel

private theorem paid2936_68 : (∑ i∈Ico 0 68,selected2936 i)=256544439279 :=
  @append_credit selected2936 0 64 4 254335885268 2208554011 (by decide) paid2936_64 chunk2936_64

private theorem chunk2936_68 : ((List.range' 68 4).map selected2936).sum=1518239739 := by
  decide +kernel

private theorem paid2936_72 : (∑ i∈Ico 0 72,selected2936 i)=258062679018 :=
  @append_credit selected2936 0 68 4 256544439279 1518239739 (by decide) paid2936_68 chunk2936_68

private theorem chunk2936_72 : ((List.range' 72 4).map selected2936).sum=960580808 := by
  decide +kernel

private theorem paid2936_76 : (∑ i∈Ico 0 76,selected2936 i)=259023259826 :=
  @append_credit selected2936 0 72 4 258062679018 960580808 (by decide) paid2936_72 chunk2936_72

private theorem chunk2936_76 : ((List.range' 76 4).map selected2936).sum=532735201 := by
  decide +kernel

private theorem paid2936_80 : (∑ i∈Ico 0 80,selected2936 i)=259555995027 :=
  @append_credit selected2936 0 76 4 259023259826 532735201 (by decide) paid2936_76 chunk2936_76

private theorem chunk2936_80 : ((List.range' 80 4).map selected2936).sum=232251956 := by
  decide +kernel

private theorem paid2936_84 : (∑ i∈Ico 0 84,selected2936 i)=259788246983 :=
  @append_credit selected2936 0 80 4 259555995027 232251956 (by decide) paid2936_80 chunk2936_80

private theorem chunk2936_84 : ((List.range' 84 4).map selected2936).sum=56995804 := by
  decide +kernel

private theorem paid2936_88 : (∑ i∈Ico 0 88,selected2936 i)=259845242787 :=
  @append_credit selected2936 0 84 4 259788246983 56995804 (by decide) paid2936_84 chunk2936_84

private theorem chunk2936_88 : ((List.range' 88 4).map selected2936).sum=1409709 := by
  decide +kernel

private theorem paid2936_92 : (∑ i∈Ico 0 92,selected2936 i)=259846652496 :=
  @append_credit selected2936 0 88 4 259845242787 1409709 (by decide) paid2936_88 chunk2936_88

private theorem chunk2936_92 : ((List.range' 92 4).map selected2936).sum=0 := by
  decide +kernel

private theorem paid2936_96 : (∑ i∈Ico 0 96,selected2936 i)=259846652496 :=
  @append_credit selected2936 0 92 4 259846652496 0 (by decide) paid2936_92 chunk2936_92

private theorem chunk2936_96 : ((List.range' 96 4).map selected2936).sum=0 := by
  decide +kernel

private theorem paid2936_100 : (∑ i∈Ico 0 100,selected2936 i)=259846652496 :=
  @append_credit selected2936 0 96 4 259846652496 0 (by decide) paid2936_96 chunk2936_96

private theorem chunk2936_100 : ((List.range' 100 2).map selected2936).sum=0 := by
  decide +kernel

private theorem paid2936_102 : (∑ i∈Ico 0 102,selected2936 i)=259846652496 :=
  @append_credit selected2936 0 100 2 259846652496 0 (by decide) paid2936_100 chunk2936_100

theorem refund2936 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2936≤((n+1)^2-1)^4) (higher : 2937≤J) :
    (259846652496:ℝ)*1446*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1446 m :=
  @refund_from_read n A 2936 2937 J 1446 911 259846652496 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2936 2937 1446 911 prefix2936
      change (∑ i∈Ico 0 102,selected2936 i) ≤ _ at bound
      rwa [paid2936_102] at bound)

#print axioms refund2936

private def prefix2956 (i : ℕ) : ℕ := #[368, 364, 360, 356, 352, 348, 344, 340, 336, 332, 328, 324, 320, 316, 312, 308, 304, 300, 296, 292, 288, 284, 280, 276, 272, 268, 264, 260, 256, 252, 248, 244, 240, 236, 232, 228, 224, 220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2956 (i : ℕ) : ℕ := rowCredit 2956 2957 1446 (min 921 (prefix2956 i)) i

private theorem chunk2956_0 : ((List.range' 0 4).map selected2956).sum=37082165407 := by
  decide +kernel

private theorem paid2956_4 : (∑ i∈Ico 0 4,selected2956 i)=37082165407 :=
  @append_credit selected2956 0 0 4 0 37082165407 (by decide) (by simp only [Ico_self,sum_empty]) chunk2956_0

private theorem chunk2956_4 : ((List.range' 4 4).map selected2956).sum=33440726904 := by
  decide +kernel

private theorem paid2956_8 : (∑ i∈Ico 0 8,selected2956 i)=70522892311 :=
  @append_credit selected2956 0 4 4 37082165407 33440726904 (by decide) paid2956_4 chunk2956_4

private theorem chunk2956_8 : ((List.range' 8 4).map selected2956).sum=30040354562 := by
  decide +kernel

private theorem paid2956_12 : (∑ i∈Ico 0 12,selected2956 i)=100563246873 :=
  @append_credit selected2956 0 8 4 70522892311 30040354562 (by decide) paid2956_8 chunk2956_8

private theorem chunk2956_12 : ((List.range' 12 4).map selected2956).sum=26868564483 := by
  decide +kernel

private theorem paid2956_16 : (∑ i∈Ico 0 16,selected2956 i)=127431811356 :=
  @append_credit selected2956 0 12 4 100563246873 26868564483 (by decide) paid2956_12 chunk2956_12

private theorem chunk2956_16 : ((List.range' 16 4).map selected2956).sum=23916204640 := by
  decide +kernel

private theorem paid2956_20 : (∑ i∈Ico 0 20,selected2956 i)=151348015996 :=
  @append_credit selected2956 0 16 4 127431811356 23916204640 (by decide) paid2956_16 chunk2956_16

private theorem chunk2956_20 : ((List.range' 20 4).map selected2956).sum=21174053355 := by
  decide +kernel

private theorem paid2956_24 : (∑ i∈Ico 0 24,selected2956 i)=172522069351 :=
  @append_credit selected2956 0 20 4 151348015996 21174053355 (by decide) paid2956_20 chunk2956_20

private theorem chunk2956_24 : ((List.range' 24 4).map selected2956).sum=18631984140 := by
  decide +kernel

private theorem paid2956_28 : (∑ i∈Ico 0 28,selected2956 i)=191154053491 :=
  @append_credit selected2956 0 24 4 172522069351 18631984140 (by decide) paid2956_24 chunk2956_24

private theorem chunk2956_28 : ((List.range' 28 4).map selected2956).sum=16282382120 := by
  decide +kernel

private theorem paid2956_32 : (∑ i∈Ico 0 32,selected2956 i)=207436435611 :=
  @append_credit selected2956 0 28 4 191154053491 16282382120 (by decide) paid2956_28 chunk2956_28

private theorem chunk2956_32 : ((List.range' 32 4).map selected2956).sum=14117735351 := by
  decide +kernel

private theorem paid2956_36 : (∑ i∈Ico 0 36,selected2956 i)=221554170962 :=
  @append_credit selected2956 0 32 4 207436435611 14117735351 (by decide) paid2956_32 chunk2956_32

private theorem chunk2956_36 : ((List.range' 36 4).map selected2956).sum=12130336518 := by
  decide +kernel

private theorem paid2956_40 : (∑ i∈Ico 0 40,selected2956 i)=233684507480 :=
  @append_credit selected2956 0 36 4 221554170962 12130336518 (by decide) paid2956_36 chunk2956_36

private theorem chunk2956_40 : ((List.range' 40 4).map selected2956).sum=10313656919 := by
  decide +kernel

private theorem paid2956_44 : (∑ i∈Ico 0 44,selected2956 i)=243998164399 :=
  @append_credit selected2956 0 40 4 233684507480 10313656919 (by decide) paid2956_40 chunk2956_40

private theorem chunk2956_44 : ((List.range' 44 4).map selected2956).sum=8661745898 := by
  decide +kernel

private theorem paid2956_48 : (∑ i∈Ico 0 48,selected2956 i)=252659910297 :=
  @append_credit selected2956 0 44 4 243998164399 8661745898 (by decide) paid2956_44 chunk2956_44

private theorem chunk2956_48 : ((List.range' 48 4).map selected2956).sum=7168776666 := by
  decide +kernel

private theorem paid2956_52 : (∑ i∈Ico 0 52,selected2956 i)=259828686963 :=
  @append_credit selected2956 0 48 4 252659910297 7168776666 (by decide) paid2956_48 chunk2956_48

private theorem chunk2956_52 : ((List.range' 52 4).map selected2956).sum=5829480060 := by
  decide +kernel

private theorem paid2956_56 : (∑ i∈Ico 0 56,selected2956 i)=265658167023 :=
  @append_credit selected2956 0 52 4 259828686963 5829480060 (by decide) paid2956_52 chunk2956_52

private theorem chunk2956_56 : ((List.range' 56 4).map selected2956).sum=4639130480 := by
  decide +kernel

private theorem paid2956_60 : (∑ i∈Ico 0 60,selected2956 i)=270297297503 :=
  @append_credit selected2956 0 56 4 265658167023 4639130480 (by decide) paid2956_56 chunk2956_56

private theorem chunk2956_60 : ((List.range' 60 4).map selected2956).sum=3593241015 := by
  decide +kernel

private theorem paid2956_64 : (∑ i∈Ico 0 64,selected2956 i)=273890538518 :=
  @append_credit selected2956 0 60 4 270297297503 3593241015 (by decide) paid2956_60 chunk2956_60

private theorem chunk2956_64 : ((List.range' 64 4).map selected2956).sum=2687774043 := by
  decide +kernel

private theorem paid2956_68 : (∑ i∈Ico 0 68,selected2956 i)=276578312561 :=
  @append_credit selected2956 0 64 4 273890538518 2687774043 (by decide) paid2956_64 chunk2956_64

private theorem chunk2956_68 : ((List.range' 68 4).map selected2956).sum=1919049677 := by
  decide +kernel

private theorem paid2956_72 : (∑ i∈Ico 0 72,selected2956 i)=278497362238 :=
  @append_credit selected2956 0 68 4 276578312561 1919049677 (by decide) paid2956_68 chunk2956_68

private theorem chunk2956_72 : ((List.range' 72 4).map selected2956).sum=1283787040 := by
  decide +kernel

private theorem paid2956_76 : (∑ i∈Ico 0 76,selected2956 i)=279781149278 :=
  @append_credit selected2956 0 72 4 278497362238 1283787040 (by decide) paid2956_72 chunk2956_72

private theorem chunk2956_76 : ((List.range' 76 4).map selected2956).sum=778987470 := by
  decide +kernel

private theorem paid2956_80 : (∑ i∈Ico 0 80,selected2956 i)=280560136748 :=
  @append_credit selected2956 0 76 4 279781149278 778987470 (by decide) paid2956_76 chunk2956_76

private theorem chunk2956_80 : ((List.range' 80 4).map selected2956).sum=402053828 := by
  decide +kernel

private theorem paid2956_84 : (∑ i∈Ico 0 84,selected2956 i)=280962190576 :=
  @append_credit selected2956 0 80 4 280560136748 402053828 (by decide) paid2956_80 chunk2956_80

private theorem chunk2956_84 : ((List.range' 84 4).map selected2956).sum=150694975 := by
  decide +kernel

private theorem paid2956_88 : (∑ i∈Ico 0 88,selected2956 i)=281112885551 :=
  @append_credit selected2956 0 84 4 280962190576 150694975 (by decide) paid2956_84 chunk2956_84

private theorem chunk2956_88 : ((List.range' 88 4).map selected2956).sum=22950151 := by
  decide +kernel

private theorem paid2956_92 : (∑ i∈Ico 0 92,selected2956 i)=281135835702 :=
  @append_credit selected2956 0 88 4 281112885551 22950151 (by decide) paid2956_88 chunk2956_88

private theorem chunk2956_92 : ((List.range' 92 4).map selected2956).sum=0 := by
  decide +kernel

private theorem paid2956_96 : (∑ i∈Ico 0 96,selected2956 i)=281135835702 :=
  @append_credit selected2956 0 92 4 281135835702 0 (by decide) paid2956_92 chunk2956_92

private theorem chunk2956_96 : ((List.range' 96 4).map selected2956).sum=0 := by
  decide +kernel

private theorem paid2956_100 : (∑ i∈Ico 0 100,selected2956 i)=281135835702 :=
  @append_credit selected2956 0 96 4 281135835702 0 (by decide) paid2956_96 chunk2956_96

private theorem chunk2956_100 : ((List.range' 100 2).map selected2956).sum=0 := by
  decide +kernel

private theorem paid2956_102 : (∑ i∈Ico 0 102,selected2956 i)=281135835702 :=
  @append_credit selected2956 0 100 2 281135835702 0 (by decide) paid2956_100 chunk2956_100

theorem refund2956 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2956≤((n+1)^2-1)^4) (higher : 2957≤J) :
    (281135835702:ℝ)*1446*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1446 m :=
  @refund_from_read n A 2956 2957 J 1446 921 281135835702 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2956 2957 1446 921 prefix2956
      change (∑ i∈Ico 0 102,selected2956 i) ≤ _ at bound
      rwa [paid2956_102] at bound)

#print axioms refund2956

end OppermannP2.D9Terminal.H734
