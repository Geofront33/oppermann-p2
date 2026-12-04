import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H718

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2872 (i : ℕ) : ℕ := #[326, 322, 318, 314, 310, 306, 302, 298, 294, 290, 286, 282, 278, 274, 270, 266, 262, 258, 254, 250, 246, 242, 238, 234, 230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2872 (i : ℕ) : ℕ := rowCredit 2872 2873 1414 (min 879 (prefix2872 i)) i

private theorem chunk2872_0 : ((List.range' 0 4).map selected2872).sum=31057182266 := by
  decide +kernel

private theorem paid2872_4 : (∑ i∈Ico 0 4,selected2872 i)=31057182266 :=
  @append_credit selected2872 0 0 4 0 31057182266 (by decide) (by simp only [Ico_self,sum_empty]) chunk2872_0

private theorem chunk2872_4 : ((List.range' 4 4).map selected2872).sum=27680545683 := by
  decide +kernel

private theorem paid2872_8 : (∑ i∈Ico 0 8,selected2872 i)=58737727949 :=
  @append_credit selected2872 0 4 4 31057182266 27680545683 (by decide) paid2872_4 chunk2872_4

private theorem chunk2872_8 : ((List.range' 8 4).map selected2872).sum=24544719095 := by
  decide +kernel

private theorem paid2872_12 : (∑ i∈Ico 0 12,selected2872 i)=83282447044 :=
  @append_credit selected2872 0 8 4 58737727949 24544719095 (by decide) paid2872_8 chunk2872_8

private theorem chunk2872_12 : ((List.range' 12 4).map selected2872).sum=21637755737 := by
  decide +kernel

private theorem paid2872_16 : (∑ i∈Ico 0 16,selected2872 i)=104920202781 :=
  @append_credit selected2872 0 12 4 83282447044 21637755737 (by decide) paid2872_12 chunk2872_12

private theorem chunk2872_16 : ((List.range' 16 4).map selected2872).sum=18950587897 := by
  decide +kernel

private theorem paid2872_20 : (∑ i∈Ico 0 20,selected2872 i)=123870790678 :=
  @append_credit selected2872 0 16 4 104920202781 18950587897 (by decide) paid2872_16 chunk2872_16

private theorem chunk2872_20 : ((List.range' 20 4).map selected2872).sum=16474185668 := by
  decide +kernel

private theorem paid2872_24 : (∑ i∈Ico 0 24,selected2872 i)=140344976346 :=
  @append_credit selected2872 0 20 4 123870790678 16474185668 (by decide) paid2872_20 chunk2872_20

private theorem chunk2872_24 : ((List.range' 24 4).map selected2872).sum=14198976701 := by
  decide +kernel

private theorem paid2872_28 : (∑ i∈Ico 0 28,selected2872 i)=154543953047 :=
  @append_credit selected2872 0 24 4 140344976346 14198976701 (by decide) paid2872_24 chunk2872_24

private theorem chunk2872_28 : ((List.range' 28 4).map selected2872).sum=12117509605 := by
  decide +kernel

private theorem paid2872_32 : (∑ i∈Ico 0 32,selected2872 i)=166661462652 :=
  @append_credit selected2872 0 28 4 154543953047 12117509605 (by decide) paid2872_28 chunk2872_28

private theorem chunk2872_32 : ((List.range' 32 4).map selected2872).sum=10222520619 := by
  decide +kernel

private theorem paid2872_36 : (∑ i∈Ico 0 36,selected2872 i)=176883983271 :=
  @append_credit selected2872 0 32 4 166661462652 10222520619 (by decide) paid2872_32 chunk2872_32

private theorem chunk2872_36 : ((List.range' 36 4).map selected2872).sum=8506769947 := by
  decide +kernel

private theorem paid2872_40 : (∑ i∈Ico 0 40,selected2872 i)=185390753218 :=
  @append_credit selected2872 0 36 4 176883983271 8506769947 (by decide) paid2872_36 chunk2872_36

private theorem chunk2872_40 : ((List.range' 40 4).map selected2872).sum=6964048170 := by
  decide +kernel

private theorem paid2872_44 : (∑ i∈Ico 0 44,selected2872 i)=192354801388 :=
  @append_credit selected2872 0 40 4 185390753218 6964048170 (by decide) paid2872_40 chunk2872_40

private theorem chunk2872_44 : ((List.range' 44 4).map selected2872).sum=5588695272 := by
  decide +kernel

private theorem paid2872_48 : (∑ i∈Ico 0 48,selected2872 i)=197943496660 :=
  @append_credit selected2872 0 44 4 192354801388 5588695272 (by decide) paid2872_44 chunk2872_44

private theorem chunk2872_48 : ((List.range' 48 4).map selected2872).sum=4375297097 := by
  decide +kernel

private theorem paid2872_52 : (∑ i∈Ico 0 52,selected2872 i)=202318793757 :=
  @append_credit selected2872 0 48 4 197943496660 4375297097 (by decide) paid2872_48 chunk2872_48

private theorem chunk2872_52 : ((List.range' 52 4).map selected2872).sum=3318989309 := by
  decide +kernel

private theorem paid2872_56 : (∑ i∈Ico 0 56,selected2872 i)=205637783066 :=
  @append_credit selected2872 0 52 4 202318793757 3318989309 (by decide) paid2872_52 chunk2872_52

private theorem chunk2872_56 : ((List.range' 56 4).map selected2872).sum=2415417592 := by
  decide +kernel

private theorem paid2872_60 : (∑ i∈Ico 0 60,selected2872 i)=208053200658 :=
  @append_credit selected2872 0 56 4 205637783066 2415417592 (by decide) paid2872_56 chunk2872_56

private theorem chunk2872_60 : ((List.range' 60 4).map selected2872).sum=1660558328 := by
  decide +kernel

private theorem paid2872_64 : (∑ i∈Ico 0 64,selected2872 i)=209713758986 :=
  @append_credit selected2872 0 60 4 208053200658 1660558328 (by decide) paid2872_60 chunk2872_60

private theorem chunk2872_64 : ((List.range' 64 4).map selected2872).sum=1050832718 := by
  decide +kernel

private theorem paid2872_68 : (∑ i∈Ico 0 68,selected2872 i)=210764591704 :=
  @append_credit selected2872 0 64 4 209713758986 1050832718 (by decide) paid2872_64 chunk2872_64

private theorem chunk2872_68 : ((List.range' 68 4).map selected2872).sum=583061460 := by
  decide +kernel

private theorem paid2872_72 : (∑ i∈Ico 0 72,selected2872 i)=211347653164 :=
  @append_credit selected2872 0 68 4 210764591704 583061460 (by decide) paid2872_68 chunk2872_68

private theorem chunk2872_72 : ((List.range' 72 4).map selected2872).sum=254469309 := by
  decide +kernel

private theorem paid2872_76 : (∑ i∈Ico 0 76,selected2872 i)=211602122473 :=
  @append_credit selected2872 0 72 4 211347653164 254469309 (by decide) paid2872_72 chunk2872_72

private theorem chunk2872_76 : ((List.range' 76 4).map selected2872).sum=62650685 := by
  decide +kernel

private theorem paid2872_80 : (∑ i∈Ico 0 80,selected2872 i)=211664773158 :=
  @append_credit selected2872 0 76 4 211602122473 62650685 (by decide) paid2872_76 chunk2872_76

private theorem chunk2872_80 : ((List.range' 80 4).map selected2872).sum=1576156 := by
  decide +kernel

private theorem paid2872_84 : (∑ i∈Ico 0 84,selected2872 i)=211666349314 :=
  @append_credit selected2872 0 80 4 211664773158 1576156 (by decide) paid2872_80 chunk2872_80

private theorem chunk2872_84 : ((List.range' 84 4).map selected2872).sum=0 := by
  decide +kernel

private theorem paid2872_88 : (∑ i∈Ico 0 88,selected2872 i)=211666349314 :=
  @append_credit selected2872 0 84 4 211666349314 0 (by decide) paid2872_84 chunk2872_84

private theorem chunk2872_88 : ((List.range' 88 4).map selected2872).sum=0 := by
  decide +kernel

private theorem paid2872_92 : (∑ i∈Ico 0 92,selected2872 i)=211666349314 :=
  @append_credit selected2872 0 88 4 211666349314 0 (by decide) paid2872_88 chunk2872_88

private theorem chunk2872_92 : ((List.range' 92 4).map selected2872).sum=0 := by
  decide +kernel

private theorem paid2872_96 : (∑ i∈Ico 0 96,selected2872 i)=211666349314 :=
  @append_credit selected2872 0 92 4 211666349314 0 (by decide) paid2872_92 chunk2872_92

private theorem chunk2872_96 : ((List.range' 96 4).map selected2872).sum=0 := by
  decide +kernel

private theorem paid2872_100 : (∑ i∈Ico 0 100,selected2872 i)=211666349314 :=
  @append_credit selected2872 0 96 4 211666349314 0 (by decide) paid2872_96 chunk2872_96

private theorem chunk2872_100 : ((List.range' 100 2).map selected2872).sum=0 := by
  decide +kernel

private theorem paid2872_102 : (∑ i∈Ico 0 102,selected2872 i)=211666349314 :=
  @append_credit selected2872 0 100 2 211666349314 0 (by decide) paid2872_100 chunk2872_100

theorem refund2872 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2872≤((n+1)^2-1)^4) (higher : 2873≤J) :
    (211666349314:ℝ)*1414*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1414 m :=
  @refund_from_read n A 2872 2873 J 1414 879 211666349314 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2872 2873 1414 879 prefix2872
      change (∑ i∈Ico 0 102,selected2872 i) ≤ _ at bound
      rwa [paid2872_102] at bound)

#print axioms refund2872

private def prefix2892 (i : ℕ) : ℕ := #[336, 332, 328, 324, 320, 316, 312, 308, 304, 300, 296, 292, 288, 284, 280, 276, 272, 268, 264, 260, 256, 252, 248, 244, 240, 236, 232, 228, 224, 220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2892 (i : ℕ) : ℕ := rowCredit 2892 2893 1414 (min 889 (prefix2892 i)) i

private theorem chunk2892_0 : ((List.range' 0 4).map selected2892).sum=32970268777 := by
  decide +kernel

private theorem paid2892_4 : (∑ i∈Ico 0 4,selected2892 i)=32970268777 :=
  @append_credit selected2892 0 0 4 0 32970268777 (by decide) (by simp only [Ico_self,sum_empty]) chunk2892_0

private theorem chunk2892_4 : ((List.range' 4 4).map selected2892).sum=29477222090 := by
  decide +kernel

private theorem paid2892_8 : (∑ i∈Ico 0 8,selected2892 i)=62447490867 :=
  @append_credit selected2892 0 4 4 32970268777 29477222090 (by decide) paid2892_4 chunk2892_4

private theorem chunk2892_8 : ((List.range' 8 4).map selected2892).sum=26228432145 := by
  decide +kernel

private theorem paid2892_12 : (∑ i∈Ico 0 12,selected2892 i)=88675923012 :=
  @append_credit selected2892 0 8 4 62447490867 26228432145 (by decide) paid2892_8 chunk2892_8

private theorem chunk2892_12 : ((List.range' 12 4).map selected2892).sum=23211658444 := by
  decide +kernel

private theorem paid2892_16 : (∑ i∈Ico 0 16,selected2892 i)=111887581456 :=
  @append_credit selected2892 0 12 4 88675923012 23211658444 (by decide) paid2892_12 chunk2892_12

private theorem chunk2892_16 : ((List.range' 16 4).map selected2892).sum=20417690017 := by
  decide +kernel

private theorem paid2892_20 : (∑ i∈Ico 0 20,selected2892 i)=132305271473 :=
  @append_credit selected2892 0 16 4 111887581456 20417690017 (by decide) paid2892_16 chunk2892_16

private theorem chunk2892_20 : ((List.range' 20 4).map selected2892).sum=17837326822 := by
  decide +kernel

private theorem paid2892_24 : (∑ i∈Ico 0 24,selected2892 i)=150142598295 :=
  @append_credit selected2892 0 20 4 132305271473 17837326822 (by decide) paid2892_20 chunk2892_20

private theorem chunk2892_24 : ((List.range' 24 4).map selected2892).sum=15460731111 := by
  decide +kernel

private theorem paid2892_28 : (∑ i∈Ico 0 28,selected2892 i)=165603329406 :=
  @append_credit selected2892 0 24 4 150142598295 15460731111 (by decide) paid2892_24 chunk2892_24

private theorem chunk2892_28 : ((List.range' 28 4).map selected2892).sum=13280309659 := by
  decide +kernel

private theorem paid2892_32 : (∑ i∈Ico 0 32,selected2892 i)=178883639065 :=
  @append_credit selected2892 0 28 4 165603329406 13280309659 (by decide) paid2892_28 chunk2892_28

private theorem chunk2892_32 : ((List.range' 32 4).map selected2892).sum=11288638022 := by
  decide +kernel

private theorem paid2892_36 : (∑ i∈Ico 0 36,selected2892 i)=190172277087 :=
  @append_credit selected2892 0 32 4 178883639065 11288638022 (by decide) paid2892_32 chunk2892_32

private theorem chunk2892_36 : ((List.range' 36 4).map selected2892).sum=9478263409 := by
  decide +kernel

private theorem paid2892_40 : (∑ i∈Ico 0 40,selected2892 i)=199650540496 :=
  @append_credit selected2892 0 36 4 190172277087 9478263409 (by decide) paid2892_36 chunk2892_36

private theorem chunk2892_40 : ((List.range' 40 4).map selected2892).sum=7842812774 := by
  decide +kernel

private theorem paid2892_44 : (∑ i∈Ico 0 44,selected2892 i)=207493353270 :=
  @append_credit selected2892 0 40 4 199650540496 7842812774 (by decide) paid2892_40 chunk2892_40

private theorem chunk2892_44 : ((List.range' 44 4).map selected2892).sum=6376475888 := by
  decide +kernel

private theorem paid2892_48 : (∑ i∈Ico 0 48,selected2892 i)=213869829158 :=
  @append_credit selected2892 0 44 4 207493353270 6376475888 (by decide) paid2892_44 chunk2892_44

private theorem chunk2892_48 : ((List.range' 48 4).map selected2892).sum=5073662376 := by
  decide +kernel

private theorem paid2892_52 : (∑ i∈Ico 0 52,selected2892 i)=218943491534 :=
  @append_credit selected2892 0 48 4 213869829158 5073662376 (by decide) paid2892_48 chunk2892_48

private theorem chunk2892_52 : ((List.range' 52 4).map selected2892).sum=3929340927 := by
  decide +kernel

private theorem paid2892_56 : (∑ i∈Ico 0 56,selected2892 i)=222872832461 :=
  @append_credit selected2892 0 52 4 218943491534 3929340927 (by decide) paid2892_52 chunk2892_52

private theorem chunk2892_56 : ((List.range' 56 4).map selected2892).sum=2939003554 := by
  decide +kernel

private theorem paid2892_60 : (∑ i∈Ico 0 60,selected2892 i)=225811836015 :=
  @append_credit selected2892 0 56 4 222872832461 2939003554 (by decide) paid2892_56 chunk2892_56

private theorem chunk2892_60 : ((List.range' 60 4).map selected2892).sum=2098455727 := by
  decide +kernel

private theorem paid2892_64 : (∑ i∈Ico 0 64,selected2892 i)=227910291742 :=
  @append_credit selected2892 0 60 4 225811836015 2098455727 (by decide) paid2892_60 chunk2892_60

private theorem chunk2892_64 : ((List.range' 64 4).map selected2892).sum=1403953756 := by
  decide +kernel

private theorem paid2892_68 : (∑ i∈Ico 0 68,selected2892 i)=229314245498 :=
  @append_credit selected2892 0 64 4 227910291742 1403953756 (by decide) paid2892_64 chunk2892_64

private theorem chunk2892_68 : ((List.range' 68 4).map selected2892).sum=852148389 := by
  decide +kernel

private theorem paid2892_72 : (∑ i∈Ico 0 72,selected2892 i)=230166393887 :=
  @append_credit selected2892 0 68 4 229314245498 852148389 (by decide) paid2892_68 chunk2892_68

private theorem chunk2892_72 : ((List.range' 72 4).map selected2892).sum=440096293 := by
  decide +kernel

private theorem paid2892_76 : (∑ i∈Ico 0 76,selected2892 i)=230606490180 :=
  @append_credit selected2892 0 72 4 230166393887 440096293 (by decide) paid2892_72 chunk2892_72

private theorem chunk2892_76 : ((List.range' 76 4).map selected2892).sum=165209235 := by
  decide +kernel

private theorem paid2892_80 : (∑ i∈Ico 0 80,selected2892 i)=230771699415 :=
  @append_credit selected2892 0 76 4 230606490180 165209235 (by decide) paid2892_76 chunk2892_76

private theorem chunk2892_80 : ((List.range' 80 4).map selected2892).sum=25299982 := by
  decide +kernel

private theorem paid2892_84 : (∑ i∈Ico 0 84,selected2892 i)=230796999397 :=
  @append_credit selected2892 0 80 4 230771699415 25299982 (by decide) paid2892_80 chunk2892_80

private theorem chunk2892_84 : ((List.range' 84 4).map selected2892).sum=0 := by
  decide +kernel

private theorem paid2892_88 : (∑ i∈Ico 0 88,selected2892 i)=230796999397 :=
  @append_credit selected2892 0 84 4 230796999397 0 (by decide) paid2892_84 chunk2892_84

private theorem chunk2892_88 : ((List.range' 88 4).map selected2892).sum=0 := by
  decide +kernel

private theorem paid2892_92 : (∑ i∈Ico 0 92,selected2892 i)=230796999397 :=
  @append_credit selected2892 0 88 4 230796999397 0 (by decide) paid2892_88 chunk2892_88

private theorem chunk2892_92 : ((List.range' 92 4).map selected2892).sum=0 := by
  decide +kernel

private theorem paid2892_96 : (∑ i∈Ico 0 96,selected2892 i)=230796999397 :=
  @append_credit selected2892 0 92 4 230796999397 0 (by decide) paid2892_92 chunk2892_92

private theorem chunk2892_96 : ((List.range' 96 4).map selected2892).sum=0 := by
  decide +kernel

private theorem paid2892_100 : (∑ i∈Ico 0 100,selected2892 i)=230796999397 :=
  @append_credit selected2892 0 96 4 230796999397 0 (by decide) paid2892_96 chunk2892_96

private theorem chunk2892_100 : ((List.range' 100 2).map selected2892).sum=0 := by
  decide +kernel

private theorem paid2892_102 : (∑ i∈Ico 0 102,selected2892 i)=230796999397 :=
  @append_credit selected2892 0 100 2 230796999397 0 (by decide) paid2892_100 chunk2892_100

theorem refund2892 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2892≤((n+1)^2-1)^4) (higher : 2893≤J) :
    (230796999397:ℝ)*1414*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1414 m :=
  @refund_from_read n A 2892 2893 J 1414 889 230796999397 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2892 2893 1414 889 prefix2892
      change (∑ i∈Ico 0 102,selected2892 i) ≤ _ at bound
      rwa [paid2892_102] at bound)

#print axioms refund2892

end OppermannP2.D9Terminal.H718
