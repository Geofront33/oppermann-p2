import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H726

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2904 (i : ℕ) : ℕ := #[342, 338, 334, 330, 326, 322, 318, 314, 310, 306, 302, 298, 294, 290, 286, 282, 278, 274, 270, 266, 262, 258, 254, 250, 246, 242, 238, 234, 230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 113, 109, 105, 101, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2904 (i : ℕ) : ℕ := rowCredit 2904 2905 1430 (min 895 (prefix2904 i)) i

private theorem chunk2904_0 : ((List.range' 0 4).map selected2904).sum=33091824274 := by
  decide +kernel

private theorem paid2904_4 : (∑ i∈Ico 0 4,selected2904 i)=33091824274 :=
  @append_credit selected2904 0 0 4 0 33091824274 (by decide) (by simp only [Ico_self,sum_empty]) chunk2904_0

private theorem chunk2904_4 : ((List.range' 4 4).map selected2904).sum=29636460772 := by
  decide +kernel

private theorem paid2904_8 : (∑ i∈Ico 0 8,selected2904 i)=62728285046 :=
  @append_credit selected2904 0 4 4 33091824274 29636460772 (by decide) paid2904_4 chunk2904_4

private theorem chunk2904_8 : ((List.range' 8 4).map selected2904).sum=26420269735 := by
  decide +kernel

private theorem paid2904_12 : (∑ i∈Ico 0 12,selected2904 i)=89148554781 :=
  @append_credit selected2904 0 8 4 62728285046 26420269735 (by decide) paid2904_8 chunk2904_8

private theorem chunk2904_12 : ((List.range' 12 4).map selected2904).sum=23431174367 := by
  decide +kernel

private theorem paid2904_16 : (∑ i∈Ico 0 16,selected2904 i)=112579729148 :=
  @append_credit selected2904 0 12 4 89148554781 23431174367 (by decide) paid2904_12 chunk2904_12

private theorem chunk2904_16 : ((List.range' 16 4).map selected2904).sum=20660125586 := by
  decide +kernel

private theorem paid2904_20 : (∑ i∈Ico 0 20,selected2904 i)=133239854734 :=
  @append_credit selected2904 0 16 4 112579729148 20660125586 (by decide) paid2904_16 chunk2904_16

private theorem chunk2904_20 : ((List.range' 20 4).map selected2904).sum=18098070872 := by
  decide +kernel

private theorem paid2904_24 : (∑ i∈Ico 0 24,selected2904 i)=151337925606 :=
  @append_credit selected2904 0 20 4 133239854734 18098070872 (by decide) paid2904_20 chunk2904_20

private theorem chunk2904_24 : ((List.range' 24 4).map selected2904).sum=15735284715 := by
  decide +kernel

private theorem paid2904_28 : (∑ i∈Ico 0 28,selected2904 i)=167073210321 :=
  @append_credit selected2904 0 24 4 151337925606 15735284715 (by decide) paid2904_24 chunk2904_24

private theorem chunk2904_28 : ((List.range' 28 4).map selected2904).sum=13564292129 := by
  decide +kernel

private theorem paid2904_32 : (∑ i∈Ico 0 32,selected2904 i)=180637502450 :=
  @append_credit selected2904 0 28 4 167073210321 13564292129 (by decide) paid2904_28 chunk2904_28

private theorem chunk2904_32 : ((List.range' 32 4).map selected2904).sum=11577771939 := by
  decide +kernel

private theorem paid2904_36 : (∑ i∈Ico 0 36,selected2904 i)=192215274389 :=
  @append_credit selected2904 0 32 4 180637502450 11577771939 (by decide) paid2904_32 chunk2904_32

private theorem chunk2904_36 : ((List.range' 36 4).map selected2904).sum=9768345735 := by
  decide +kernel

private theorem paid2904_40 : (∑ i∈Ico 0 40,selected2904 i)=201983620124 :=
  @append_credit selected2904 0 36 4 192215274389 9768345735 (by decide) paid2904_36 chunk2904_36

private theorem chunk2904_40 : ((List.range' 40 4).map selected2904).sum=8129711993 := by
  decide +kernel

private theorem paid2904_44 : (∑ i∈Ico 0 44,selected2904 i)=210113332117 :=
  @append_credit selected2904 0 40 4 201983620124 8129711993 (by decide) paid2904_40 chunk2904_40

private theorem chunk2904_44 : ((List.range' 44 4).map selected2904).sum=6656123953 := by
  decide +kernel

private theorem paid2904_48 : (∑ i∈Ico 0 48,selected2904 i)=216769456070 :=
  @append_credit selected2904 0 44 4 210113332117 6656123953 (by decide) paid2904_44 chunk2904_44

private theorem chunk2904_48 : ((List.range' 48 4).map selected2904).sum=5342033408 := by
  decide +kernel

private theorem paid2904_52 : (∑ i∈Ico 0 52,selected2904 i)=222111489478 :=
  @append_credit selected2904 0 48 4 216769456070 5342033408 (by decide) paid2904_48 chunk2904_48

private theorem chunk2904_52 : ((List.range' 52 4).map selected2904).sum=4182440022 := by
  decide +kernel

private theorem paid2904_56 : (∑ i∈Ico 0 56,selected2904 i)=226293929500 :=
  @append_credit selected2904 0 52 4 222111489478 4182440022 (by decide) paid2904_52 chunk2904_52

private theorem chunk2904_56 : ((List.range' 56 4).map selected2904).sum=3172860001 := by
  decide +kernel

private theorem paid2904_60 : (∑ i∈Ico 0 60,selected2904 i)=229466789501 :=
  @append_credit selected2904 0 56 4 226293929500 3172860001 (by decide) paid2904_56 chunk2904_56

private theorem chunk2904_60 : ((List.range' 60 4).map selected2904).sum=2309103160 := by
  decide +kernel

private theorem paid2904_64 : (∑ i∈Ico 0 64,selected2904 i)=231775892661 :=
  @append_credit selected2904 0 60 4 229466789501 2309103160 (by decide) paid2904_60 chunk2904_60

private theorem chunk2904_64 : ((List.range' 64 4).map selected2904).sum=1587420824 := by
  decide +kernel

private theorem paid2904_68 : (∑ i∈Ico 0 68,selected2904 i)=233363313485 :=
  @append_credit selected2904 0 64 4 231775892661 1587420824 (by decide) paid2904_64 chunk2904_64

private theorem chunk2904_68 : ((List.range' 68 4).map selected2904).sum=1004443961 := by
  decide +kernel

private theorem paid2904_72 : (∑ i∈Ico 0 72,selected2904 i)=234367757446 :=
  @append_credit selected2904 0 68 4 233363313485 1004443961 (by decide) paid2904_68 chunk2904_68

private theorem chunk2904_72 : ((List.range' 72 4).map selected2904).sum=557198927 := by
  decide +kernel

private theorem paid2904_76 : (∑ i∈Ico 0 76,selected2904 i)=234924956373 :=
  @append_credit selected2904 0 72 4 234367757446 557198927 (by decide) paid2904_72 chunk2904_72

private theorem chunk2904_76 : ((List.range' 76 4).map selected2904).sum=243047290 := by
  decide +kernel

private theorem paid2904_80 : (∑ i∈Ico 0 80,selected2904 i)=235168003663 :=
  @append_credit selected2904 0 76 4 234924956373 243047290 (by decide) paid2904_76 chunk2904_76

private theorem chunk2904_80 : ((List.range' 80 4).map selected2904).sum=59741829 := by
  decide +kernel

private theorem paid2904_84 : (∑ i∈Ico 0 84,selected2904 i)=235227745492 :=
  @append_credit selected2904 0 80 4 235168003663 59741829 (by decide) paid2904_80 chunk2904_80

private theorem chunk2904_84 : ((List.range' 84 4).map selected2904).sum=1490346 := by
  decide +kernel

private theorem paid2904_88 : (∑ i∈Ico 0 88,selected2904 i)=235229235838 :=
  @append_credit selected2904 0 84 4 235227745492 1490346 (by decide) paid2904_84 chunk2904_84

private theorem chunk2904_88 : ((List.range' 88 4).map selected2904).sum=0 := by
  decide +kernel

private theorem paid2904_92 : (∑ i∈Ico 0 92,selected2904 i)=235229235838 :=
  @append_credit selected2904 0 88 4 235229235838 0 (by decide) paid2904_88 chunk2904_88

private theorem chunk2904_92 : ((List.range' 92 4).map selected2904).sum=0 := by
  decide +kernel

private theorem paid2904_96 : (∑ i∈Ico 0 96,selected2904 i)=235229235838 :=
  @append_credit selected2904 0 92 4 235229235838 0 (by decide) paid2904_92 chunk2904_92

private theorem chunk2904_96 : ((List.range' 96 4).map selected2904).sum=0 := by
  decide +kernel

private theorem paid2904_100 : (∑ i∈Ico 0 100,selected2904 i)=235229235838 :=
  @append_credit selected2904 0 96 4 235229235838 0 (by decide) paid2904_96 chunk2904_96

private theorem chunk2904_100 : ((List.range' 100 2).map selected2904).sum=0 := by
  decide +kernel

private theorem paid2904_102 : (∑ i∈Ico 0 102,selected2904 i)=235229235838 :=
  @append_credit selected2904 0 100 2 235229235838 0 (by decide) paid2904_100 chunk2904_100

theorem refund2904 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2904≤((n+1)^2-1)^4) (higher : 2905≤J) :
    (235229235838:ℝ)*1430*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1430 m :=
  @refund_from_read n A 2904 2905 J 1430 895 235229235838 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2904 2905 1430 895 prefix2904
      change (∑ i∈Ico 0 102,selected2904 i) ≤ _ at bound
      rwa [paid2904_102] at bound)

#print axioms refund2904

private def prefix2924 (i : ℕ) : ℕ := #[352, 348, 344, 340, 336, 332, 328, 324, 320, 316, 312, 308, 304, 300, 296, 292, 288, 284, 280, 276, 272, 268, 264, 260, 256, 252, 248, 244, 240, 236, 232, 228, 224, 220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2924 (i : ℕ) : ℕ := rowCredit 2924 2925 1430 (min 905 (prefix2924 i)) i

private theorem chunk2924_0 : ((List.range' 0 4).map selected2924).sum=35031757286 := by
  decide +kernel

private theorem paid2924_4 : (∑ i∈Ico 0 4,selected2924 i)=35031757286 :=
  @append_credit selected2924 0 0 4 0 35031757286 (by decide) (by simp only [Ico_self,sum_empty]) chunk2924_0

private theorem chunk2924_4 : ((List.range' 4 4).map selected2924).sum=31462291049 := by
  decide +kernel

private theorem paid2924_8 : (∑ i∈Ico 0 8,selected2924 i)=66494048335 :=
  @append_credit selected2924 0 4 4 35031757286 31462291049 (by decide) paid2924_4 chunk2924_4

private theorem chunk2924_8 : ((List.range' 8 4).map selected2924).sum=28135429334 := by
  decide +kernel

private theorem paid2924_12 : (∑ i∈Ico 0 12,selected2924 i)=94629477669 :=
  @append_credit selected2924 0 8 4 66494048335 28135429334 (by decide) paid2924_8 chunk2924_8

private theorem chunk2924_12 : ((List.range' 12 4).map selected2924).sum=25038806301 := by
  decide +kernel

private theorem paid2924_16 : (∑ i∈Ico 0 16,selected2924 i)=119668283970 :=
  @append_credit selected2924 0 12 4 94629477669 25038806301 (by decide) paid2924_12 chunk2924_12

private theorem chunk2924_16 : ((List.range' 16 4).map selected2924).sum=22163236611 := by
  decide +kernel

private theorem paid2924_20 : (∑ i∈Ico 0 20,selected2924 i)=141831520581 :=
  @append_credit selected2924 0 16 4 119668283970 22163236611 (by decide) paid2924_16 chunk2924_16

private theorem chunk2924_20 : ((List.range' 20 4).map selected2924).sum=19499504907 := by
  decide +kernel

private theorem paid2924_24 : (∑ i∈Ico 0 24,selected2924 i)=161331025488 :=
  @append_credit selected2924 0 20 4 141831520581 19499504907 (by decide) paid2924_20 chunk2924_20

private theorem chunk2924_24 : ((List.range' 24 4).map selected2924).sum=17037624717 := by
  decide +kernel

private theorem paid2924_28 : (∑ i∈Ico 0 28,selected2924 i)=178368650205 :=
  @append_credit selected2924 0 24 4 161331025488 17037624717 (by decide) paid2924_24 chunk2924_24

private theorem chunk2924_28 : ((List.range' 28 4).map selected2924).sum=14769986889 := by
  decide +kernel

private theorem paid2924_32 : (∑ i∈Ico 0 32,selected2924 i)=193138637094 :=
  @append_credit selected2924 0 28 4 178368650205 14769986889 (by decide) paid2924_28 chunk2924_28

private theorem chunk2924_32 : ((List.range' 32 4).map selected2924).sum=12689117512 := by
  decide +kernel

private theorem paid2924_36 : (∑ i∈Ico 0 36,selected2924 i)=205827754606 :=
  @append_credit selected2924 0 32 4 193138637094 12689117512 (by decide) paid2924_32 chunk2924_32

private theorem chunk2924_36 : ((List.range' 36 4).map selected2924).sum=10787431018 := by
  decide +kernel

private theorem paid2924_40 : (∑ i∈Ico 0 40,selected2924 i)=216615185624 :=
  @append_credit selected2924 0 36 4 205827754606 10787431018 (by decide) paid2924_36 chunk2924_36

private theorem chunk2924_40 : ((List.range' 40 4).map selected2924).sum=9058470185 := by
  decide +kernel

private theorem paid2924_44 : (∑ i∈Ico 0 44,selected2924 i)=225673655809 :=
  @append_credit selected2924 0 40 4 216615185624 9058470185 (by decide) paid2924_40 chunk2924_40

private theorem chunk2924_44 : ((List.range' 44 4).map selected2924).sum=7496347141 := by
  decide +kernel

private theorem paid2924_48 : (∑ i∈Ico 0 48,selected2924 i)=233170002950 :=
  @append_credit selected2924 0 44 4 225673655809 7496347141 (by decide) paid2924_44 chunk2924_44

private theorem chunk2924_48 : ((List.range' 48 4).map selected2924).sum=6095345867 := by
  decide +kernel

private theorem paid2924_52 : (∑ i∈Ico 0 52,selected2924 i)=239265348817 :=
  @append_credit selected2924 0 48 4 233170002950 6095345867 (by decide) paid2924_48 chunk2924_48

private theorem chunk2924_52 : ((List.range' 52 4).map selected2924).sum=4850307987 := by
  decide +kernel

private theorem paid2924_56 : (∑ i∈Ico 0 56,selected2924 i)=244115656804 :=
  @append_credit selected2924 0 52 4 239265348817 4850307987 (by decide) paid2924_52 chunk2924_52

private theorem chunk2924_56 : ((List.range' 56 4).map selected2924).sum=3756607176 := by
  decide +kernel

private theorem paid2924_60 : (∑ i∈Ico 0 60,selected2924 i)=247872263980 :=
  @append_credit selected2924 0 56 4 244115656804 3756607176 (by decide) paid2924_56 chunk2924_56

private theorem chunk2924_60 : ((List.range' 60 4).map selected2924).sum=2809892956 := by
  decide +kernel

private theorem paid2924_64 : (∑ i∈Ico 0 64,selected2924 i)=250682156936 :=
  @append_credit selected2924 0 60 4 247872263980 2809892956 (by decide) paid2924_60 chunk2924_60

private theorem chunk2924_64 : ((List.range' 64 4).map selected2924).sum=2006263667 := by
  decide +kernel

private theorem paid2924_68 : (∑ i∈Ico 0 68,selected2924 i)=252688420603 :=
  @append_credit selected2924 0 64 4 250682156936 2006263667 (by decide) paid2924_64 chunk2924_64

private theorem chunk2924_68 : ((List.range' 68 4).map selected2924).sum=1342193044 := by
  decide +kernel

private theorem paid2924_72 : (∑ i∈Ico 0 72,selected2924 i)=254030613647 :=
  @append_credit selected2924 0 68 4 252688420603 1342193044 (by decide) paid2924_68 chunk2924_68

private theorem chunk2924_72 : ((List.range' 72 4).map selected2924).sum=814554950 := by
  decide +kernel

private theorem paid2924_76 : (∑ i∈Ico 0 76,selected2924 i)=254845168597 :=
  @append_credit selected2924 0 72 4 254030613647 814554950 (by decide) paid2924_72 chunk2924_72

private theorem chunk2924_76 : ((List.range' 76 4).map selected2924).sum=420542422 := by
  decide +kernel

private theorem paid2924_80 : (∑ i∈Ico 0 80,selected2924 i)=255265711019 :=
  @append_credit selected2924 0 76 4 254845168597 420542422 (by decide) paid2924_76 chunk2924_76

private theorem chunk2924_80 : ((List.range' 80 4).map selected2924).sum=157746620 := by
  decide +kernel

private theorem paid2924_84 : (∑ i∈Ico 0 84,selected2924 i)=255423457639 :=
  @append_credit selected2924 0 80 4 255265711019 157746620 (by decide) paid2924_80 chunk2924_80

private theorem chunk2924_84 : ((List.range' 84 4).map selected2924).sum=24090932 := by
  decide +kernel

private theorem paid2924_88 : (∑ i∈Ico 0 88,selected2924 i)=255447548571 :=
  @append_credit selected2924 0 84 4 255423457639 24090932 (by decide) paid2924_84 chunk2924_84

private theorem chunk2924_88 : ((List.range' 88 4).map selected2924).sum=0 := by
  decide +kernel

private theorem paid2924_92 : (∑ i∈Ico 0 92,selected2924 i)=255447548571 :=
  @append_credit selected2924 0 88 4 255447548571 0 (by decide) paid2924_88 chunk2924_88

private theorem chunk2924_92 : ((List.range' 92 4).map selected2924).sum=0 := by
  decide +kernel

private theorem paid2924_96 : (∑ i∈Ico 0 96,selected2924 i)=255447548571 :=
  @append_credit selected2924 0 92 4 255447548571 0 (by decide) paid2924_92 chunk2924_92

private theorem chunk2924_96 : ((List.range' 96 4).map selected2924).sum=0 := by
  decide +kernel

private theorem paid2924_100 : (∑ i∈Ico 0 100,selected2924 i)=255447548571 :=
  @append_credit selected2924 0 96 4 255447548571 0 (by decide) paid2924_96 chunk2924_96

private theorem chunk2924_100 : ((List.range' 100 2).map selected2924).sum=0 := by
  decide +kernel

private theorem paid2924_102 : (∑ i∈Ico 0 102,selected2924 i)=255447548571 :=
  @append_credit selected2924 0 100 2 255447548571 0 (by decide) paid2924_100 chunk2924_100

theorem refund2924 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2924≤((n+1)^2-1)^4) (higher : 2925≤J) :
    (255447548571:ℝ)*1430*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1430 m :=
  @refund_from_read n A 2924 2925 J 1430 905 255447548571 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2924 2925 1430 905 prefix2924
      change (∑ i∈Ico 0 102,selected2924 i) ≤ _ at bound
      rwa [paid2924_102] at bound)

#print axioms refund2924

end OppermannP2.D9Terminal.H726
