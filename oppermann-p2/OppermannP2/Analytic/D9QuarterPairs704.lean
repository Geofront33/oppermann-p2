import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H704

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2816 (i : ℕ) : ℕ := #[298, 294, 290, 286, 282, 278, 274, 270, 266, 262, 258, 254, 250, 246, 242, 238, 234, 230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2816 (i : ℕ) : ℕ := rowCredit 2816 2817 1386 (min 851 (prefix2816 i)) i

private theorem chunk2816_0 : ((List.range' 0 4).map selected2816).sum=27486973089 := by
  decide +kernel

private theorem paid2816_4 : (∑ i∈Ico 0 4,selected2816 i)=27486973089 :=
  @append_credit selected2816 0 0 4 0 27486973089 (by decide) (by simp only [Ico_self,sum_empty]) chunk2816_0

private theorem chunk2816_4 : ((List.range' 4 4).map selected2816).sum=24260152105 := by
  decide +kernel

private theorem paid2816_8 : (∑ i∈Ico 0 8,selected2816 i)=51747125194 :=
  @append_credit selected2816 0 4 4 27486973089 24260152105 (by decide) paid2816_4 chunk2816_4

private theorem chunk2816_8 : ((List.range' 8 4).map selected2816).sum=21277334041 := by
  decide +kernel

private theorem paid2816_12 : (∑ i∈Ico 0 12,selected2816 i)=73024459235 :=
  @append_credit selected2816 0 8 4 51747125194 21277334041 (by decide) paid2816_8 chunk2816_8

private theorem chunk2816_12 : ((List.range' 12 4).map selected2816).sum=18526821261 := by
  decide +kernel

private theorem paid2816_16 : (∑ i∈Ico 0 16,selected2816 i)=91551280496 :=
  @append_credit selected2816 0 12 4 73024459235 18526821261 (by decide) paid2816_12 chunk2816_12

private theorem chunk2816_16 : ((List.range' 16 4).map selected2816).sum=15999537781 := by
  decide +kernel

private theorem paid2816_20 : (∑ i∈Ico 0 20,selected2816 i)=107550818277 :=
  @append_credit selected2816 0 16 4 91551280496 15999537781 (by decide) paid2816_16 chunk2816_16

private theorem chunk2816_20 : ((List.range' 20 4).map selected2816).sum=13686521189 := by
  decide +kernel

private theorem paid2816_24 : (∑ i∈Ico 0 24,selected2816 i)=121237339466 :=
  @append_credit selected2816 0 20 4 107550818277 13686521189 (by decide) paid2816_20 chunk2816_20

private theorem chunk2816_24 : ((List.range' 24 4).map selected2816).sum=11578493091 := by
  decide +kernel

private theorem paid2816_28 : (∑ i∈Ico 0 28,selected2816 i)=132815832557 :=
  @append_credit selected2816 0 24 4 121237339466 11578493091 (by decide) paid2816_24 chunk2816_24

private theorem chunk2816_28 : ((List.range' 28 4).map selected2816).sum=9668075445 := by
  decide +kernel

private theorem paid2816_32 : (∑ i∈Ico 0 32,selected2816 i)=142483908002 :=
  @append_credit selected2816 0 28 4 132815832557 9668075445 (by decide) paid2816_28 chunk2816_28

private theorem chunk2816_32 : ((List.range' 32 4).map selected2816).sum=7948141039 := by
  decide +kernel

private theorem paid2816_36 : (∑ i∈Ico 0 36,selected2816 i)=150432049041 :=
  @append_credit selected2816 0 32 4 142483908002 7948141039 (by decide) paid2816_32 chunk2816_32

private theorem chunk2816_36 : ((List.range' 36 4).map selected2816).sum=6411727000 := by
  decide +kernel

private theorem paid2816_40 : (∑ i∈Ico 0 40,selected2816 i)=156843776041 :=
  @append_credit selected2816 0 36 4 150432049041 6411727000 (by decide) paid2816_36 chunk2816_36

private theorem chunk2816_40 : ((List.range' 40 4).map selected2816).sum=5052824973 := by
  decide +kernel

private theorem paid2816_44 : (∑ i∈Ico 0 44,selected2816 i)=161896601014 :=
  @append_credit selected2816 0 40 4 156843776041 5052824973 (by decide) paid2816_40 chunk2816_40

private theorem chunk2816_44 : ((List.range' 44 4).map selected2816).sum=3865972960 := by
  decide +kernel

private theorem paid2816_48 : (∑ i∈Ico 0 48,selected2816 i)=165762573974 :=
  @append_credit selected2816 0 44 4 161896601014 3865972960 (by decide) paid2816_44 chunk2816_44

private theorem chunk2816_48 : ((List.range' 48 4).map selected2816).sum=2846038281 := by
  decide +kernel

private theorem paid2816_52 : (∑ i∈Ico 0 52,selected2816 i)=168608612255 :=
  @append_credit selected2816 0 48 4 165762573974 2846038281 (by decide) paid2816_48 chunk2816_48

private theorem chunk2816_52 : ((List.range' 52 4).map selected2816).sum=1988445993 := by
  decide +kernel

private theorem paid2816_56 : (∑ i∈Ico 0 56,selected2816 i)=170597058248 :=
  @append_credit selected2816 0 52 4 168608612255 1988445993 (by decide) paid2816_52 chunk2816_52

private theorem chunk2816_56 : ((List.range' 56 4).map selected2816).sum=1289128878 := by
  decide +kernel

private theorem paid2816_60 : (∑ i∈Ico 0 60,selected2816 i)=171886187126 :=
  @append_credit selected2816 0 56 4 170597058248 1289128878 (by decide) paid2816_56 chunk2816_56

private theorem chunk2816_60 : ((List.range' 60 4).map selected2816).sum=744416965 := by
  decide +kernel

private theorem paid2816_64 : (∑ i∈Ico 0 64,selected2816 i)=172630604091 :=
  @append_credit selected2816 0 60 4 171886187126 744416965 (by decide) paid2816_60 chunk2816_60

private theorem chunk2816_64 : ((List.range' 64 4).map selected2816).sum=351098672 := by
  decide +kernel

private theorem paid2816_68 : (∑ i∈Ico 0 68,selected2816 i)=172981702763 :=
  @append_credit selected2816 0 64 4 172630604091 351098672 (by decide) paid2816_64 chunk2816_64

private theorem chunk2816_68 : ((List.range' 68 4).map selected2816).sum=106402466 := by
  decide +kernel

private theorem paid2816_72 : (∑ i∈Ico 0 72,selected2816 i)=173088105229 :=
  @append_credit selected2816 0 68 4 172981702763 106402466 (by decide) paid2816_68 chunk2816_68

private theorem chunk2816_72 : ((List.range' 72 4).map selected2816).sum=7294924 := by
  decide +kernel

private theorem paid2816_76 : (∑ i∈Ico 0 76,selected2816 i)=173095400153 :=
  @append_credit selected2816 0 72 4 173088105229 7294924 (by decide) paid2816_72 chunk2816_72

private theorem chunk2816_76 : ((List.range' 76 4).map selected2816).sum=0 := by
  decide +kernel

private theorem paid2816_80 : (∑ i∈Ico 0 80,selected2816 i)=173095400153 :=
  @append_credit selected2816 0 76 4 173095400153 0 (by decide) paid2816_76 chunk2816_76

private theorem chunk2816_80 : ((List.range' 80 4).map selected2816).sum=0 := by
  decide +kernel

private theorem paid2816_84 : (∑ i∈Ico 0 84,selected2816 i)=173095400153 :=
  @append_credit selected2816 0 80 4 173095400153 0 (by decide) paid2816_80 chunk2816_80

private theorem chunk2816_84 : ((List.range' 84 4).map selected2816).sum=0 := by
  decide +kernel

private theorem paid2816_88 : (∑ i∈Ico 0 88,selected2816 i)=173095400153 :=
  @append_credit selected2816 0 84 4 173095400153 0 (by decide) paid2816_84 chunk2816_84

private theorem chunk2816_88 : ((List.range' 88 4).map selected2816).sum=0 := by
  decide +kernel

private theorem paid2816_92 : (∑ i∈Ico 0 92,selected2816 i)=173095400153 :=
  @append_credit selected2816 0 88 4 173095400153 0 (by decide) paid2816_88 chunk2816_88

private theorem chunk2816_92 : ((List.range' 92 4).map selected2816).sum=0 := by
  decide +kernel

private theorem paid2816_96 : (∑ i∈Ico 0 96,selected2816 i)=173095400153 :=
  @append_credit selected2816 0 92 4 173095400153 0 (by decide) paid2816_92 chunk2816_92

private theorem chunk2816_96 : ((List.range' 96 4).map selected2816).sum=0 := by
  decide +kernel

private theorem paid2816_100 : (∑ i∈Ico 0 100,selected2816 i)=173095400153 :=
  @append_credit selected2816 0 96 4 173095400153 0 (by decide) paid2816_96 chunk2816_96

private theorem chunk2816_100 : ((List.range' 100 2).map selected2816).sum=0 := by
  decide +kernel

private theorem paid2816_102 : (∑ i∈Ico 0 102,selected2816 i)=173095400153 :=
  @append_credit selected2816 0 100 2 173095400153 0 (by decide) paid2816_100 chunk2816_100

theorem refund2816 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2816≤((n+1)^2-1)^4) (higher : 2817≤J) :
    (173095400153:ℝ)*1386*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1386 m :=
  @refund_from_read n A 2816 2817 J 1386 851 173095400153 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2816 2817 1386 851 prefix2816
      change (∑ i∈Ico 0 102,selected2816 i) ≤ _ at bound
      rwa [paid2816_102] at bound)

#print axioms refund2816

private def prefix2837 (i : ℕ) : ℕ := #[308, 304, 300, 296, 292, 288, 284, 280, 276, 272, 268, 264, 260, 256, 252, 248, 244, 240, 236, 232, 228, 224, 220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2837 (i : ℕ) : ℕ := rowCredit 2837 2838 1386 (min 861 (prefix2837 i)) i

private theorem chunk2837_0 : ((List.range' 0 4).map selected2837).sum=29383037907 := by
  decide +kernel

private theorem paid2837_4 : (∑ i∈Ico 0 4,selected2837 i)=29383037907 :=
  @append_credit selected2837 0 0 4 0 29383037907 (by decide) (by simp only [Ico_self,sum_empty]) chunk2837_0

private theorem chunk2837_4 : ((List.range' 4 4).map selected2837).sum=26031308787 := by
  decide +kernel

private theorem paid2837_8 : (∑ i∈Ico 0 8,selected2837 i)=55414346694 :=
  @append_credit selected2837 0 4 4 29383037907 26031308787 (by decide) paid2837_4 chunk2837_4

private theorem chunk2837_8 : ((List.range' 8 4).map selected2837).sum=22927334813 := by
  decide +kernel

private theorem paid2837_12 : (∑ i∈Ico 0 12,selected2837 i)=78341681507 :=
  @append_credit selected2837 0 8 4 55414346694 22927334813 (by decide) paid2837_8 chunk2837_8

private theorem chunk2837_12 : ((List.range' 12 4).map selected2837).sum=20059103022 := by
  decide +kernel

private theorem paid2837_16 : (∑ i∈Ico 0 16,selected2837 i)=98400784529 :=
  @append_credit selected2837 0 12 4 78341681507 20059103022 (by decide) paid2837_12 chunk2837_12

private theorem chunk2837_16 : ((List.range' 16 4).map selected2837).sum=17417370871 := by
  decide +kernel

private theorem paid2837_20 : (∑ i∈Ico 0 20,selected2837 i)=115818155400 :=
  @append_credit selected2837 0 16 4 98400784529 17417370871 (by decide) paid2837_16 chunk2837_16

private theorem chunk2837_20 : ((List.range' 20 4).map selected2837).sum=14992982065 := by
  decide +kernel

private theorem paid2837_24 : (∑ i∈Ico 0 24,selected2837 i)=130811137465 :=
  @append_credit selected2837 0 20 4 115818155400 14992982065 (by decide) paid2837_20 chunk2837_20

private theorem chunk2837_24 : ((List.range' 24 4).map selected2837).sum=12776373903 := by
  decide +kernel

private theorem paid2837_28 : (∑ i∈Ico 0 28,selected2837 i)=143587511368 :=
  @append_credit selected2837 0 24 4 130811137465 12776373903 (by decide) paid2837_24 chunk2837_24

private theorem chunk2837_28 : ((List.range' 28 4).map selected2837).sum=10760003495 := by
  decide +kernel

private theorem paid2837_32 : (∑ i∈Ico 0 32,selected2837 i)=154347514863 :=
  @append_credit selected2837 0 28 4 143587511368 10760003495 (by decide) paid2837_28 chunk2837_28

private theorem chunk2837_32 : ((List.range' 32 4).map selected2837).sum=8936559390 := by
  decide +kernel

private theorem paid2837_36 : (∑ i∈Ico 0 36,selected2837 i)=163284074253 :=
  @append_credit selected2837 0 32 4 154347514863 8936559390 (by decide) paid2837_32 chunk2837_32

private theorem chunk2837_36 : ((List.range' 36 4).map selected2837).sum=7298846284 := by
  decide +kernel

private theorem paid2837_40 : (∑ i∈Ico 0 40,selected2837 i)=170582920537 :=
  @append_credit selected2837 0 36 4 163284074253 7298846284 (by decide) paid2837_36 chunk2837_36

private theorem chunk2837_40 : ((List.range' 40 4).map selected2837).sum=5840669930 := by
  decide +kernel

private theorem paid2837_44 : (∑ i∈Ico 0 44,selected2837 i)=176423590467 :=
  @append_credit selected2837 0 40 4 170582920537 5840669930 (by decide) paid2837_40 chunk2837_40

private theorem chunk2837_44 : ((List.range' 44 4).map selected2837).sum=4556393764 := by
  decide +kernel

private theorem paid2837_48 : (∑ i∈Ico 0 48,selected2837 i)=180979984231 :=
  @append_credit selected2837 0 44 4 176423590467 4556393764 (by decide) paid2837_44 chunk2837_44

private theorem chunk2837_48 : ((List.range' 48 4).map selected2837).sum=3440686367 := by
  decide +kernel

private theorem paid2837_52 : (∑ i∈Ico 0 52,selected2837 i)=184420670598 :=
  @append_credit selected2837 0 48 4 180979984231 3440686367 (by decide) paid2837_48 chunk2837_48

private theorem chunk2837_52 : ((List.range' 52 4).map selected2837).sum=2488782116 := by
  decide +kernel

private theorem paid2837_56 : (∑ i∈Ico 0 56,selected2837 i)=186909452714 :=
  @append_credit selected2837 0 52 4 184420670598 2488782116 (by decide) paid2837_52 chunk2837_52

private theorem chunk2837_56 : ((List.range' 56 4).map selected2837).sum=1696433132 := by
  decide +kernel

private theorem paid2837_60 : (∑ i∈Ico 0 60,selected2837 i)=188605885846 :=
  @append_credit selected2837 0 56 4 186909452714 1696433132 (by decide) paid2837_56 chunk2837_56

private theorem chunk2837_60 : ((List.range' 60 4).map selected2837).sum=1059772358 := by
  decide +kernel

private theorem paid2837_64 : (∑ i∈Ico 0 64,selected2837 i)=189665658204 :=
  @append_credit selected2837 0 60 4 188605885846 1059772358 (by decide) paid2837_60 chunk2837_60

private theorem chunk2837_64 : ((List.range' 64 4).map selected2837).sum=575394784 := by
  decide +kernel

private theorem paid2837_68 : (∑ i∈Ico 0 68,selected2837 i)=190241052988 :=
  @append_credit selected2837 0 64 4 189665658204 575394784 (by decide) paid2837_64 chunk2837_64

private theorem chunk2837_68 : ((List.range' 68 4).map selected2837).sum=240329008 := by
  decide +kernel

private theorem paid2837_72 : (∑ i∈Ico 0 72,selected2837 i)=190481381996 :=
  @append_credit selected2837 0 68 4 190241052988 240329008 (by decide) paid2837_68 chunk2837_68

private theorem chunk2837_72 : ((List.range' 72 4).map selected2837).sum=52033578 := by
  decide +kernel

private theorem paid2837_76 : (∑ i∈Ico 0 76,selected2837 i)=190533415574 :=
  @append_credit selected2837 0 72 4 190481381996 52033578 (by decide) paid2837_72 chunk2837_72

private theorem chunk2837_76 : ((List.range' 76 4).map selected2837).sum=578404 := by
  decide +kernel

private theorem paid2837_80 : (∑ i∈Ico 0 80,selected2837 i)=190533993978 :=
  @append_credit selected2837 0 76 4 190533415574 578404 (by decide) paid2837_76 chunk2837_76

private theorem chunk2837_80 : ((List.range' 80 4).map selected2837).sum=0 := by
  decide +kernel

private theorem paid2837_84 : (∑ i∈Ico 0 84,selected2837 i)=190533993978 :=
  @append_credit selected2837 0 80 4 190533993978 0 (by decide) paid2837_80 chunk2837_80

private theorem chunk2837_84 : ((List.range' 84 4).map selected2837).sum=0 := by
  decide +kernel

private theorem paid2837_88 : (∑ i∈Ico 0 88,selected2837 i)=190533993978 :=
  @append_credit selected2837 0 84 4 190533993978 0 (by decide) paid2837_84 chunk2837_84

private theorem chunk2837_88 : ((List.range' 88 4).map selected2837).sum=0 := by
  decide +kernel

private theorem paid2837_92 : (∑ i∈Ico 0 92,selected2837 i)=190533993978 :=
  @append_credit selected2837 0 88 4 190533993978 0 (by decide) paid2837_88 chunk2837_88

private theorem chunk2837_92 : ((List.range' 92 4).map selected2837).sum=0 := by
  decide +kernel

private theorem paid2837_96 : (∑ i∈Ico 0 96,selected2837 i)=190533993978 :=
  @append_credit selected2837 0 92 4 190533993978 0 (by decide) paid2837_92 chunk2837_92

private theorem chunk2837_96 : ((List.range' 96 4).map selected2837).sum=0 := by
  decide +kernel

private theorem paid2837_100 : (∑ i∈Ico 0 100,selected2837 i)=190533993978 :=
  @append_credit selected2837 0 96 4 190533993978 0 (by decide) paid2837_96 chunk2837_96

private theorem chunk2837_100 : ((List.range' 100 2).map selected2837).sum=0 := by
  decide +kernel

private theorem paid2837_102 : (∑ i∈Ico 0 102,selected2837 i)=190533993978 :=
  @append_credit selected2837 0 100 2 190533993978 0 (by decide) paid2837_100 chunk2837_100

theorem refund2837 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2837≤((n+1)^2-1)^4) (higher : 2838≤J) :
    (190533993978:ℝ)*1386*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1386 m :=
  @refund_from_read n A 2837 2838 J 1386 861 190533993978 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2837 2838 1386 861 prefix2837
      change (∑ i∈Ico 0 102,selected2837 i) ≤ _ at bound
      rwa [paid2837_102] at bound)

#print axioms refund2837

end OppermannP2.D9Terminal.H704
