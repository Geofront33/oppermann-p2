import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H710

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2842 (i : ℕ) : ℕ := #[311, 307, 303, 299, 295, 291, 287, 283, 279, 275, 271, 267, 263, 259, 255, 251, 247, 243, 239, 235, 231, 227, 223, 219, 215, 211, 207, 203, 199, 195, 191, 187, 183, 179, 175, 171, 167, 163, 159, 155, 151, 147, 143, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 14, 10, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2842 (i : ℕ) : ℕ := rowCredit 2842 2843 1398 (min 864 (prefix2842 i)) i

private theorem chunk2842_0 : ((List.range' 0 4).map selected2842).sum=29203713891 := by
  decide +kernel

private theorem paid2842_4 : (∑ i∈Ico 0 4,selected2842 i)=29203713891 :=
  @append_credit selected2842 0 0 4 0 29203713891 (by decide) (by simp only [Ico_self,sum_empty]) chunk2842_0

private theorem chunk2842_4 : ((List.range' 4 4).map selected2842).sum=25898823455 := by
  decide +kernel

private theorem paid2842_8 : (∑ i∈Ico 0 8,selected2842 i)=55102537346 :=
  @append_credit selected2842 0 4 4 29203713891 25898823455 (by decide) paid2842_4 chunk2842_4

private theorem chunk2842_8 : ((List.range' 8 4).map selected2842).sum=22836858154 := by
  decide +kernel

private theorem paid2842_12 : (∑ i∈Ico 0 12,selected2842 i)=77939395500 :=
  @append_credit selected2842 0 8 4 55102537346 22836858154 (by decide) paid2842_8 chunk2842_8

private theorem chunk2842_12 : ((List.range' 12 4).map selected2842).sum=20005980105 := by
  decide +kernel

private theorem paid2842_16 : (∑ i∈Ico 0 16,selected2842 i)=97945375605 :=
  @append_credit selected2842 0 12 4 77939395500 20005980105 (by decide) paid2842_12 chunk2842_12

private theorem chunk2842_16 : ((List.range' 16 4).map selected2842).sum=17397097352 := by
  decide +kernel

private theorem paid2842_20 : (∑ i∈Ico 0 20,selected2842 i)=115342472957 :=
  @append_credit selected2842 0 16 4 97945375605 17397097352 (by decide) paid2842_16 chunk2842_16

private theorem chunk2842_20 : ((List.range' 20 4).map selected2842).sum=15001195814 := by
  decide +kernel

private theorem paid2842_24 : (∑ i∈Ico 0 24,selected2842 i)=130343668771 :=
  @append_credit selected2842 0 20 4 115342472957 15001195814 (by decide) paid2842_20 chunk2842_20

private theorem chunk2842_24 : ((List.range' 24 4).map selected2842).sum=12808839718 := by
  decide +kernel

private theorem paid2842_28 : (∑ i∈Ico 0 28,selected2842 i)=143152508489 :=
  @append_credit selected2842 0 24 4 130343668771 12808839718 (by decide) paid2842_24 chunk2842_24

private theorem chunk2842_28 : ((List.range' 28 4).map selected2842).sum=10812598744 := by
  decide +kernel

private theorem paid2842_32 : (∑ i∈Ico 0 32,selected2842 i)=153965107233 :=
  @append_credit selected2842 0 28 4 143152508489 10812598744 (by decide) paid2842_28 chunk2842_28

private theorem chunk2842_32 : ((List.range' 32 4).map selected2842).sum=9005263773 := by
  decide +kernel

private theorem paid2842_36 : (∑ i∈Ico 0 36,selected2842 i)=162970371006 :=
  @append_credit selected2842 0 32 4 153965107233 9005263773 (by decide) paid2842_32 chunk2842_32

private theorem chunk2842_36 : ((List.range' 36 4).map selected2842).sum=7379725402 := by
  decide +kernel

private theorem paid2842_40 : (∑ i∈Ico 0 40,selected2842 i)=170350096408 :=
  @append_credit selected2842 0 36 4 162970371006 7379725402 (by decide) paid2842_36 chunk2842_36

private theorem chunk2842_40 : ((List.range' 40 4).map selected2842).sum=5929864802 := by
  decide +kernel

private theorem paid2842_44 : (∑ i∈Ico 0 44,selected2842 i)=176279961210 :=
  @append_credit selected2842 0 40 4 170350096408 5929864802 (by decide) paid2842_40 chunk2842_40

private theorem chunk2842_44 : ((List.range' 44 4).map selected2842).sum=4650110882 := by
  decide +kernel

private theorem paid2842_48 : (∑ i∈Ico 0 48,selected2842 i)=180930072092 :=
  @append_credit selected2842 0 44 4 176279961210 4650110882 (by decide) paid2842_44 chunk2842_44

private theorem chunk2842_48 : ((List.range' 48 4).map selected2842).sum=3535183390 := by
  decide +kernel

private theorem paid2842_52 : (∑ i∈Ico 0 52,selected2842 i)=184465255482 :=
  @append_credit selected2842 0 48 4 180930072092 3535183390 (by decide) paid2842_48 chunk2842_48

private theorem chunk2842_52 : ((List.range' 52 4).map selected2842).sum=2580356624 := by
  decide +kernel

private theorem paid2842_56 : (∑ i∈Ico 0 56,selected2842 i)=187045612106 :=
  @append_credit selected2842 0 52 4 184465255482 2580356624 (by decide) paid2842_52 chunk2842_52

private theorem chunk2842_56 : ((List.range' 56 4).map selected2842).sum=1781412952 := by
  decide +kernel

private theorem paid2842_60 : (∑ i∈Ico 0 60,selected2842 i)=188827025058 :=
  @append_credit selected2842 0 56 4 187045612106 1781412952 (by decide) paid2842_56 chunk2842_56

private theorem chunk2842_60 : ((List.range' 60 4).map selected2842).sum=1134501405 := by
  decide +kernel

private theorem paid2842_64 : (∑ i∈Ico 0 64,selected2842 i)=189961526463 :=
  @append_credit selected2842 0 60 4 188827025058 1134501405 (by decide) paid2842_60 chunk2842_60

private theorem chunk2842_64 : ((List.range' 64 4).map selected2842).sum=636222804 := by
  decide +kernel

private theorem paid2842_68 : (∑ i∈Ico 0 68,selected2842 i)=190597749267 :=
  @append_credit selected2842 0 64 4 189961526463 636222804 (by decide) paid2842_64 chunk2842_64

private theorem chunk2842_68 : ((List.range' 68 4).map selected2842).sum=283598796 := by
  decide +kernel

private theorem paid2842_72 : (∑ i∈Ico 0 72,selected2842 i)=190881348063 :=
  @append_credit selected2842 0 68 4 190597749267 283598796 (by decide) paid2842_68 chunk2842_68

private theorem chunk2842_72 : ((List.range' 72 4).map selected2842).sum=74069306 := by
  decide +kernel

private theorem paid2842_76 : (∑ i∈Ico 0 76,selected2842 i)=190955417369 :=
  @append_credit selected2842 0 72 4 190881348063 74069306 (by decide) paid2842_72 chunk2842_72

private theorem chunk2842_76 : ((List.range' 76 4).map selected2842).sum=2576637 := by
  decide +kernel

private theorem paid2842_80 : (∑ i∈Ico 0 80,selected2842 i)=190957994006 :=
  @append_credit selected2842 0 76 4 190955417369 2576637 (by decide) paid2842_76 chunk2842_76

private theorem chunk2842_80 : ((List.range' 80 4).map selected2842).sum=0 := by
  decide +kernel

private theorem paid2842_84 : (∑ i∈Ico 0 84,selected2842 i)=190957994006 :=
  @append_credit selected2842 0 80 4 190957994006 0 (by decide) paid2842_80 chunk2842_80

private theorem chunk2842_84 : ((List.range' 84 4).map selected2842).sum=0 := by
  decide +kernel

private theorem paid2842_88 : (∑ i∈Ico 0 88,selected2842 i)=190957994006 :=
  @append_credit selected2842 0 84 4 190957994006 0 (by decide) paid2842_84 chunk2842_84

private theorem chunk2842_88 : ((List.range' 88 4).map selected2842).sum=0 := by
  decide +kernel

private theorem paid2842_92 : (∑ i∈Ico 0 92,selected2842 i)=190957994006 :=
  @append_credit selected2842 0 88 4 190957994006 0 (by decide) paid2842_88 chunk2842_88

private theorem chunk2842_92 : ((List.range' 92 4).map selected2842).sum=0 := by
  decide +kernel

private theorem paid2842_96 : (∑ i∈Ico 0 96,selected2842 i)=190957994006 :=
  @append_credit selected2842 0 92 4 190957994006 0 (by decide) paid2842_92 chunk2842_92

private theorem chunk2842_96 : ((List.range' 96 4).map selected2842).sum=0 := by
  decide +kernel

private theorem paid2842_100 : (∑ i∈Ico 0 100,selected2842 i)=190957994006 :=
  @append_credit selected2842 0 96 4 190957994006 0 (by decide) paid2842_96 chunk2842_96

private theorem chunk2842_100 : ((List.range' 100 2).map selected2842).sum=0 := by
  decide +kernel

private theorem paid2842_102 : (∑ i∈Ico 0 102,selected2842 i)=190957994006 :=
  @append_credit selected2842 0 100 2 190957994006 0 (by decide) paid2842_100 chunk2842_100

theorem refund2842 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2842≤((n+1)^2-1)^4) (higher : 2843≤J) :
    (190957994006:ℝ)*1398*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1398 m :=
  @refund_from_read n A 2842 2843 J 1398 864 190957994006 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2842 2843 1398 864 prefix2842
      change (∑ i∈Ico 0 102,selected2842 i) ≤ _ at bound
      rwa [paid2842_102] at bound)

#print axioms refund2842

private def prefix2862 (i : ℕ) : ℕ := #[321, 317, 313, 309, 305, 301, 297, 293, 289, 285, 281, 277, 273, 269, 265, 261, 257, 253, 249, 245, 241, 237, 233, 229, 225, 221, 217, 213, 209, 205, 201, 197, 193, 189, 185, 181, 177, 173, 169, 165, 161, 157, 153, 149, 145, 141, 137, 133, 129, 125, 121, 117, 113, 109, 105, 101, 97, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2862 (i : ℕ) : ℕ := rowCredit 2862 2863 1398 (min 874 (prefix2862 i)) i

private theorem chunk2862_0 : ((List.range' 0 4).map selected2862).sum=31091775290 := by
  decide +kernel

private theorem paid2862_4 : (∑ i∈Ico 0 4,selected2862 i)=31091775290 :=
  @append_credit selected2862 0 0 4 0 31091775290 (by decide) (by simp only [Ico_self,sum_empty]) chunk2862_0

private theorem chunk2862_4 : ((List.range' 4 4).map selected2862).sum=27668062308 := by
  decide +kernel

private theorem paid2862_8 : (∑ i∈Ico 0 8,selected2862 i)=58759837598 :=
  @append_credit selected2862 0 4 4 31091775290 27668062308 (by decide) paid2862_4 chunk2862_4

private theorem chunk2862_8 : ((List.range' 8 4).map selected2862).sum=24490731580 := by
  decide +kernel

private theorem paid2862_12 : (∑ i∈Ico 0 12,selected2862 i)=83250569178 :=
  @append_credit selected2862 0 8 4 58759837598 24490731580 (by decide) paid2862_8 chunk2862_8

private theorem chunk2862_12 : ((List.range' 12 4).map selected2862).sum=21547646504 := by
  decide +kernel

private theorem paid2862_16 : (∑ i∈Ico 0 16,selected2862 i)=104798215682 :=
  @append_credit selected2862 0 12 4 83250569178 21547646504 (by decide) paid2862_12 chunk2862_12

private theorem chunk2862_16 : ((List.range' 16 4).map selected2862).sum=18829564412 := by
  decide +kernel

private theorem paid2862_20 : (∑ i∈Ico 0 20,selected2862 i)=123627780094 :=
  @append_credit selected2862 0 16 4 104798215682 18829564412 (by decide) paid2862_16 chunk2862_16

private theorem chunk2862_20 : ((List.range' 20 4).map selected2862).sum=16327293461 := by
  decide +kernel

private theorem paid2862_24 : (∑ i∈Ico 0 24,selected2862 i)=139955073555 :=
  @append_credit selected2862 0 20 4 123627780094 16327293461 (by decide) paid2862_20 chunk2862_20

private theorem chunk2862_24 : ((List.range' 24 4).map selected2862).sum=14031127372 := by
  decide +kernel

private theorem paid2862_28 : (∑ i∈Ico 0 28,selected2862 i)=153986200927 :=
  @append_credit selected2862 0 24 4 139955073555 14031127372 (by decide) paid2862_24 chunk2862_24

private theorem chunk2862_28 : ((List.range' 28 4).map selected2862).sum=11933485910 := by
  decide +kernel

private theorem paid2862_32 : (∑ i∈Ico 0 32,selected2862 i)=165919686837 :=
  @append_credit selected2862 0 28 4 153986200927 11933485910 (by decide) paid2862_28 chunk2862_28

private theorem chunk2862_32 : ((List.range' 32 4).map selected2862).sum=10026990664 := by
  decide +kernel

private theorem paid2862_36 : (∑ i∈Ico 0 36,selected2862 i)=175946677501 :=
  @append_credit selected2862 0 32 4 165919686837 10026990664 (by decide) paid2862_32 chunk2862_32

private theorem chunk2862_36 : ((List.range' 36 4).map selected2862).sum=8304312558 := by
  decide +kernel

private theorem paid2862_40 : (∑ i∈Ico 0 40,selected2862 i)=184250990059 :=
  @append_credit selected2862 0 36 4 175946677501 8304312558 (by decide) paid2862_36 chunk2862_36

private theorem chunk2862_40 : ((List.range' 40 4).map selected2862).sum=6759160597 := by
  decide +kernel

private theorem paid2862_44 : (∑ i∈Ico 0 44,selected2862 i)=191010150656 :=
  @append_credit selected2862 0 40 4 184250990059 6759160597 (by decide) paid2862_40 chunk2862_40

private theorem chunk2862_44 : ((List.range' 44 4).map selected2862).sum=5385803397 := by
  decide +kernel

private theorem paid2862_48 : (∑ i∈Ico 0 48,selected2862 i)=196395954053 :=
  @append_credit selected2862 0 44 4 191010150656 5385803397 (by decide) paid2862_44 chunk2862_44

private theorem chunk2862_48 : ((List.range' 48 4).map selected2862).sum=4178775430 := by
  decide +kernel

private theorem paid2862_52 : (∑ i∈Ico 0 52,selected2862 i)=200574729483 :=
  @append_credit selected2862 0 48 4 196395954053 4178775430 (by decide) paid2862_48 chunk2862_48

private theorem chunk2862_52 : ((List.range' 52 4).map selected2862).sum=3133173726 := by
  decide +kernel

private theorem paid2862_56 : (∑ i∈Ico 0 56,selected2862 i)=203707903209 :=
  @append_credit selected2862 0 52 4 200574729483 3133173726 (by decide) paid2862_52 chunk2862_52

private theorem chunk2862_56 : ((List.range' 56 4).map selected2862).sum=2244614878 := by
  decide +kernel

private theorem paid2862_60 : (∑ i∈Ico 0 60,selected2862 i)=205952518087 :=
  @append_credit selected2862 0 56 4 203707903209 2244614878 (by decide) paid2862_56 chunk2862_56

private theorem chunk2862_60 : ((List.range' 60 4).map selected2862).sum=1509065097 := by
  decide +kernel

private theorem paid2862_64 : (∑ i∈Ico 0 64,selected2862 i)=207461583184 :=
  @append_credit selected2862 0 60 4 205952518087 1509065097 (by decide) paid2862_60 chunk2862_60

private theorem chunk2862_64 : ((List.range' 64 4).map selected2862).sum=922946799 := by
  decide +kernel

private theorem paid2862_68 : (∑ i∈Ico 0 68,selected2862 i)=208384529983 :=
  @append_credit selected2862 0 64 4 207461583184 922946799 (by decide) paid2862_64 chunk2862_64

private theorem chunk2862_68 : ((List.range' 68 4).map selected2862).sum=483097464 := by
  decide +kernel

private theorem paid2862_72 : (∑ i∈Ico 0 72,selected2862 i)=208867627447 :=
  @append_credit selected2862 0 68 4 208384529983 483097464 (by decide) paid2862_68 chunk2862_68

private theorem chunk2862_72 : ((List.range' 72 4).map selected2862).sum=186771384 := by
  decide +kernel

private theorem paid2862_76 : (∑ i∈Ico 0 76,selected2862 i)=209054398831 :=
  @append_credit selected2862 0 72 4 208867627447 186771384 (by decide) paid2862_72 chunk2862_72

private theorem chunk2862_76 : ((List.range' 76 4).map selected2862).sum=31611775 := by
  decide +kernel

private theorem paid2862_80 : (∑ i∈Ico 0 80,selected2862 i)=209086010606 :=
  @append_credit selected2862 0 76 4 209054398831 31611775 (by decide) paid2862_76 chunk2862_76

private theorem chunk2862_80 : ((List.range' 80 4).map selected2862).sum=0 := by
  decide +kernel

private theorem paid2862_84 : (∑ i∈Ico 0 84,selected2862 i)=209086010606 :=
  @append_credit selected2862 0 80 4 209086010606 0 (by decide) paid2862_80 chunk2862_80

private theorem chunk2862_84 : ((List.range' 84 4).map selected2862).sum=0 := by
  decide +kernel

private theorem paid2862_88 : (∑ i∈Ico 0 88,selected2862 i)=209086010606 :=
  @append_credit selected2862 0 84 4 209086010606 0 (by decide) paid2862_84 chunk2862_84

private theorem chunk2862_88 : ((List.range' 88 4).map selected2862).sum=0 := by
  decide +kernel

private theorem paid2862_92 : (∑ i∈Ico 0 92,selected2862 i)=209086010606 :=
  @append_credit selected2862 0 88 4 209086010606 0 (by decide) paid2862_88 chunk2862_88

private theorem chunk2862_92 : ((List.range' 92 4).map selected2862).sum=0 := by
  decide +kernel

private theorem paid2862_96 : (∑ i∈Ico 0 96,selected2862 i)=209086010606 :=
  @append_credit selected2862 0 92 4 209086010606 0 (by decide) paid2862_92 chunk2862_92

private theorem chunk2862_96 : ((List.range' 96 4).map selected2862).sum=0 := by
  decide +kernel

private theorem paid2862_100 : (∑ i∈Ico 0 100,selected2862 i)=209086010606 :=
  @append_credit selected2862 0 96 4 209086010606 0 (by decide) paid2862_96 chunk2862_96

private theorem chunk2862_100 : ((List.range' 100 2).map selected2862).sum=0 := by
  decide +kernel

private theorem paid2862_102 : (∑ i∈Ico 0 102,selected2862 i)=209086010606 :=
  @append_credit selected2862 0 100 2 209086010606 0 (by decide) paid2862_100 chunk2862_100

theorem refund2862 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2862≤((n+1)^2-1)^4) (higher : 2863≤J) :
    (209086010606:ℝ)*1398*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1398 m :=
  @refund_from_read n A 2862 2863 J 1398 874 209086010606 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2862 2863 1398 874 prefix2862
      change (∑ i∈Ico 0 102,selected2862 i) ≤ _ at bound
      rwa [paid2862_102] at bound)

#print axioms refund2862

end OppermannP2.D9Terminal.H710
