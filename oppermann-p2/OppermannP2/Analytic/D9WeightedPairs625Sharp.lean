import OppermannP2.Analytic.D9UnitPairsEarly

/-! Sparse unit cofactor refunds for a weighted opening. -/

namespace OppermannP2.D9Terminal.H625Sharp

open Finset SievePointwise FineD9 UnitPairsEarly
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2501 (i : ℕ) : ℕ := #[212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4][i]?.getD 0
private def selected2501 (i : ℕ) : ℕ := rowCredit 264 2501 2502 1222 (min 212 (prefix2501 i)) i

private theorem chunk2501_0 : ((List.range' 0 4).map selected2501).sum=19989400785 := by
  decide +kernel

private theorem paid2501_4 : (∑ i∈Ico 0 4,selected2501 i)=19989400785 :=
  @UnitPairs282.append_credit selected2501 0 0 4 0 19989400785 (by decide) (by simp only [Ico_self,sum_empty]) chunk2501_0

private theorem chunk2501_4 : ((List.range' 4 4).map selected2501).sum=16805347414 := by
  decide +kernel

private theorem paid2501_8 : (∑ i∈Ico 0 8,selected2501 i)=36794748199 :=
  @UnitPairs282.append_credit selected2501 0 4 4 19989400785 16805347414 (by decide) paid2501_4 chunk2501_4

private theorem chunk2501_8 : ((List.range' 8 4).map selected2501).sum=13935129464 := by
  decide +kernel

private theorem paid2501_12 : (∑ i∈Ico 0 12,selected2501 i)=50729877663 :=
  @UnitPairs282.append_credit selected2501 0 8 4 36794748199 13935129464 (by decide) paid2501_8 chunk2501_8

private theorem chunk2501_12 : ((List.range' 12 4).map selected2501).sum=11365223691 := by
  decide +kernel

private theorem paid2501_16 : (∑ i∈Ico 0 16,selected2501 i)=62095101354 :=
  @UnitPairs282.append_credit selected2501 0 12 4 50729877663 11365223691 (by decide) paid2501_12 chunk2501_12

private theorem chunk2501_16 : ((List.range' 16 4).map selected2501).sum=9083887043 := by
  decide +kernel

private theorem paid2501_20 : (∑ i∈Ico 0 20,selected2501 i)=71178988397 :=
  @UnitPairs282.append_credit selected2501 0 16 4 62095101354 9083887043 (by decide) paid2501_16 chunk2501_16

private theorem chunk2501_20 : ((List.range' 20 4).map selected2501).sum=7079636784 := by
  decide +kernel

private theorem paid2501_24 : (∑ i∈Ico 0 24,selected2501 i)=78258625181 :=
  @UnitPairs282.append_credit selected2501 0 20 4 71178988397 7079636784 (by decide) paid2501_20 chunk2501_20

private theorem chunk2501_24 : ((List.range' 24 4).map selected2501).sum=5342452294 := by
  decide +kernel

private theorem paid2501_28 : (∑ i∈Ico 0 28,selected2501 i)=83601077475 :=
  @UnitPairs282.append_credit selected2501 0 24 4 78258625181 5342452294 (by decide) paid2501_24 chunk2501_24

private theorem chunk2501_28 : ((List.range' 28 4).map selected2501).sum=3863197166 := by
  decide +kernel

private theorem paid2501_32 : (∑ i∈Ico 0 32,selected2501 i)=87464274641 :=
  @UnitPairs282.append_credit selected2501 0 28 4 83601077475 3863197166 (by decide) paid2501_28 chunk2501_28

private theorem chunk2501_32 : ((List.range' 32 4).map selected2501).sum=2633883206 := by
  decide +kernel

private theorem paid2501_36 : (∑ i∈Ico 0 36,selected2501 i)=90098157847 :=
  @UnitPairs282.append_credit selected2501 0 32 4 87464274641 2633883206 (by decide) paid2501_32 chunk2501_32

private theorem chunk2501_36 : ((List.range' 36 4).map selected2501).sum=1647100474 := by
  decide +kernel

private theorem paid2501_40 : (∑ i∈Ico 0 40,selected2501 i)=91745258321 :=
  @UnitPairs282.append_credit selected2501 0 36 4 90098157847 1647100474 (by decide) paid2501_36 chunk2501_36

private theorem chunk2501_40 : ((List.range' 40 4).map selected2501).sum=896623018 := by
  decide +kernel

private theorem paid2501_44 : (∑ i∈Ico 0 44,selected2501 i)=92641881339 :=
  @UnitPairs282.append_credit selected2501 0 40 4 91745258321 896623018 (by decide) paid2501_40 chunk2501_40

private theorem chunk2501_44 : ((List.range' 44 4).map selected2501).sum=376937030 := by
  decide +kernel

private theorem paid2501_48 : (∑ i∈Ico 0 48,selected2501 i)=93018818369 :=
  @UnitPairs282.append_credit selected2501 0 44 4 92641881339 376937030 (by decide) paid2501_44 chunk2501_44

private theorem chunk2501_48 : ((List.range' 48 4).map selected2501).sum=83356750 := by
  decide +kernel

private theorem paid2501_52 : (∑ i∈Ico 0 52,selected2501 i)=93102175119 :=
  @UnitPairs282.append_credit selected2501 0 48 4 93018818369 83356750 (by decide) paid2501_48 chunk2501_48

private theorem chunk2501_52 : ((List.range' 52 1).map selected2501).sum=1089659 := by
  decide +kernel

private theorem paid2501_53 : (∑ i∈Ico 0 53,selected2501 i)=93103264778 :=
  @UnitPairs282.append_credit selected2501 0 52 1 93102175119 1089659 (by decide) paid2501_52 chunk2501_52

theorem refund2501 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2501≤((n+1)^2-1)^4) (higher : 2502≤J) :
    (93103264778:ℝ)*1222*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1222 m :=
  @refund_from_read n A 264 2501 2502 J 1222 53 212 93103264778 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2501 2502 1222 53 212 prefix2501
      change (∑ i∈Ico 0 53,selected2501 i) ≤ _ at bound
      rwa [paid2501_53] at bound)

#print axioms refund2501

private def prefix2508 (i : ℕ) : ℕ := #[216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4][i]?.getD 0
private def selected2508 (i : ℕ) : ℕ := rowCredit 264 2508 2509 1222 (min 216 (prefix2508 i)) i

private theorem chunk2508_0 : ((List.range' 0 4).map selected2508).sum=20719840807 := by
  decide +kernel

private theorem paid2508_4 : (∑ i∈Ico 0 4,selected2508 i)=20719840807 :=
  @UnitPairs282.append_credit selected2508 0 0 4 0 20719840807 (by decide) (by simp only [Ico_self,sum_empty]) chunk2508_0

private theorem chunk2508_4 : ((List.range' 4 4).map selected2508).sum=17474480168 := by
  decide +kernel

private theorem paid2508_8 : (∑ i∈Ico 0 8,selected2508 i)=38194320975 :=
  @UnitPairs282.append_credit selected2508 0 4 4 20719840807 17474480168 (by decide) paid2508_4 chunk2508_4

private theorem chunk2508_8 : ((List.range' 8 4).map selected2508).sum=14544265898 := by
  decide +kernel

private theorem paid2508_12 : (∑ i∈Ico 0 12,selected2508 i)=52738586873 :=
  @UnitPairs282.append_credit selected2508 0 8 4 38194320975 14544265898 (by decide) paid2508_8 chunk2508_8

private theorem chunk2508_12 : ((List.range' 12 4).map selected2508).sum=11915529582 := by
  decide +kernel

private theorem paid2508_16 : (∑ i∈Ico 0 16,selected2508 i)=64654116455 :=
  @UnitPairs282.append_credit selected2508 0 12 4 52738586873 11915529582 (by decide) paid2508_12 chunk2508_12

private theorem chunk2508_16 : ((List.range' 16 4).map selected2508).sum=9576416432 := by
  decide +kernel

private theorem paid2508_20 : (∑ i∈Ico 0 20,selected2508 i)=74230532887 :=
  @UnitPairs282.append_credit selected2508 0 16 4 64654116455 9576416432 (by decide) paid2508_16 chunk2508_16

private theorem chunk2508_20 : ((List.range' 20 4).map selected2508).sum=7515294910 := by
  decide +kernel

private theorem paid2508_24 : (∑ i∈Ico 0 24,selected2508 i)=81745827797 :=
  @UnitPairs282.append_credit selected2508 0 20 4 74230532887 7515294910 (by decide) paid2508_20 chunk2508_20

private theorem chunk2508_24 : ((List.range' 24 4).map selected2508).sum=5722013541 := by
  decide +kernel

private theorem paid2508_28 : (∑ i∈Ico 0 28,selected2508 i)=87467841338 :=
  @UnitPairs282.append_credit selected2508 0 24 4 81745827797 5722013541 (by decide) paid2508_24 chunk2508_24

private theorem chunk2508_28 : ((List.range' 28 4).map selected2508).sum=4187298352 := by
  decide +kernel

private theorem paid2508_32 : (∑ i∈Ico 0 32,selected2508 i)=91655139690 :=
  @UnitPairs282.append_credit selected2508 0 28 4 87467841338 4187298352 (by decide) paid2508_28 chunk2508_28

private theorem chunk2508_32 : ((List.range' 32 4).map selected2508).sum=2903040232 := by
  decide +kernel

private theorem paid2508_36 : (∑ i∈Ico 0 36,selected2508 i)=94558179922 :=
  @UnitPairs282.append_credit selected2508 0 32 4 91655139690 2903040232 (by decide) paid2508_32 chunk2508_32

private theorem chunk2508_36 : ((List.range' 36 4).map selected2508).sum=1861675862 := by
  decide +kernel

private theorem paid2508_40 : (∑ i∈Ico 0 40,selected2508 i)=96419855784 :=
  @UnitPairs282.append_credit selected2508 0 36 4 94558179922 1861675862 (by decide) paid2508_36 chunk2508_36

private theorem chunk2508_40 : ((List.range' 40 4).map selected2508).sum=1056850470 := by
  decide +kernel

private theorem paid2508_44 : (∑ i∈Ico 0 44,selected2508 i)=97476706254 :=
  @UnitPairs282.append_credit selected2508 0 40 4 96419855784 1056850470 (by decide) paid2508_40 chunk2508_40

private theorem chunk2508_44 : ((List.range' 44 4).map selected2508).sum=482907184 := by
  decide +kernel

private theorem paid2508_48 : (∑ i∈Ico 0 48,selected2508 i)=97959613438 :=
  @UnitPairs282.append_credit selected2508 0 44 4 97476706254 482907184 (by decide) paid2508_44 chunk2508_44

private theorem chunk2508_48 : ((List.range' 48 4).map selected2508).sum=135004496 := by
  decide +kernel

private theorem paid2508_52 : (∑ i∈Ico 0 52,selected2508 i)=98094617934 :=
  @UnitPairs282.append_credit selected2508 0 48 4 97959613438 135004496 (by decide) paid2508_48 chunk2508_48

private theorem chunk2508_52 : ((List.range' 52 2).map selected2508).sum=6570714 := by
  decide +kernel

private theorem paid2508_54 : (∑ i∈Ico 0 54,selected2508 i)=98101188648 :=
  @UnitPairs282.append_credit selected2508 0 52 2 98094617934 6570714 (by decide) paid2508_52 chunk2508_52

theorem refund2508 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2508≤((n+1)^2-1)^4) (higher : 2509≤J) :
    (98101188648:ℝ)*1222*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1222 m :=
  @refund_from_read n A 264 2508 2509 J 1222 54 216 98101188648 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2508 2509 1222 54 216 prefix2508
      change (∑ i∈Ico 0 54,selected2508 i) ≤ _ at bound
      rwa [paid2508_54] at bound)

#print axioms refund2508

private def prefix2512 (i : ℕ) : ℕ := #[218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 14, 10, 6, 2][i]?.getD 0
private def selected2512 (i : ℕ) : ℕ := rowCredit 264 2512 2513 1222 (min 218 (prefix2512 i)) i

private theorem chunk2512_0 : ((List.range' 0 4).map selected2512).sum=21104453657 := by
  decide +kernel

private theorem paid2512_4 : (∑ i∈Ico 0 4,selected2512 i)=21104453657 :=
  @UnitPairs282.append_credit selected2512 0 0 4 0 21104453657 (by decide) (by simp only [Ico_self,sum_empty]) chunk2512_0

private theorem chunk2512_4 : ((List.range' 4 4).map selected2512).sum=17826158022 := by
  decide +kernel

private theorem paid2512_8 : (∑ i∈Ico 0 8,selected2512 i)=38930611679 :=
  @UnitPairs282.append_credit selected2512 0 4 4 21104453657 17826158022 (by decide) paid2512_4 chunk2512_4

private theorem chunk2512_8 : ((List.range' 8 4).map selected2512).sum=14863880345 := by
  decide +kernel

private theorem paid2512_12 : (∑ i∈Ico 0 12,selected2512 i)=53794492024 :=
  @UnitPairs282.append_credit selected2512 0 8 4 38930611679 14863880345 (by decide) paid2512_8 chunk2512_8

private theorem chunk2512_12 : ((List.range' 12 4).map selected2512).sum=12203872406 := by
  decide +kernel

private theorem paid2512_16 : (∑ i∈Ico 0 16,selected2512 i)=65998364430 :=
  @UnitPairs282.append_credit selected2512 0 12 4 53794492024 12203872406 (by decide) paid2512_12 chunk2512_12

private theorem chunk2512_16 : ((List.range' 16 4).map selected2512).sum=9834217820 := by
  decide +kernel

private theorem paid2512_20 : (∑ i∈Ico 0 20,selected2512 i)=75832582250 :=
  @UnitPairs282.append_credit selected2512 0 16 4 65998364430 9834217820 (by decide) paid2512_16 chunk2512_16

private theorem chunk2512_20 : ((List.range' 20 4).map selected2512).sum=7743204771 := by
  decide +kernel

private theorem paid2512_24 : (∑ i∈Ico 0 24,selected2512 i)=83575787021 :=
  @UnitPairs282.append_credit selected2512 0 20 4 75832582250 7743204771 (by decide) paid2512_20 chunk2512_20

private theorem chunk2512_24 : ((List.range' 24 4).map selected2512).sum=5920611578 := by
  decide +kernel

private theorem paid2512_28 : (∑ i∈Ico 0 28,selected2512 i)=89496398599 :=
  @UnitPairs282.append_credit selected2512 0 24 4 83575787021 5920611578 (by decide) paid2512_24 chunk2512_24

private theorem chunk2512_28 : ((List.range' 28 4).map selected2512).sum=4357091429 := by
  decide +kernel

private theorem paid2512_32 : (∑ i∈Ico 0 32,selected2512 i)=93853490028 :=
  @UnitPairs282.append_credit selected2512 0 28 4 89496398599 4357091429 (by decide) paid2512_28 chunk2512_28

private theorem chunk2512_32 : ((List.range' 32 4).map selected2512).sum=3044471688 := by
  decide +kernel

private theorem paid2512_36 : (∑ i∈Ico 0 36,selected2512 i)=96897961716 :=
  @UnitPairs282.append_credit selected2512 0 32 4 93853490028 3044471688 (by decide) paid2512_32 chunk2512_32

private theorem chunk2512_36 : ((List.range' 36 4).map selected2512).sum=1975109242 := by
  decide +kernel

private theorem paid2512_40 : (∑ i∈Ico 0 40,selected2512 i)=98873070958 :=
  @UnitPairs282.append_credit selected2512 0 36 4 96897961716 1975109242 (by decide) paid2512_36 chunk2512_36

private theorem chunk2512_40 : ((List.range' 40 4).map selected2512).sum=1142583295 := by
  decide +kernel

private theorem paid2512_44 : (∑ i∈Ico 0 44,selected2512 i)=100015654253 :=
  @UnitPairs282.append_credit selected2512 0 40 4 98873070958 1142583295 (by decide) paid2512_40 chunk2512_40

private theorem chunk2512_44 : ((List.range' 44 4).map selected2512).sum=541164243 := by
  decide +kernel

private theorem paid2512_48 : (∑ i∈Ico 0 48,selected2512 i)=100556818496 :=
  @UnitPairs282.append_credit selected2512 0 44 4 100015654253 541164243 (by decide) paid2512_44 chunk2512_44

private theorem chunk2512_48 : ((List.range' 48 4).map selected2512).sum=165931952 := by
  decide +kernel

private theorem paid2512_52 : (∑ i∈Ico 0 52,selected2512 i)=100722750448 :=
  @UnitPairs282.append_credit selected2512 0 48 4 100556818496 165931952 (by decide) paid2512_48 chunk2512_48

private theorem chunk2512_52 : ((List.range' 52 3).map selected2512).sum=11966614 := by
  decide +kernel

private theorem paid2512_55 : (∑ i∈Ico 0 55,selected2512 i)=100734717062 :=
  @UnitPairs282.append_credit selected2512 0 52 3 100722750448 11966614 (by decide) paid2512_52 chunk2512_52

theorem refund2512 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2512≤((n+1)^2-1)^4) (higher : 2513≤J) :
    (100734717062:ℝ)*1222*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1222 m :=
  @refund_from_read n A 264 2512 2513 J 1222 55 218 100734717062 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2512 2513 1222 55 218 prefix2512
      change (∑ i∈Ico 0 55,selected2512 i) ≤ _ at bound
      rwa [paid2512_55] at bound)

#print axioms refund2512

private def prefix2514 (i : ℕ) : ℕ := #[219, 215, 211, 207, 203, 199, 195, 191, 187, 183, 179, 175, 171, 167, 163, 159, 155, 151, 147, 143, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3][i]?.getD 0
private def selected2514 (i : ℕ) : ℕ := rowCredit 264 2514 2515 1222 (min 219 (prefix2514 i)) i

private theorem chunk2514_0 : ((List.range' 0 4).map selected2514).sum=21297919333 := by
  decide +kernel

private theorem paid2514_4 : (∑ i∈Ico 0 4,selected2514 i)=21297919333 :=
  @UnitPairs282.append_credit selected2514 0 0 4 0 21297919333 (by decide) (by simp only [Ico_self,sum_empty]) chunk2514_0

private theorem chunk2514_4 : ((List.range' 4 4).map selected2514).sum=18003160459 := by
  decide +kernel

private theorem paid2514_8 : (∑ i∈Ico 0 8,selected2514 i)=39301079792 :=
  @UnitPairs282.append_credit selected2514 0 4 4 21297919333 18003160459 (by decide) paid2514_4 chunk2514_4

private theorem chunk2514_8 : ((List.range' 8 4).map selected2514).sum=15024855610 := by
  decide +kernel

private theorem paid2514_12 : (∑ i∈Ico 0 12,selected2514 i)=54325935402 :=
  @UnitPairs282.append_credit selected2514 0 8 4 39301079792 15024855610 (by decide) paid2514_8 chunk2514_8

private theorem chunk2514_12 : ((List.range' 12 4).map selected2514).sum=12349216732 := by
  decide +kernel

private theorem paid2514_16 : (∑ i∈Ico 0 16,selected2514 i)=66675152134 :=
  @UnitPairs282.append_credit selected2514 0 12 4 54325935402 12349216732 (by decide) paid2514_12 chunk2514_12

private theorem chunk2514_16 : ((List.range' 16 4).map selected2514).sum=9964296814 := by
  decide +kernel

private theorem paid2514_20 : (∑ i∈Ico 0 20,selected2514 i)=76639448948 :=
  @UnitPairs282.append_credit selected2514 0 16 4 66675152134 9964296814 (by decide) paid2514_16 chunk2514_16

private theorem chunk2514_20 : ((List.range' 20 4).map selected2514).sum=7858343981 := by
  decide +kernel

private theorem paid2514_24 : (∑ i∈Ico 0 24,selected2514 i)=84497792929 :=
  @UnitPairs282.append_credit selected2514 0 20 4 76639448948 7858343981 (by decide) paid2514_20 chunk2514_20

private theorem chunk2514_24 : ((List.range' 24 4).map selected2514).sum=6021101601 := by
  decide +kernel

private theorem paid2514_28 : (∑ i∈Ico 0 28,selected2514 i)=90518894530 :=
  @UnitPairs282.append_credit selected2514 0 24 4 84497792929 6021101601 (by decide) paid2514_24 chunk2514_24

private theorem chunk2514_28 : ((List.range' 28 4).map selected2514).sum=4443186491 := by
  decide +kernel

private theorem paid2514_32 : (∑ i∈Ico 0 32,selected2514 i)=94962081021 :=
  @UnitPairs282.append_credit selected2514 0 28 4 90518894530 4443186491 (by decide) paid2514_28 chunk2514_28

private theorem chunk2514_32 : ((List.range' 32 4).map selected2514).sum=3116394460 := by
  decide +kernel

private theorem paid2514_36 : (∑ i∈Ico 0 36,selected2514 i)=98078475481 :=
  @UnitPairs282.append_credit selected2514 0 32 4 94962081021 3116394460 (by decide) paid2514_32 chunk2514_32

private theorem chunk2514_36 : ((List.range' 36 4).map selected2514).sum=2033042676 := by
  decide +kernel

private theorem paid2514_40 : (∑ i∈Ico 0 40,selected2514 i)=100111518157 :=
  @UnitPairs282.append_credit selected2514 0 36 4 98078475481 2033042676 (by decide) paid2514_36 chunk2514_36

private theorem chunk2514_40 : ((List.range' 40 4).map selected2514).sum=1186677462 := by
  decide +kernel

private theorem paid2514_44 : (∑ i∈Ico 0 44,selected2514 i)=101298195619 :=
  @UnitPairs282.append_credit selected2514 0 40 4 100111518157 1186677462 (by decide) paid2514_40 chunk2514_40

private theorem chunk2514_44 : ((List.range' 44 4).map selected2514).sum=571533158 := by
  decide +kernel

private theorem paid2514_48 : (∑ i∈Ico 0 48,selected2514 i)=101869728777 :=
  @UnitPairs282.append_credit selected2514 0 44 4 101298195619 571533158 (by decide) paid2514_44 chunk2514_44

private theorem chunk2514_48 : ((List.range' 48 4).map selected2514).sum=182650445 := by
  decide +kernel

private theorem paid2514_52 : (∑ i∈Ico 0 52,selected2514 i)=102052379222 :=
  @UnitPairs282.append_credit selected2514 0 48 4 101869728777 182650445 (by decide) paid2514_48 chunk2514_48

private theorem chunk2514_52 : ((List.range' 52 3).map selected2514).sum=15571395 := by
  decide +kernel

private theorem paid2514_55 : (∑ i∈Ico 0 55,selected2514 i)=102067950617 :=
  @UnitPairs282.append_credit selected2514 0 52 3 102052379222 15571395 (by decide) paid2514_52 chunk2514_52

theorem refund2514 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2514≤((n+1)^2-1)^4) (higher : 2515≤J) :
    (102067950617:ℝ)*1222*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1222 m :=
  @refund_from_read n A 264 2514 2515 J 1222 55 219 102067950617 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2514 2515 1222 55 219 prefix2514
      change (∑ i∈Ico 0 55,selected2514 i) ≤ _ at bound
      rwa [paid2514_55] at bound)

#print axioms refund2514

end OppermannP2.D9Terminal.H625Sharp
