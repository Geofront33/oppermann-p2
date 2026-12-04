import OppermannP2.Analytic.D9UnitPairsEarly

/-! Sparse unit cofactor refunds for a weighted opening. -/

namespace OppermannP2.D9Terminal.H612Sharp

open Finset SievePointwise FineD9 UnitPairsEarly
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2448 (i : ℕ) : ℕ := #[218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 14, 10, 6, 2][i]?.getD 0
private def selected2448 (i : ℕ) : ℕ := rowCredit 256 2448 2449 1197 (min 218 (prefix2448 i)) i

private theorem chunk2448_0 : ((List.range' 0 4).map selected2448).sum=22419368444 := by
  decide +kernel

private theorem paid2448_4 : (∑ i∈Ico 0 4,selected2448 i)=22419368444 :=
  @UnitPairs282.append_credit selected2448 0 0 4 0 22419368444 (by decide) (by simp only [Ico_self,sum_empty]) chunk2448_0

private theorem chunk2448_4 : ((List.range' 4 4).map selected2448).sum=18927925628 := by
  decide +kernel

private theorem paid2448_8 : (∑ i∈Ico 0 8,selected2448 i)=41347294072 :=
  @UnitPairs282.append_credit selected2448 0 4 4 22419368444 18927925628 (by decide) paid2448_4 chunk2448_4

private theorem chunk2448_8 : ((List.range' 8 4).map selected2448).sum=15775460912 := by
  decide +kernel

private theorem paid2448_12 : (∑ i∈Ico 0 12,selected2448 i)=57122754984 :=
  @UnitPairs282.append_credit selected2448 0 8 4 41347294072 15775460912 (by decide) paid2448_8 chunk2448_8

private theorem chunk2448_12 : ((List.range' 12 4).map selected2448).sum=12947602229 := by
  decide +kernel

private theorem paid2448_16 : (∑ i∈Ico 0 16,selected2448 i)=70070357213 :=
  @UnitPairs282.append_credit selected2448 0 12 4 57122754984 12947602229 (by decide) paid2448_12 chunk2448_12

private theorem chunk2448_16 : ((List.range' 16 4).map selected2448).sum=10429876365 := by
  decide +kernel

private theorem paid2448_20 : (∑ i∈Ico 0 20,selected2448 i)=80500233578 :=
  @UnitPairs282.append_credit selected2448 0 16 4 70070357213 10429876365 (by decide) paid2448_16 chunk2448_16

private theorem chunk2448_20 : ((List.range' 20 4).map selected2448).sum=8209610607 := by
  decide +kernel

private theorem paid2448_24 : (∑ i∈Ico 0 24,selected2448 i)=88709844185 :=
  @UnitPairs282.append_credit selected2448 0 20 4 80500233578 8209610607 (by decide) paid2448_20 chunk2448_20

private theorem chunk2448_24 : ((List.range' 24 4).map selected2448).sum=6275737154 := by
  decide +kernel

private theorem paid2448_28 : (∑ i∈Ico 0 28,selected2448 i)=94985581339 :=
  @UnitPairs282.append_credit selected2448 0 24 4 88709844185 6275737154 (by decide) paid2448_24 chunk2448_24

private theorem chunk2448_28 : ((List.range' 28 4).map selected2448).sum=4617680339 := by
  decide +kernel

private theorem paid2448_32 : (∑ i∈Ico 0 32,selected2448 i)=99603261678 :=
  @UnitPairs282.append_credit selected2448 0 28 4 94985581339 4617680339 (by decide) paid2448_28 chunk2448_28

private theorem chunk2448_32 : ((List.range' 32 4).map selected2448).sum=3226241169 := by
  decide +kernel

private theorem paid2448_36 : (∑ i∈Ico 0 36,selected2448 i)=102829502847 :=
  @UnitPairs282.append_credit selected2448 0 32 4 99603261678 3226241169 (by decide) paid2448_32 chunk2448_32

private theorem chunk2448_36 : ((List.range' 36 4).map selected2448).sum=2093161743 := by
  decide +kernel

private theorem paid2448_40 : (∑ i∈Ico 0 40,selected2448 i)=104922664590 :=
  @UnitPairs282.append_credit selected2448 0 36 4 102829502847 2093161743 (by decide) paid2448_36 chunk2448_36

private theorem chunk2448_40 : ((List.range' 40 4).map selected2448).sum=1211263765 := by
  decide +kernel

private theorem paid2448_44 : (∑ i∈Ico 0 44,selected2448 i)=106133928355 :=
  @UnitPairs282.append_credit selected2448 0 40 4 104922664590 1211263765 (by decide) paid2448_40 chunk2448_40

private theorem chunk2448_44 : ((List.range' 44 4).map selected2448).sum=574145834 := by
  decide +kernel

private theorem paid2448_48 : (∑ i∈Ico 0 48,selected2448 i)=106708074189 :=
  @UnitPairs282.append_credit selected2448 0 44 4 106133928355 574145834 (by decide) paid2448_44 chunk2448_44

private theorem chunk2448_48 : ((List.range' 48 4).map selected2448).sum=176481066 := by
  decide +kernel

private theorem paid2448_52 : (∑ i∈Ico 0 52,selected2448 i)=106884555255 :=
  @UnitPairs282.append_credit selected2448 0 48 4 106708074189 176481066 (by decide) paid2448_48 chunk2448_48

private theorem chunk2448_52 : ((List.range' 52 3).map selected2448).sum=12873910 := by
  decide +kernel

private theorem paid2448_55 : (∑ i∈Ico 0 55,selected2448 i)=106897429165 :=
  @UnitPairs282.append_credit selected2448 0 52 3 106884555255 12873910 (by decide) paid2448_52 chunk2448_52

theorem refund2448 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2448≤((n+1)^2-1)^4) (higher : 2449≤J) :
    (106897429165:ℝ)*1197*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1197 m :=
  @refund_from_read n A 256 2448 2449 J 1197 55 218 106897429165 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2448 2449 1197 55 218 prefix2448
      change (∑ i∈Ico 0 55,selected2448 i) ≤ _ at bound
      rwa [paid2448_55] at bound)

#print axioms refund2448

private def prefix2450 (i : ℕ) : ℕ := #[219, 215, 211, 207, 203, 199, 195, 191, 187, 183, 179, 175, 171, 167, 163, 159, 155, 151, 147, 143, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3][i]?.getD 0
private def selected2450 (i : ℕ) : ℕ := rowCredit 256 2450 2451 1197 (min 219 (prefix2450 i)) i

private theorem chunk2450_0 : ((List.range' 0 4).map selected2450).sum=22625324854 := by
  decide +kernel

private theorem paid2450_4 : (∑ i∈Ico 0 4,selected2450 i)=22625324854 :=
  @UnitPairs282.append_credit selected2450 0 0 4 0 22625324854 (by decide) (by simp only [Ico_self,sum_empty]) chunk2450_0

private theorem chunk2450_4 : ((List.range' 4 4).map selected2450).sum=19116221921 := by
  decide +kernel

private theorem paid2450_8 : (∑ i∈Ico 0 8,selected2450 i)=41741546775 :=
  @UnitPairs282.append_credit selected2450 0 4 4 22625324854 19116221921 (by decide) paid2450_4 chunk2450_4

private theorem chunk2450_8 : ((List.range' 8 4).map selected2450).sum=15946588333 := by
  decide +kernel

private theorem paid2450_12 : (∑ i∈Ico 0 12,selected2450 i)=57688135108 :=
  @UnitPairs282.append_credit selected2450 0 8 4 41741546775 15946588333 (by decide) paid2450_8 chunk2450_8

private theorem chunk2450_12 : ((List.range' 12 4).map selected2450).sum=13102018353 := by
  decide +kernel

private theorem paid2450_16 : (∑ i∈Ico 0 16,selected2450 i)=70790153461 :=
  @UnitPairs282.append_credit selected2450 0 12 4 57688135108 13102018353 (by decide) paid2450_12 chunk2450_12

private theorem chunk2450_16 : ((List.range' 16 4).map selected2450).sum=10567991445 := by
  decide +kernel

private theorem paid2450_20 : (∑ i∈Ico 0 20,selected2450 i)=81358144906 :=
  @UnitPairs282.append_credit selected2450 0 16 4 70790153461 10567991445 (by decide) paid2450_16 chunk2450_16

private theorem chunk2450_20 : ((List.range' 20 4).map selected2450).sum=8331792806 := by
  decide +kernel

private theorem paid2450_24 : (∑ i∈Ico 0 24,selected2450 i)=89689937712 :=
  @UnitPairs282.append_credit selected2450 0 20 4 81358144906 8331792806 (by decide) paid2450_20 chunk2450_20

private theorem chunk2450_24 : ((List.range' 24 4).map selected2450).sum=6382320240 := by
  decide +kernel

private theorem paid2450_28 : (∑ i∈Ico 0 28,selected2450 i)=96072257952 :=
  @UnitPairs282.append_credit selected2450 0 24 4 89689937712 6382320240 (by decide) paid2450_24 chunk2450_24

private theorem chunk2450_28 : ((List.range' 28 4).map selected2450).sum=4708955377 := by
  decide +kernel

private theorem paid2450_32 : (∑ i∈Ico 0 32,selected2450 i)=100781213329 :=
  @UnitPairs282.append_credit selected2450 0 28 4 96072257952 4708955377 (by decide) paid2450_28 chunk2450_28

private theorem chunk2450_32 : ((List.range' 32 4).map selected2450).sum=3302460647 := by
  decide +kernel

private theorem paid2450_36 : (∑ i∈Ico 0 36,selected2450 i)=104083673976 :=
  @UnitPairs282.append_credit selected2450 0 32 4 100781213329 3302460647 (by decide) paid2450_32 chunk2450_32

private theorem chunk2450_36 : ((List.range' 36 4).map selected2450).sum=2154538151 := by
  decide +kernel

private theorem paid2450_40 : (∑ i∈Ico 0 40,selected2450 i)=106238212127 :=
  @UnitPairs282.append_credit selected2450 0 36 4 104083673976 2154538151 (by decide) paid2450_36 chunk2450_36

private theorem chunk2450_40 : ((List.range' 40 4).map selected2450).sum=1257972490 := by
  decide +kernel

private theorem paid2450_44 : (∑ i∈Ico 0 44,selected2450 i)=107496184617 :=
  @UnitPairs282.append_credit selected2450 0 40 4 106238212127 1257972490 (by decide) paid2450_40 chunk2450_40

private theorem chunk2450_44 : ((List.range' 44 4).map selected2450).sum=606318871 := by
  decide +kernel

private theorem paid2450_48 : (∑ i∈Ico 0 48,selected2450 i)=108102503488 :=
  @UnitPairs282.append_credit selected2450 0 44 4 107496184617 606318871 (by decide) paid2450_44 chunk2450_44

private theorem chunk2450_48 : ((List.range' 48 4).map selected2450).sum=194211181 := by
  decide +kernel

private theorem paid2450_52 : (∑ i∈Ico 0 52,selected2450 i)=108296714669 :=
  @UnitPairs282.append_credit selected2450 0 48 4 108102503488 194211181 (by decide) paid2450_48 chunk2450_48

private theorem chunk2450_52 : ((List.range' 52 3).map selected2450).sum=16724978 := by
  decide +kernel

private theorem paid2450_55 : (∑ i∈Ico 0 55,selected2450 i)=108313439647 :=
  @UnitPairs282.append_credit selected2450 0 52 3 108296714669 16724978 (by decide) paid2450_52 chunk2450_52

theorem refund2450 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2450≤((n+1)^2-1)^4) (higher : 2451≤J) :
    (108313439647:ℝ)*1197*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1197 m :=
  @refund_from_read n A 256 2450 2451 J 1197 55 219 108313439647 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2450 2451 1197 55 219 prefix2450
      change (∑ i∈Ico 0 55,selected2450 i) ≤ _ at bound
      rwa [paid2450_55] at bound)

#print axioms refund2450

private def prefix2452 (i : ℕ) : ℕ := #[220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4][i]?.getD 0
private def selected2452 (i : ℕ) : ℕ := rowCredit 256 2452 2453 1197 (min 220 (prefix2452 i)) i

private theorem chunk2452_0 : ((List.range' 0 4).map selected2452).sum=22832102245 := by
  decide +kernel

private theorem paid2452_4 : (∑ i∈Ico 0 4,selected2452 i)=22832102245 :=
  @UnitPairs282.append_credit selected2452 0 0 4 0 22832102245 (by decide) (by simp only [Ico_self,sum_empty]) chunk2452_0

private theorem chunk2452_4 : ((List.range' 4 4).map selected2452).sum=19305341855 := by
  decide +kernel

private theorem paid2452_8 : (∑ i∈Ico 0 8,selected2452 i)=42137444100 :=
  @UnitPairs282.append_credit selected2452 0 4 4 22832102245 19305341855 (by decide) paid2452_4 chunk2452_4

private theorem chunk2452_8 : ((List.range' 8 4).map selected2452).sum=16118542225 := by
  decide +kernel

private theorem paid2452_12 : (∑ i∈Ico 0 12,selected2452 i)=58255986325 :=
  @UnitPairs282.append_credit selected2452 0 8 4 42137444100 16118542225 (by decide) paid2452_8 chunk2452_8

private theorem chunk2452_12 : ((List.range' 12 4).map selected2452).sum=13257264024 := by
  decide +kernel

private theorem paid2452_16 : (∑ i∈Ico 0 16,selected2452 i)=71513250349 :=
  @UnitPairs282.append_credit selected2452 0 12 4 58255986325 13257264024 (by decide) paid2452_12 chunk2452_12

private theorem chunk2452_16 : ((List.range' 16 4).map selected2452).sum=10706939388 := by
  decide +kernel

private theorem paid2452_20 : (∑ i∈Ico 0 20,selected2452 i)=82220189737 :=
  @UnitPairs282.append_credit selected2452 0 16 4 71513250349 10706939388 (by decide) paid2452_16 chunk2452_16

private theorem chunk2452_20 : ((List.range' 20 4).map selected2452).sum=8454811678 := by
  decide +kernel

private theorem paid2452_24 : (∑ i∈Ico 0 24,selected2452 i)=90675001415 :=
  @UnitPairs282.append_credit selected2452 0 20 4 82220189737 8454811678 (by decide) paid2452_20 chunk2452_20

private theorem chunk2452_24 : ((List.range' 24 4).map selected2452).sum=6489744255 := by
  decide +kernel

private theorem paid2452_28 : (∑ i∈Ico 0 28,selected2452 i)=97164745670 :=
  @UnitPairs282.append_credit selected2452 0 24 4 90675001415 6489744255 (by decide) paid2452_24 chunk2452_24

private theorem chunk2452_28 : ((List.range' 28 4).map selected2452).sum=4801076153 := by
  decide +kernel

private theorem paid2452_32 : (∑ i∈Ico 0 32,selected2452 i)=101965821823 :=
  @UnitPairs282.append_credit selected2452 0 28 4 97164745670 4801076153 (by decide) paid2452_28 chunk2452_28

private theorem chunk2452_32 : ((List.range' 32 4).map selected2452).sum=3379531347 := by
  decide +kernel

private theorem paid2452_36 : (∑ i∈Ico 0 36,selected2452 i)=105345353170 :=
  @UnitPairs282.append_credit selected2452 0 32 4 101965821823 3379531347 (by decide) paid2452_32 chunk2452_32

private theorem chunk2452_36 : ((List.range' 36 4).map selected2452).sum=2216772078 := by
  decide +kernel

private theorem paid2452_40 : (∑ i∈Ico 0 40,selected2452 i)=107562125248 :=
  @UnitPairs282.append_credit selected2452 0 36 4 105345353170 2216772078 (by decide) paid2452_36 chunk2452_36

private theorem chunk2452_40 : ((List.range' 40 4).map selected2452).sum=1305545985 := by
  decide +kernel

private theorem paid2452_44 : (∑ i∈Ico 0 44,selected2452 i)=108867671233 :=
  @UnitPairs282.append_credit selected2452 0 40 4 107562125248 1305545985 (by decide) paid2452_40 chunk2452_40

private theorem chunk2452_44 : ((List.range' 44 4).map selected2452).sum=639364986 := by
  decide +kernel

private theorem paid2452_48 : (∑ i∈Ico 0 48,selected2452 i)=109507036219 :=
  @UnitPairs282.append_credit selected2452 0 44 4 108867671233 639364986 (by decide) paid2452_44 chunk2452_44

private theorem chunk2452_48 : ((List.range' 48 4).map selected2452).sum=212823934 := by
  decide +kernel

private theorem paid2452_52 : (∑ i∈Ico 0 52,selected2452 i)=109719860153 :=
  @UnitPairs282.append_credit selected2452 0 48 4 109507036219 212823934 (by decide) paid2452_48 chunk2452_48

private theorem chunk2452_52 : ((List.range' 52 3).map selected2452).sum=21245164 := by
  decide +kernel

private theorem paid2452_55 : (∑ i∈Ico 0 55,selected2452 i)=109741105317 :=
  @UnitPairs282.append_credit selected2452 0 52 3 109719860153 21245164 (by decide) paid2452_52 chunk2452_52

theorem refund2452 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2452≤((n+1)^2-1)^4) (higher : 2453≤J) :
    (109741105317:ℝ)*1197*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1197 m :=
  @refund_from_read n A 256 2452 2453 J 1197 55 220 109741105317 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2452 2453 1197 55 220 prefix2452
      change (∑ i∈Ico 0 55,selected2452 i) ≤ _ at bound
      rwa [paid2452_55] at bound)

#print axioms refund2452

private def prefix2454 (i : ℕ) : ℕ := #[221, 217, 213, 209, 205, 201, 197, 193, 189, 185, 181, 177, 173, 169, 165, 161, 157, 153, 149, 145, 141, 137, 133, 129, 125, 121, 117, 113, 109, 105, 101, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1][i]?.getD 0
private def selected2454 (i : ℕ) : ℕ := rowCredit 256 2454 2455 1197 (min 221 (prefix2454 i)) i

private theorem chunk2454_0 : ((List.range' 0 4).map selected2454).sum=23039698644 := by
  decide +kernel

private theorem paid2454_4 : (∑ i∈Ico 0 4,selected2454 i)=23039698644 :=
  @UnitPairs282.append_credit selected2454 0 0 4 0 23039698644 (by decide) (by simp only [Ico_self,sum_empty]) chunk2454_0

private theorem chunk2454_4 : ((List.range' 4 4).map selected2454).sum=19495283477 := by
  decide +kernel

private theorem paid2454_8 : (∑ i∈Ico 0 8,selected2454 i)=42534982121 :=
  @UnitPairs282.append_credit selected2454 0 4 4 23039698644 19495283477 (by decide) paid2454_4 chunk2454_4

private theorem chunk2454_8 : ((List.range' 8 4).map selected2454).sum=16291320697 := by
  decide +kernel

private theorem paid2454_12 : (∑ i∈Ico 0 12,selected2454 i)=58826302818 :=
  @UnitPairs282.append_credit selected2454 0 8 4 42534982121 16291320697 (by decide) paid2454_8 chunk2454_8

private theorem chunk2454_12 : ((List.range' 12 4).map selected2454).sum=13413337373 := by
  decide +kernel

private theorem paid2454_16 : (∑ i∈Ico 0 16,selected2454 i)=72239640191 :=
  @UnitPairs282.append_credit selected2454 0 12 4 58826302818 13413337373 (by decide) paid2454_12 chunk2454_12

private theorem chunk2454_16 : ((List.range' 16 4).map selected2454).sum=10846718497 := by
  decide +kernel

private theorem paid2454_20 : (∑ i∈Ico 0 20,selected2454 i)=83086358688 :=
  @UnitPairs282.append_credit selected2454 0 16 4 72239640191 10846718497 (by decide) paid2454_16 chunk2454_16

private theorem chunk2454_20 : ((List.range' 20 4).map selected2454).sum=8578665460 := by
  decide +kernel

private theorem paid2454_24 : (∑ i∈Ico 0 24,selected2454 i)=91665024148 :=
  @UnitPairs282.append_credit selected2454 0 20 4 83086358688 8578665460 (by decide) paid2454_20 chunk2454_20

private theorem chunk2454_24 : ((List.range' 24 4).map selected2454).sum=6598007484 := by
  decide +kernel

private theorem paid2454_28 : (∑ i∈Ico 0 28,selected2454 i)=98263031632 :=
  @UnitPairs282.append_credit selected2454 0 24 4 91665024148 6598007484 (by decide) paid2454_24 chunk2454_24

private theorem chunk2454_28 : ((List.range' 28 4).map selected2454).sum=4894041014 := by
  decide +kernel

private theorem paid2454_32 : (∑ i∈Ico 0 32,selected2454 i)=103157072646 :=
  @UnitPairs282.append_credit selected2454 0 28 4 98263031632 4894041014 (by decide) paid2454_28 chunk2454_28

private theorem chunk2454_32 : ((List.range' 32 4).map selected2454).sum=3457451690 := by
  decide +kernel

private theorem paid2454_36 : (∑ i∈Ico 0 36,selected2454 i)=106614524336 :=
  @UnitPairs282.append_credit selected2454 0 32 4 103157072646 3457451690 (by decide) paid2454_32 chunk2454_32

private theorem chunk2454_36 : ((List.range' 36 4).map selected2454).sum=2279861962 := by
  decide +kernel

private theorem paid2454_40 : (∑ i∈Ico 0 40,selected2454 i)=108894386298 :=
  @UnitPairs282.append_credit selected2454 0 36 4 106614524336 2279861962 (by decide) paid2454_36 chunk2454_36

private theorem chunk2454_40 : ((List.range' 40 4).map selected2454).sum=1353982707 := by
  decide +kernel

private theorem paid2454_44 : (∑ i∈Ico 0 44,selected2454 i)=110248369005 :=
  @UnitPairs282.append_credit selected2454 0 40 4 108894386298 1353982707 (by decide) paid2454_40 chunk2454_40

private theorem chunk2454_44 : ((List.range' 44 4).map selected2454).sum=673282671 := by
  decide +kernel

private theorem paid2454_48 : (∑ i∈Ico 0 48,selected2454 i)=110921651676 :=
  @UnitPairs282.append_credit selected2454 0 44 4 110248369005 673282671 (by decide) paid2454_44 chunk2454_44

private theorem chunk2454_48 : ((List.range' 48 4).map selected2454).sum=232317840 := by
  decide +kernel

private theorem paid2454_52 : (∑ i∈Ico 0 52,selected2454 i)=111153969516 :=
  @UnitPairs282.append_credit selected2454 0 48 4 110921651676 232317840 (by decide) paid2454_48 chunk2454_48

private theorem chunk2454_52 : ((List.range' 52 4).map selected2454).sum=26456632 := by
  decide +kernel

private theorem paid2454_56 : (∑ i∈Ico 0 56,selected2454 i)=111180426148 :=
  @UnitPairs282.append_credit selected2454 0 52 4 111153969516 26456632 (by decide) paid2454_52 chunk2454_52

theorem refund2454 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2454≤((n+1)^2-1)^4) (higher : 2455≤J) :
    (111180426148:ℝ)*1197*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1197 m :=
  @refund_from_read n A 256 2454 2455 J 1197 56 221 111180426148 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2454 2455 1197 56 221 prefix2454
      change (∑ i∈Ico 0 56,selected2454 i) ≤ _ at bound
      rwa [paid2454_56] at bound)

#print axioms refund2454

private def prefix2456 (i : ℕ) : ℕ := #[222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 14, 10, 6, 2][i]?.getD 0
private def selected2456 (i : ℕ) : ℕ := rowCredit 256 2456 2457 1197 (min 222 (prefix2456 i)) i

private theorem chunk2456_0 : ((List.range' 0 4).map selected2456).sum=23248112035 := by
  decide +kernel

private theorem paid2456_4 : (∑ i∈Ico 0 4,selected2456 i)=23248112035 :=
  @UnitPairs282.append_credit selected2456 0 0 4 0 23248112035 (by decide) (by simp only [Ico_self,sum_empty]) chunk2456_0

private theorem chunk2456_4 : ((List.range' 4 4).map selected2456).sum=19686044878 := by
  decide +kernel

private theorem paid2456_8 : (∑ i∈Ico 0 8,selected2456 i)=42934156913 :=
  @UnitPairs282.append_credit selected2456 0 4 4 23248112035 19686044878 (by decide) paid2456_4 chunk2456_4

private theorem chunk2456_8 : ((List.range' 8 4).map selected2456).sum=16464921825 := by
  decide +kernel

private theorem paid2456_12 : (∑ i∈Ico 0 12,selected2456 i)=59399078738 :=
  @UnitPairs282.append_credit selected2456 0 8 4 42934156913 16464921825 (by decide) paid2456_8 chunk2456_8

private theorem chunk2456_12 : ((List.range' 12 4).map selected2456).sum=13570236574 := by
  decide +kernel

private theorem paid2456_16 : (∑ i∈Ico 0 16,selected2456 i)=72969315312 :=
  @UnitPairs282.append_credit selected2456 0 12 4 59399078738 13570236574 (by decide) paid2456_12 chunk2456_12

private theorem chunk2456_16 : ((List.range' 16 4).map selected2456).sum=10987326924 := by
  decide +kernel

private theorem paid2456_20 : (∑ i∈Ico 0 20,selected2456 i)=83956642236 :=
  @UnitPairs282.append_credit selected2456 0 16 4 72969315312 10987326924 (by decide) paid2456_16 chunk2456_16

private theorem chunk2456_20 : ((List.range' 20 4).map selected2456).sum=8703352440 := by
  decide +kernel

private theorem paid2456_24 : (∑ i∈Ico 0 24,selected2456 i)=92659994676 :=
  @UnitPairs282.append_credit selected2456 0 20 4 83956642236 8703352440 (by decide) paid2456_20 chunk2456_20

private theorem chunk2456_24 : ((List.range' 24 4).map selected2456).sum=6707108240 := by
  decide +kernel

private theorem paid2456_28 : (∑ i∈Ico 0 28,selected2456 i)=99367102916 :=
  @UnitPairs282.append_credit selected2456 0 24 4 92659994676 6707108240 (by decide) paid2456_24 chunk2456_24

private theorem chunk2456_28 : ((List.range' 28 4).map selected2456).sum=4987848330 := by
  decide +kernel

private theorem paid2456_32 : (∑ i∈Ico 0 32,selected2456 i)=104354951246 :=
  @UnitPairs282.append_credit selected2456 0 28 4 99367102916 4987848330 (by decide) paid2456_28 chunk2456_28

private theorem chunk2456_32 : ((List.range' 32 4).map selected2456).sum=3536220028 := by
  decide +kernel

private theorem paid2456_36 : (∑ i∈Ico 0 36,selected2456 i)=107891171274 :=
  @UnitPairs282.append_credit selected2456 0 32 4 104354951246 3536220028 (by decide) paid2456_32 chunk2456_32

private theorem chunk2456_36 : ((List.range' 36 4).map selected2456).sum=2343806230 := by
  decide +kernel

private theorem paid2456_40 : (∑ i∈Ico 0 40,selected2456 i)=110234977504 :=
  @UnitPairs282.append_credit selected2456 0 36 4 107891171274 2343806230 (by decide) paid2456_36 chunk2456_36

private theorem chunk2456_40 : ((List.range' 40 4).map selected2456).sum=1403281122 := by
  decide +kernel

private theorem paid2456_44 : (∑ i∈Ico 0 44,selected2456 i)=111638258626 :=
  @UnitPairs282.append_credit selected2456 0 40 4 110234977504 1403281122 (by decide) paid2456_40 chunk2456_40

private theorem chunk2456_44 : ((List.range' 44 4).map selected2456).sum=708070395 := by
  decide +kernel

private theorem paid2456_48 : (∑ i∈Ico 0 48,selected2456 i)=112346329021 :=
  @UnitPairs282.append_credit selected2456 0 44 4 111638258626 708070395 (by decide) paid2456_44 chunk2456_44

private theorem chunk2456_48 : ((List.range' 48 4).map selected2456).sum=252691372 := by
  decide +kernel

private theorem paid2456_52 : (∑ i∈Ico 0 52,selected2456 i)=112599020393 :=
  @UnitPairs282.append_credit selected2456 0 48 4 112346329021 252691372 (by decide) paid2456_48 chunk2456_48

private theorem chunk2456_52 : ((List.range' 52 4).map selected2456).sum=32470092 := by
  decide +kernel

private theorem paid2456_56 : (∑ i∈Ico 0 56,selected2456 i)=112631490485 :=
  @UnitPairs282.append_credit selected2456 0 52 4 112599020393 32470092 (by decide) paid2456_52 chunk2456_52

theorem refund2456 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2456≤((n+1)^2-1)^4) (higher : 2457≤J) :
    (112631490485:ℝ)*1197*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1197 m :=
  @refund_from_read n A 256 2456 2457 J 1197 56 222 112631490485 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2456 2457 1197 56 222 prefix2456
      change (∑ i∈Ico 0 56,selected2456 i) ≤ _ at bound
      rwa [paid2456_56] at bound)

#print axioms refund2456

private def prefix2457 (i : ℕ) : ℕ := #[222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 14, 10, 6, 2][i]?.getD 0
private def selected2457 (i : ℕ) : ℕ := rowCredit 256 2457 2458 1197 (min 222 (prefix2457 i)) i

private theorem chunk2457_0 : ((List.range' 0 4).map selected2457).sum=23282750466 := by
  decide +kernel

private theorem paid2457_4 : (∑ i∈Ico 0 4,selected2457 i)=23282750466 :=
  @UnitPairs282.append_credit selected2457 0 0 4 0 23282750466 (by decide) (by simp only [Ico_self,sum_empty]) chunk2457_0

private theorem chunk2457_4 : ((List.range' 4 4).map selected2457).sum=19715492480 := by
  decide +kernel

private theorem paid2457_8 : (∑ i∈Ico 0 8,selected2457 i)=42998242946 :=
  @UnitPairs282.append_credit selected2457 0 4 4 23282750466 19715492480 (by decide) paid2457_4 chunk2457_4

private theorem chunk2457_8 : ((List.range' 8 4).map selected2457).sum=16489649210 := by
  decide +kernel

private theorem paid2457_12 : (∑ i∈Ico 0 12,selected2457 i)=59487892156 :=
  @UnitPairs282.append_credit selected2457 0 8 4 42998242946 16489649210 (by decide) paid2457_8 chunk2457_8

private theorem chunk2457_12 : ((List.range' 12 4).map selected2457).sum=13590698185 := by
  decide +kernel

private theorem paid2457_16 : (∑ i∈Ico 0 16,selected2457 i)=73078590341 :=
  @UnitPairs282.append_credit selected2457 0 12 4 59487892156 13590698185 (by decide) paid2457_12 chunk2457_12

private theorem chunk2457_16 : ((List.range' 16 4).map selected2457).sum=11003960481 := by
  decide +kernel

private theorem paid2457_20 : (∑ i∈Ico 0 20,selected2457 i)=84082550822 :=
  @UnitPairs282.append_credit selected2457 0 16 4 73078590341 11003960481 (by decide) paid2457_16 chunk2457_16

private theorem chunk2457_20 : ((List.range' 20 4).map selected2457).sum=8716581426 := by
  decide +kernel

private theorem paid2457_24 : (∑ i∈Ico 0 24,selected2457 i)=92799132248 :=
  @UnitPairs282.append_credit selected2457 0 20 4 84082550822 8716581426 (by decide) paid2457_20 chunk2457_20

private theorem chunk2457_24 : ((List.range' 24 4).map selected2457).sum=6717344193 := by
  decide +kernel

private theorem paid2457_28 : (∑ i∈Ico 0 28,selected2457 i)=99516476441 :=
  @UnitPairs282.append_credit selected2457 0 24 4 92799132248 6717344193 (by decide) paid2457_24 chunk2457_24

private theorem chunk2457_28 : ((List.range' 28 4).map selected2457).sum=4995491347 := by
  decide +kernel

private theorem paid2457_32 : (∑ i∈Ico 0 32,selected2457 i)=104511967788 :=
  @UnitPairs282.append_credit selected2457 0 28 4 99516476441 4995491347 (by decide) paid2457_28 chunk2457_28

private theorem chunk2457_32 : ((List.range' 32 4).map selected2457).sum=3541660754 := by
  decide +kernel

private theorem paid2457_36 : (∑ i∈Ico 0 36,selected2457 i)=108053628542 :=
  @UnitPairs282.append_credit selected2457 0 32 4 104511967788 3541660754 (by decide) paid2457_32 chunk2457_32

private theorem chunk2457_36 : ((List.range' 36 4).map selected2457).sum=2347427025 := by
  decide +kernel

private theorem paid2457_40 : (∑ i∈Ico 0 40,selected2457 i)=110401055567 :=
  @UnitPairs282.append_credit selected2457 0 36 4 108053628542 2347427025 (by decide) paid2457_36 chunk2457_36

private theorem chunk2457_40 : ((List.range' 40 4).map selected2457).sum=1405457808 := by
  decide +kernel

private theorem paid2457_44 : (∑ i∈Ico 0 44,selected2457 i)=111806513375 :=
  @UnitPairs282.append_credit selected2457 0 40 4 110401055567 1405457808 (by decide) paid2457_40 chunk2457_40

private theorem chunk2457_44 : ((List.range' 44 4).map selected2457).sum=709173185 := by
  decide +kernel

private theorem paid2457_48 : (∑ i∈Ico 0 48,selected2457 i)=112515686560 :=
  @UnitPairs282.append_credit selected2457 0 44 4 111806513375 709173185 (by decide) paid2457_44 chunk2457_44

private theorem chunk2457_48 : ((List.range' 48 4).map selected2457).sum=253086493 := by
  decide +kernel

private theorem paid2457_52 : (∑ i∈Ico 0 52,selected2457 i)=112768773053 :=
  @UnitPairs282.append_credit selected2457 0 48 4 112515686560 253086493 (by decide) paid2457_48 chunk2457_48

private theorem chunk2457_52 : ((List.range' 52 4).map selected2457).sum=32521043 := by
  decide +kernel

private theorem paid2457_56 : (∑ i∈Ico 0 56,selected2457 i)=112801294096 :=
  @UnitPairs282.append_credit selected2457 0 52 4 112768773053 32521043 (by decide) paid2457_52 chunk2457_52

theorem refund2457 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2457≤((n+1)^2-1)^4) (higher : 2458≤J) :
    (112801294096:ℝ)*1197*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1197 m :=
  @refund_from_read n A 256 2457 2458 J 1197 56 222 112801294096 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2457 2458 1197 56 222 prefix2457
      change (∑ i∈Ico 0 56,selected2457 i) ≤ _ at bound
      rwa [paid2457_56] at bound)

#print axioms refund2457

end OppermannP2.D9Terminal.H612Sharp
