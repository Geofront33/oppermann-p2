import OppermannP2.Analytic.D9UnitPairsEarly

/-! Sparse unit cofactor refunds for a weighted opening. -/

namespace OppermannP2.D9Terminal.H605HalfShifted

open Finset SievePointwise FineD9 UnitPairsEarly
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2422 (i : ℕ) : ℕ := #[205, 201, 197, 193, 189, 185, 181, 177, 173, 169, 165, 161, 157, 153, 149, 145, 141, 137, 133, 129, 125, 121, 117, 113, 109, 105, 101, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1][i]?.getD 0
private def selected2422 (i : ℕ) : ℕ := rowCredit 256 2422 2423 1182 (min 205 (prefix2422 i)) i

private theorem chunk2422_0 : ((List.range' 0 4).map selected2422).sum=20537341275 := by
  decide +kernel

private theorem paid2422_4 : (∑ i∈Ico 0 4,selected2422 i)=20537341275 :=
  @UnitPairs282.append_credit selected2422 0 0 4 0 20537341275 (by decide) (by simp only [Ico_self,sum_empty]) chunk2422_0

private theorem chunk2422_4 : ((List.range' 4 4).map selected2422).sum=17158853723 := by
  decide +kernel

private theorem paid2422_8 : (∑ i∈Ico 0 8,selected2422 i)=37696194998 :=
  @UnitPairs282.append_credit selected2422 0 4 4 20537341275 17158853723 (by decide) paid2422_4 chunk2422_4

private theorem chunk2422_8 : ((List.range' 8 4).map selected2422).sum=14124489346 := by
  decide +kernel

private theorem paid2422_12 : (∑ i∈Ico 0 12,selected2422 i)=51820684344 :=
  @UnitPairs282.append_credit selected2422 0 8 4 37696194998 14124489346 (by decide) paid2422_8 chunk2422_8

private theorem chunk2422_12 : ((List.range' 12 4).map selected2422).sum=11419906215 := by
  decide +kernel

private theorem paid2422_16 : (∑ i∈Ico 0 16,selected2422 i)=63240590559 :=
  @UnitPairs282.append_credit selected2422 0 12 4 51820684344 11419906215 (by decide) paid2422_12 chunk2422_12

private theorem chunk2422_16 : ((List.range' 16 4).map selected2422).sum=9030831113 := by
  decide +kernel

private theorem paid2422_20 : (∑ i∈Ico 0 20,selected2422 i)=72271421672 :=
  @UnitPairs282.append_credit selected2422 0 16 4 63240590559 9030831113 (by decide) paid2422_16 chunk2422_16

private theorem chunk2422_20 : ((List.range' 20 4).map selected2422).sum=6944783679 := by
  decide +kernel

private theorem paid2422_24 : (∑ i∈Ico 0 24,selected2422 i)=79216205351 :=
  @UnitPairs282.append_credit selected2422 0 20 4 72271421672 6944783679 (by decide) paid2422_20 chunk2422_20

private theorem chunk2422_24 : ((List.range' 24 4).map selected2422).sum=5150847386 := by
  decide +kernel

private theorem paid2422_28 : (∑ i∈Ico 0 28,selected2422 i)=84367052737 :=
  @UnitPairs282.append_credit selected2422 0 24 4 79216205351 5150847386 (by decide) paid2422_24 chunk2422_24

private theorem chunk2422_28 : ((List.range' 28 4).map selected2422).sum=3638720515 := by
  decide +kernel

private theorem paid2422_32 : (∑ i∈Ico 0 32,selected2422 i)=88005773252 :=
  @UnitPairs282.append_credit selected2422 0 28 4 84367052737 3638720515 (by decide) paid2422_28 chunk2422_28

private theorem chunk2422_32 : ((List.range' 32 4).map selected2422).sum=2399473329 := by
  decide +kernel

private theorem paid2422_36 : (∑ i∈Ico 0 36,selected2422 i)=90405246581 :=
  @UnitPairs282.append_credit selected2422 0 32 4 88005773252 2399473329 (by decide) paid2422_32 chunk2422_32

private theorem chunk2422_36 : ((List.range' 36 4).map selected2422).sum=1425169167 := by
  decide +kernel

private theorem paid2422_40 : (∑ i∈Ico 0 40,selected2422 i)=91830415748 :=
  @UnitPairs282.append_credit selected2422 0 36 4 90405246581 1425169167 (by decide) paid2422_36 chunk2422_36

private theorem chunk2422_40 : ((List.range' 40 4).map selected2422).sum=708956743 := by
  decide +kernel

private theorem paid2422_44 : (∑ i∈Ico 0 44,selected2422 i)=92539372491 :=
  @UnitPairs282.append_credit selected2422 0 40 4 91830415748 708956743 (by decide) paid2422_40 chunk2422_40

private theorem chunk2422_44 : ((List.range' 44 4).map selected2422).sum=244866893 := by
  decide +kernel

private theorem paid2422_48 : (∑ i∈Ico 0 48,selected2422 i)=92784239384 :=
  @UnitPairs282.append_credit selected2422 0 44 4 92539372491 244866893 (by decide) paid2422_44 chunk2422_44

private theorem chunk2422_48 : ((List.range' 48 4).map selected2422).sum=27997134 := by
  decide +kernel

private theorem paid2422_52 : (∑ i∈Ico 0 52,selected2422 i)=92812236518 :=
  @UnitPairs282.append_credit selected2422 0 48 4 92784239384 27997134 (by decide) paid2422_48 chunk2422_48

theorem refund2422 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2422≤((n+1)^2-1)^4) (higher : 2423≤J) :
    (92812236518:ℝ)*1182*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1182 m :=
  @refund_from_read n A 256 2422 2423 J 1182 52 205 92812236518 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2422 2423 1182 52 205 prefix2422
      change (∑ i∈Ico 0 52,selected2422 i) ≤ _ at bound
      rwa [paid2422_52] at bound)

#print axioms refund2422

private def prefix2424 (i : ℕ) : ℕ := #[206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 14, 10, 6, 2][i]?.getD 0
private def selected2424 (i : ℕ) : ℕ := rowCredit 256 2424 2425 1182 (min 206 (prefix2424 i)) i

private theorem chunk2424_0 : ((List.range' 0 4).map selected2424).sum=20738306529 := by
  decide +kernel

private theorem paid2424_4 : (∑ i∈Ico 0 4,selected2424 i)=20738306529 :=
  @UnitPairs282.append_credit selected2424 0 0 4 0 20738306529 (by decide) (by simp only [Ico_self,sum_empty]) chunk2424_0

private theorem chunk2424_4 : ((List.range' 4 4).map selected2424).sum=17341696079 := by
  decide +kernel

private theorem paid2424_8 : (∑ i∈Ico 0 8,selected2424 i)=38080002608 :=
  @UnitPairs282.append_credit selected2424 0 4 4 20738306529 17341696079 (by decide) paid2424_4 chunk2424_4

private theorem chunk2424_8 : ((List.range' 8 4).map selected2424).sum=14289695135 := by
  decide +kernel

private theorem paid2424_12 : (∑ i∈Ico 0 12,selected2424 i)=52369697743 :=
  @UnitPairs282.append_credit selected2424 0 8 4 38080002608 14289695135 (by decide) paid2424_8 chunk2424_8

private theorem chunk2424_12 : ((List.range' 12 4).map selected2424).sum=11567925837 := by
  decide +kernel

private theorem paid2424_16 : (∑ i∈Ico 0 16,selected2424 i)=63937623580 :=
  @UnitPairs282.append_credit selected2424 0 12 4 52369697743 11567925837 (by decide) paid2424_12 chunk2424_12

private theorem chunk2424_16 : ((List.range' 16 4).map selected2424).sum=9162065722 := by
  decide +kernel

private theorem paid2424_20 : (∑ i∈Ico 0 20,selected2424 i)=73099689302 :=
  @UnitPairs282.append_credit selected2424 0 16 4 63937623580 9162065722 (by decide) paid2424_16 chunk2424_16

private theorem chunk2424_20 : ((List.range' 20 4).map selected2424).sum=7059590384 := by
  decide +kernel

private theorem paid2424_24 : (∑ i∈Ico 0 24,selected2424 i)=80159279686 :=
  @UnitPairs282.append_credit selected2424 0 20 4 73099689302 7059590384 (by decide) paid2424_20 chunk2424_20

private theorem chunk2424_24 : ((List.range' 24 4).map selected2424).sum=5249546240 := by
  decide +kernel

private theorem paid2424_28 : (∑ i∈Ico 0 28,selected2424 i)=85408825926 :=
  @UnitPairs282.append_credit selected2424 0 24 4 80159279686 5249546240 (by decide) paid2424_24 chunk2424_24

private theorem chunk2424_28 : ((List.range' 28 4).map selected2424).sum=3721586438 := by
  decide +kernel

private theorem paid2424_32 : (∑ i∈Ico 0 32,selected2424 i)=89130412364 :=
  @UnitPairs282.append_credit selected2424 0 28 4 85408825926 3721586438 (by decide) paid2424_28 chunk2424_28

private theorem chunk2424_32 : ((List.range' 32 4).map selected2424).sum=2466739967 := by
  decide +kernel

private theorem paid2424_36 : (∑ i∈Ico 0 36,selected2424 i)=91597152331 :=
  @UnitPairs282.append_credit selected2424 0 32 4 89130412364 2466739967 (by decide) paid2424_32 chunk2424_32

private theorem chunk2424_36 : ((List.range' 36 4).map selected2424).sum=1477027262 := by
  decide +kernel

private theorem paid2424_40 : (∑ i∈Ico 0 40,selected2424 i)=93074179593 :=
  @UnitPairs282.append_credit selected2424 0 36 4 91597152331 1477027262 (by decide) paid2424_36 chunk2424_36

private theorem chunk2424_40 : ((List.range' 40 4).map selected2424).sum=745556221 := by
  decide +kernel

private theorem paid2424_44 : (∑ i∈Ico 0 44,selected2424 i)=93819735814 :=
  @UnitPairs282.append_credit selected2424 0 40 4 93074179593 745556221 (by decide) paid2424_40 chunk2424_40

private theorem chunk2424_44 : ((List.range' 44 4).map selected2424).sum=266311287 := by
  decide +kernel

private theorem paid2424_48 : (∑ i∈Ico 0 48,selected2424 i)=94086047101 :=
  @UnitPairs282.append_credit selected2424 0 44 4 93819735814 266311287 (by decide) paid2424_44 chunk2424_44

private theorem chunk2424_48 : ((List.range' 48 4).map selected2424).sum=34346493 := by
  decide +kernel

private theorem paid2424_52 : (∑ i∈Ico 0 52,selected2424 i)=94120393594 :=
  @UnitPairs282.append_credit selected2424 0 48 4 94086047101 34346493 (by decide) paid2424_48 chunk2424_48

theorem refund2424 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2424≤((n+1)^2-1)^4) (higher : 2425≤J) :
    (94120393594:ℝ)*1182*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1182 m :=
  @refund_from_read n A 256 2424 2425 J 1182 52 206 94120393594 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2424 2425 1182 52 206 prefix2424
      change (∑ i∈Ico 0 52,selected2424 i) ≤ _ at bound
      rwa [paid2424_52] at bound)

#print axioms refund2424

private def prefix2426 (i : ℕ) : ℕ := #[207, 203, 199, 195, 191, 187, 183, 179, 175, 171, 167, 163, 159, 155, 151, 147, 143, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3][i]?.getD 0
private def selected2426 (i : ℕ) : ℕ := rowCredit 256 2426 2427 1182 (min 207 (prefix2426 i)) i

private theorem chunk2426_0 : ((List.range' 0 4).map selected2426).sum=20940131907 := by
  decide +kernel

private theorem paid2426_4 : (∑ i∈Ico 0 4,selected2426 i)=20940131907 :=
  @UnitPairs282.append_credit selected2426 0 0 4 0 20940131907 (by decide) (by simp only [Ico_self,sum_empty]) chunk2426_0

private theorem chunk2426_4 : ((List.range' 4 4).map selected2426).sum=17525401642 := by
  decide +kernel

private theorem paid2426_8 : (∑ i∈Ico 0 8,selected2426 i)=38465533549 :=
  @UnitPairs282.append_credit selected2426 0 4 4 20940131907 17525401642 (by decide) paid2426_4 chunk2426_4

private theorem chunk2426_8 : ((List.range' 8 4).map selected2426).sum=14455767412 := by
  decide +kernel

private theorem paid2426_12 : (∑ i∈Ico 0 12,selected2426 i)=52921300961 :=
  @UnitPairs282.append_credit selected2426 0 8 4 38465533549 14455767412 (by decide) paid2426_8 chunk2426_8

private theorem chunk2426_12 : ((List.range' 12 4).map selected2426).sum=11716815587 := by
  decide +kernel

private theorem paid2426_16 : (∑ i∈Ico 0 16,selected2426 i)=64638116548 :=
  @UnitPairs282.append_credit selected2426 0 12 4 52921300961 11716815587 (by decide) paid2426_12 chunk2426_12

private theorem chunk2426_16 : ((List.range' 16 4).map selected2426).sum=9294174532 := by
  decide +kernel

private theorem paid2426_20 : (∑ i∈Ico 0 20,selected2426 i)=73932291080 :=
  @UnitPairs282.append_credit selected2426 0 16 4 64638116548 9294174532 (by decide) paid2426_16 chunk2426_16

private theorem chunk2426_20 : ((List.range' 20 4).map selected2426).sum=7175275821 := by
  decide +kernel

private theorem paid2426_24 : (∑ i∈Ico 0 24,selected2426 i)=81107566901 :=
  @UnitPairs282.append_credit selected2426 0 20 4 73932291080 7175275821 (by decide) paid2426_20 chunk2426_20

private theorem chunk2426_24 : ((List.range' 24 4).map selected2426).sum=5349128941 := by
  decide +kernel

private theorem paid2426_28 : (∑ i∈Ico 0 28,selected2426 i)=86456695842 :=
  @UnitPairs282.append_credit selected2426 0 24 4 81107566901 5349128941 (by decide) paid2426_24 chunk2426_24

private theorem chunk2426_28 : ((List.range' 28 4).map selected2426).sum=3805342072 := by
  decide +kernel

private theorem paid2426_32 : (∑ i∈Ico 0 32,selected2426 i)=90262037914 :=
  @UnitPairs282.append_credit selected2426 0 28 4 86456695842 3805342072 (by decide) paid2426_28 chunk2426_28

private theorem chunk2426_32 : ((List.range' 32 4).map selected2426).sum=2534902981 := by
  decide +kernel

private theorem paid2426_36 : (∑ i∈Ico 0 36,selected2426 i)=92796940895 :=
  @UnitPairs282.append_credit selected2426 0 32 4 90262037914 2534902981 (by decide) paid2426_32 chunk2426_32

private theorem chunk2426_36 : ((List.range' 36 4).map selected2426).sum=1529789368 := by
  decide +kernel

private theorem paid2426_40 : (∑ i∈Ico 0 40,selected2426 i)=94326730263 :=
  @UnitPairs282.append_credit selected2426 0 36 4 92796940895 1529789368 (by decide) paid2426_36 chunk2426_36

private theorem chunk2426_40 : ((List.range' 40 4).map selected2426).sum=783068544 := by
  decide +kernel

private theorem paid2426_44 : (∑ i∈Ico 0 44,selected2426 i)=95109798807 :=
  @UnitPairs282.append_credit selected2426 0 40 4 94326730263 783068544 (by decide) paid2426_40 chunk2426_40

private theorem chunk2426_44 : ((List.range' 44 4).map selected2426).sum=288678565 := by
  decide +kernel

private theorem paid2426_48 : (∑ i∈Ico 0 48,selected2426 i)=95398477372 :=
  @UnitPairs282.append_credit selected2426 0 44 4 95109798807 288678565 (by decide) paid2426_44 chunk2426_44

private theorem chunk2426_48 : ((List.range' 48 4).map selected2426).sum=41630298 := by
  decide +kernel

private theorem paid2426_52 : (∑ i∈Ico 0 52,selected2426 i)=95440107670 :=
  @UnitPairs282.append_credit selected2426 0 48 4 95398477372 41630298 (by decide) paid2426_48 chunk2426_48

theorem refund2426 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2426≤((n+1)^2-1)^4) (higher : 2427≤J) :
    (95440107670:ℝ)*1182*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1182 m :=
  @refund_from_read n A 256 2426 2427 J 1182 52 207 95440107670 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2426 2427 1182 52 207 prefix2426
      change (∑ i∈Ico 0 52,selected2426 i) ≤ _ at bound
      rwa [paid2426_52] at bound)

#print axioms refund2426

end OppermannP2.D9Terminal.H605HalfShifted
