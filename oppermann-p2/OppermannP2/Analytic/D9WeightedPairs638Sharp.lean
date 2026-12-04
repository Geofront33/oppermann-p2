import OppermannP2.Analytic.D9UnitPairsEarly

/-! Sparse unit cofactor refunds for a weighted opening. -/

namespace OppermannP2.D9Terminal.H638Sharp

open Finset SievePointwise FineD9 UnitPairsEarly
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2555 (i : ℕ) : ℕ := #[239, 235, 231, 227, 223, 219, 215, 211, 207, 203, 199, 195, 191, 187, 183, 179, 175, 171, 167, 163, 159, 155, 151, 147, 143, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3][i]?.getD 0
private def selected2555 (i : ℕ) : ℕ := rowCredit 264 2555 2556 1248 (min 239 (prefix2555 i)) i

private theorem chunk2555_0 : ((List.range' 0 4).map selected2555).sum=23940880940 := by
  decide +kernel

private theorem paid2555_4 : (∑ i∈Ico 0 4,selected2555 i)=23940880940 :=
  @UnitPairs282.append_credit selected2555 0 0 4 0 23940880940 (by decide) (by simp only [Ico_self,sum_empty]) chunk2555_0

private theorem chunk2555_4 : ((List.range' 4 4).map selected2555).sum=20513052936 := by
  decide +kernel

private theorem paid2555_8 : (∑ i∈Ico 0 8,selected2555 i)=44453933876 :=
  @UnitPairs282.append_credit selected2555 0 4 4 23940880940 20513052936 (by decide) paid2555_4 chunk2555_4

private theorem chunk2555_8 : ((List.range' 8 4).map selected2555).sum=17393452617 := by
  decide +kernel

private theorem paid2555_12 : (∑ i∈Ico 0 12,selected2555 i)=61847386493 :=
  @UnitPairs282.append_credit selected2555 0 8 4 44453933876 17393452617 (by decide) paid2555_8 chunk2555_8

private theorem chunk2555_12 : ((List.range' 12 4).map selected2555).sum=14568194181 := by
  decide +kernel

private theorem paid2555_16 : (∑ i∈Ico 0 16,selected2555 i)=76415580674 :=
  @UnitPairs282.append_credit selected2555 0 12 4 61847386493 14568194181 (by decide) paid2555_12 chunk2555_12

private theorem chunk2555_16 : ((List.range' 16 4).map selected2555).sum=12025320797 := by
  decide +kernel

private theorem paid2555_20 : (∑ i∈Ico 0 20,selected2555 i)=88440901471 :=
  @UnitPairs282.append_credit selected2555 0 16 4 76415580674 12025320797 (by decide) paid2555_16 chunk2555_16

private theorem chunk2555_20 : ((List.range' 20 4).map selected2555).sum=9752877523 := by
  decide +kernel

private theorem paid2555_24 : (∑ i∈Ico 0 24,selected2555 i)=98193778994 :=
  @UnitPairs282.append_credit selected2555 0 20 4 88440901471 9752877523 (by decide) paid2555_20 chunk2555_20

private theorem chunk2555_24 : ((List.range' 24 4).map selected2555).sum=7740428847 := by
  decide +kernel

private theorem paid2555_28 : (∑ i∈Ico 0 28,selected2555 i)=105934207841 :=
  @UnitPairs282.append_credit selected2555 0 24 4 98193778994 7740428847 (by decide) paid2555_24 chunk2555_24

private theorem chunk2555_28 : ((List.range' 28 4).map selected2555).sum=5978340507 := by
  decide +kernel

private theorem paid2555_32 : (∑ i∈Ico 0 32,selected2555 i)=111912548348 :=
  @UnitPairs282.append_credit selected2555 0 28 4 105934207841 5978340507 (by decide) paid2555_28 chunk2555_28

private theorem chunk2555_32 : ((List.range' 32 4).map selected2555).sum=4458197253 := by
  decide +kernel

private theorem paid2555_36 : (∑ i∈Ico 0 36,selected2555 i)=116370745601 :=
  @UnitPairs282.append_credit selected2555 0 32 4 111912548348 4458197253 (by decide) paid2555_32 chunk2555_32

private theorem chunk2555_36 : ((List.range' 36 4).map selected2555).sum=3171909456 := by
  decide +kernel

private theorem paid2555_40 : (∑ i∈Ico 0 40,selected2555 i)=119542655057 :=
  @UnitPairs282.append_credit selected2555 0 36 4 116370745601 3171909456 (by decide) paid2555_36 chunk2555_36

private theorem chunk2555_40 : ((List.range' 40 4).map selected2555).sum=2112699348 := by
  decide +kernel

private theorem paid2555_44 : (∑ i∈Ico 0 44,selected2555 i)=121655354405 :=
  @UnitPairs282.append_credit selected2555 0 40 4 119542655057 2112699348 (by decide) paid2555_40 chunk2555_40

private theorem chunk2555_44 : ((List.range' 44 4).map selected2555).sum=1274379965 := by
  decide +kernel

private theorem paid2555_48 : (∑ i∈Ico 0 48,selected2555 i)=122929734370 :=
  @UnitPairs282.append_credit selected2555 0 44 4 121655354405 1274379965 (by decide) paid2555_44 chunk2555_44

private theorem chunk2555_48 : ((List.range' 48 4).map selected2555).sum=651461659 := by
  decide +kernel

private theorem paid2555_52 : (∑ i∈Ico 0 52,selected2555 i)=123581196029 :=
  @UnitPairs282.append_credit selected2555 0 48 4 122929734370 651461659 (by decide) paid2555_48 chunk2555_48

private theorem chunk2555_52 : ((List.range' 52 4).map selected2555).sum=239334238 := by
  decide +kernel

private theorem paid2555_56 : (∑ i∈Ico 0 56,selected2555 i)=123820530267 :=
  @UnitPairs282.append_credit selected2555 0 52 4 123581196029 239334238 (by decide) paid2555_52 chunk2555_52

private theorem chunk2555_56 : ((List.range' 56 4).map selected2555).sum=34049487 := by
  decide +kernel

private theorem paid2555_60 : (∑ i∈Ico 0 60,selected2555 i)=123854579754 :=
  @UnitPairs282.append_credit selected2555 0 56 4 123820530267 34049487 (by decide) paid2555_56 chunk2555_56

theorem refund2555 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2555≤((n+1)^2-1)^4) (higher : 2556≤J) :
    (123854579754:ℝ)*1248*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1248 m :=
  @refund_from_read n A 264 2555 2556 J 1248 60 239 123854579754 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2555 2556 1248 60 239 prefix2555
      change (∑ i∈Ico 0 60,selected2555 i) ≤ _ at bound
      rwa [paid2555_60] at bound)

#print axioms refund2555

private def prefix2557 (i : ℕ) : ℕ := #[240, 236, 232, 228, 224, 220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4][i]?.getD 0
private def selected2557 (i : ℕ) : ℕ := rowCredit 264 2557 2558 1248 (min 240 (prefix2557 i)) i

private theorem chunk2557_0 : ((List.range' 0 4).map selected2557).sum=24140682936 := by
  decide +kernel

private theorem paid2557_4 : (∑ i∈Ico 0 4,selected2557 i)=24140682936 :=
  @UnitPairs282.append_credit selected2557 0 0 4 0 24140682936 (by decide) (by simp only [Ico_self,sum_empty]) chunk2557_0

private theorem chunk2557_4 : ((List.range' 4 4).map selected2557).sum=20697062415 := by
  decide +kernel

private theorem paid2557_8 : (∑ i∈Ico 0 8,selected2557 i)=44837745351 :=
  @UnitPairs282.append_credit selected2557 0 4 4 24140682936 20697062415 (by decide) paid2557_4 chunk2557_4

private theorem chunk2557_8 : ((List.range' 8 4).map selected2557).sum=17562110929 := by
  decide +kernel

private theorem paid2557_12 : (∑ i∈Ico 0 12,selected2557 i)=62399856280 :=
  @UnitPairs282.append_credit selected2557 0 8 4 44837745351 17562110929 (by decide) paid2557_8 chunk2557_8

private theorem chunk2557_12 : ((List.range' 12 4).map selected2557).sum=14721905085 := by
  decide +kernel

private theorem paid2557_16 : (∑ i∈Ico 0 16,selected2557 i)=77121761365 :=
  @UnitPairs282.append_credit selected2557 0 12 4 62399856280 14721905085 (by decide) paid2557_12 chunk2557_12

private theorem chunk2557_16 : ((List.range' 16 4).map selected2557).sum=12164460374 := by
  decide +kernel

private theorem paid2557_20 : (∑ i∈Ico 0 20,selected2557 i)=89286221739 :=
  @UnitPairs282.append_credit selected2557 0 16 4 77121761365 12164460374 (by decide) paid2557_16 chunk2557_16

private theorem chunk2557_20 : ((List.range' 20 4).map selected2557).sum=9877784433 := by
  decide +kernel

private theorem paid2557_24 : (∑ i∈Ico 0 24,selected2557 i)=99164006172 :=
  @UnitPairs282.append_credit selected2557 0 20 4 89286221739 9877784433 (by decide) paid2557_20 chunk2557_20

private theorem chunk2557_24 : ((List.range' 24 4).map selected2557).sum=7851409721 := by
  decide +kernel

private theorem paid2557_28 : (∑ i∈Ico 0 28,selected2557 i)=107015415893 :=
  @UnitPairs282.append_credit selected2557 0 24 4 99164006172 7851409721 (by decide) paid2557_24 chunk2557_24

private theorem chunk2557_28 : ((List.range' 28 4).map selected2557).sum=6075668701 := by
  decide +kernel

private theorem paid2557_32 : (∑ i∈Ico 0 32,selected2557 i)=113091084594 :=
  @UnitPairs282.append_credit selected2557 0 28 4 107015415893 6075668701 (by decide) paid2557_28 chunk2557_28

private theorem chunk2557_32 : ((List.range' 32 4).map selected2557).sum=4542118391 := by
  decide +kernel

private theorem paid2557_36 : (∑ i∈Ico 0 36,selected2557 i)=117633202985 :=
  @UnitPairs282.append_credit selected2557 0 32 4 113091084594 4542118391 (by decide) paid2557_32 chunk2557_32

private theorem chunk2557_36 : ((List.range' 36 4).map selected2557).sum=3242632498 := by
  decide +kernel

private theorem paid2557_40 : (∑ i∈Ico 0 40,selected2557 i)=120875835483 :=
  @UnitPairs282.append_credit selected2557 0 36 4 117633202985 3242632498 (by decide) paid2557_36 chunk2557_36

private theorem chunk2557_40 : ((List.range' 40 4).map selected2557).sum=2170404802 := by
  decide +kernel

private theorem paid2557_44 : (∑ i∈Ico 0 44,selected2557 i)=123046240285 :=
  @UnitPairs282.append_credit selected2557 0 40 4 120875835483 2170404802 (by decide) paid2557_40 chunk2557_40

private theorem chunk2557_44 : ((List.range' 44 4).map selected2557).sum=1319217024 := by
  decide +kernel

private theorem paid2557_48 : (∑ i∈Ico 0 48,selected2557 i)=124365457309 :=
  @UnitPairs282.append_credit selected2557 0 44 4 123046240285 1319217024 (by decide) paid2557_44 chunk2557_44

private theorem chunk2557_48 : ((List.range' 48 4).map selected2557).sum=683544593 := by
  decide +kernel

private theorem paid2557_52 : (∑ i∈Ico 0 52,selected2557 i)=125049001902 :=
  @UnitPairs282.append_credit selected2557 0 48 4 124365457309 683544593 (by decide) paid2557_48 chunk2557_48

private theorem chunk2557_52 : ((List.range' 52 4).map selected2557).sum=258745709 := by
  decide +kernel

private theorem paid2557_56 : (∑ i∈Ico 0 56,selected2557 i)=125307747611 :=
  @UnitPairs282.append_credit selected2557 0 52 4 125049001902 258745709 (by decide) paid2557_52 chunk2557_52

private theorem chunk2557_56 : ((List.range' 56 4).map selected2557).sum=40837105 := by
  decide +kernel

private theorem paid2557_60 : (∑ i∈Ico 0 60,selected2557 i)=125348584716 :=
  @UnitPairs282.append_credit selected2557 0 56 4 125307747611 40837105 (by decide) paid2557_56 chunk2557_56

theorem refund2557 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2557≤((n+1)^2-1)^4) (higher : 2558≤J) :
    (125348584716:ℝ)*1248*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1248 m :=
  @refund_from_read n A 264 2557 2558 J 1248 60 240 125348584716 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2557 2558 1248 60 240 prefix2557
      change (∑ i∈Ico 0 60,selected2557 i) ≤ _ at bound
      rwa [paid2557_60] at bound)

#print axioms refund2557

private def prefix2560 (i : ℕ) : ℕ := #[242, 238, 234, 230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 14, 10, 6, 2][i]?.getD 0
private def selected2560 (i : ℕ) : ℕ := rowCredit 264 2560 2561 1248 (min 242 (prefix2560 i)) i

private theorem chunk2560_0 : ((List.range' 0 4).map selected2560).sum=24507497156 := by
  decide +kernel

private theorem paid2560_4 : (∑ i∈Ico 0 4,selected2560 i)=24507497156 :=
  @UnitPairs282.append_credit selected2560 0 0 4 0 24507497156 (by decide) (by simp only [Ico_self,sum_empty]) chunk2560_0

private theorem chunk2560_4 : ((List.range' 4 4).map selected2560).sum=21037131519 := by
  decide +kernel

private theorem paid2560_8 : (∑ i∈Ico 0 8,selected2560 i)=45544628675 :=
  @UnitPairs282.append_credit selected2560 0 4 4 24507497156 21037131519 (by decide) paid2560_4 chunk2560_4

private theorem chunk2560_8 : ((List.range' 8 4).map selected2560).sum=17875910618 := by
  decide +kernel

private theorem paid2560_12 : (∑ i∈Ico 0 12,selected2560 i)=63420539293 :=
  @UnitPairs282.append_credit selected2560 0 8 4 45544628675 17875910618 (by decide) paid2560_8 chunk2560_8

private theorem chunk2560_12 : ((List.range' 12 4).map selected2560).sum=15009851682 := by
  decide +kernel

private theorem paid2560_16 : (∑ i∈Ico 0 16,selected2560 i)=78430390975 :=
  @UnitPairs282.append_credit selected2560 0 12 4 63420539293 15009851682 (by decide) paid2560_12 chunk2560_12

private theorem chunk2560_16 : ((List.range' 16 4).map selected2560).sum=12426928005 := by
  decide +kernel

private theorem paid2560_20 : (∑ i∈Ico 0 20,selected2560 i)=90857318980 :=
  @UnitPairs282.append_credit selected2560 0 16 4 78430390975 12426928005 (by decide) paid2560_16 chunk2560_16

private theorem chunk2560_20 : ((List.range' 20 4).map selected2560).sum=10115085472 := by
  decide +kernel

private theorem paid2560_24 : (∑ i∈Ico 0 24,selected2560 i)=100972404452 :=
  @UnitPairs282.append_credit selected2560 0 20 4 90857318980 10115085472 (by decide) paid2560_20 chunk2560_20

private theorem chunk2560_24 : ((List.range' 24 4).map selected2560).sum=8063803901 := by
  decide +kernel

private theorem paid2560_28 : (∑ i∈Ico 0 28,selected2560 i)=109036208353 :=
  @UnitPairs282.append_credit selected2560 0 24 4 100972404452 8063803901 (by decide) paid2560_24 chunk2560_24

private theorem chunk2560_28 : ((List.range' 28 4).map selected2560).sum=6263359292 := by
  decide +kernel

private theorem paid2560_32 : (∑ i∈Ico 0 32,selected2560 i)=115299567645 :=
  @UnitPairs282.append_credit selected2560 0 28 4 109036208353 6263359292 (by decide) paid2560_28 chunk2560_28

private theorem chunk2560_32 : ((List.range' 32 4).map selected2560).sum=4705262245 := by
  decide +kernel

private theorem paid2560_36 : (∑ i∈Ico 0 36,selected2560 i)=120004829890 :=
  @UnitPairs282.append_credit selected2560 0 32 4 115299567645 4705262245 (by decide) paid2560_32 chunk2560_32

private theorem chunk2560_36 : ((List.range' 36 4).map selected2560).sum=3381321167 := by
  decide +kernel

private theorem paid2560_40 : (∑ i∈Ico 0 40,selected2560 i)=123386151057 :=
  @UnitPairs282.append_credit selected2560 0 36 4 120004829890 3381321167 (by decide) paid2560_36 chunk2560_36

private theorem chunk2560_40 : ((List.range' 40 4).map selected2560).sum=2284679674 := by
  decide +kernel

private theorem paid2560_44 : (∑ i∈Ico 0 44,selected2560 i)=125670830731 :=
  @UnitPairs282.append_credit selected2560 0 40 4 123386151057 2284679674 (by decide) paid2560_40 chunk2560_40

private theorem chunk2560_44 : ((List.range' 44 4).map selected2560).sum=1409062737 := by
  decide +kernel

private theorem paid2560_48 : (∑ i∈Ico 0 48,selected2560 i)=127079893468 :=
  @UnitPairs282.append_credit selected2560 0 44 4 125670830731 1409062737 (by decide) paid2560_44 chunk2560_44

private theorem chunk2560_48 : ((List.range' 48 4).map selected2560).sum=748880722 := by
  decide +kernel

private theorem paid2560_52 : (∑ i∈Ico 0 52,selected2560 i)=127828774190 :=
  @UnitPairs282.append_credit selected2560 0 48 4 127079893468 748880722 (by decide) paid2560_48 chunk2560_48

private theorem chunk2560_52 : ((List.range' 52 4).map selected2560).sum=299432435 := by
  decide +kernel

private theorem paid2560_56 : (∑ i∈Ico 0 56,selected2560 i)=128128206625 :=
  @UnitPairs282.append_credit selected2560 0 52 4 127828774190 299432435 (by decide) paid2560_52 chunk2560_52

private theorem chunk2560_56 : ((List.range' 56 4).map selected2560).sum=56667372 := by
  decide +kernel

private theorem paid2560_60 : (∑ i∈Ico 0 60,selected2560 i)=128184873997 :=
  @UnitPairs282.append_credit selected2560 0 56 4 128128206625 56667372 (by decide) paid2560_56 chunk2560_56

private theorem chunk2560_60 : ((List.range' 60 1).map selected2560).sum=130296 := by
  decide +kernel

private theorem paid2560_61 : (∑ i∈Ico 0 61,selected2560 i)=128185004293 :=
  @UnitPairs282.append_credit selected2560 0 60 1 128184873997 130296 (by decide) paid2560_60 chunk2560_60

theorem refund2560 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2560≤((n+1)^2-1)^4) (higher : 2561≤J) :
    (128185004293:ℝ)*1248*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1248 m :=
  @refund_from_read n A 264 2560 2561 J 1248 61 242 128185004293 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2560 2561 1248 61 242 prefix2560
      change (∑ i∈Ico 0 61,selected2560 i) ≤ _ at bound
      rwa [paid2560_61] at bound)

#print axioms refund2560

private def prefix2562 (i : ℕ) : ℕ := #[243, 239, 235, 231, 227, 223, 219, 215, 211, 207, 203, 199, 195, 191, 187, 183, 179, 175, 171, 167, 163, 159, 155, 151, 147, 143, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3][i]?.getD 0
private def selected2562 (i : ℕ) : ℕ := rowCredit 264 2562 2563 1248 (min 243 (prefix2562 i)) i

private theorem chunk2562_0 : ((List.range' 0 4).map selected2562).sum=24709236484 := by
  decide +kernel

private theorem paid2562_4 : (∑ i∈Ico 0 4,selected2562 i)=24709236484 :=
  @UnitPairs282.append_credit selected2562 0 0 4 0 24709236484 (by decide) (by simp only [Ico_self,sum_empty]) chunk2562_0

private theorem chunk2562_4 : ((List.range' 4 4).map selected2562).sum=21223095613 := by
  decide +kernel

private theorem paid2562_8 : (∑ i∈Ico 0 8,selected2562 i)=45932332097 :=
  @UnitPairs282.append_credit selected2562 0 4 4 24709236484 21223095613 (by decide) paid2562_4 chunk2562_4

private theorem chunk2562_8 : ((List.range' 8 4).map selected2562).sum=18046541488 := by
  decide +kernel

private theorem paid2562_12 : (∑ i∈Ico 0 12,selected2562 i)=63978873585 :=
  @UnitPairs282.append_credit selected2562 0 8 4 45932332097 18046541488 (by decide) paid2562_8 chunk2562_8

private theorem chunk2562_12 : ((List.range' 12 4).map selected2562).sum=15165553934 := by
  decide +kernel

private theorem paid2562_16 : (∑ i∈Ico 0 16,selected2562 i)=79144427519 :=
  @UnitPairs282.append_credit selected2562 0 12 4 63978873585 15165553934 (by decide) paid2562_12 chunk2562_12

private theorem chunk2562_16 : ((List.range' 16 4).map selected2562).sum=12568078875 := by
  decide +kernel

private theorem paid2562_20 : (∑ i∈Ico 0 20,selected2562 i)=91712506394 :=
  @UnitPairs282.append_credit selected2562 0 16 4 79144427519 12568078875 (by decide) paid2562_16 chunk2562_16

private theorem chunk2562_20 : ((List.range' 20 4).map selected2562).sum=10242024876 := by
  decide +kernel

private theorem paid2562_24 : (∑ i∈Ico 0 24,selected2562 i)=101954531270 :=
  @UnitPairs282.append_credit selected2562 0 20 4 91712506394 10242024876 (by decide) paid2562_20 chunk2562_20

private theorem chunk2562_24 : ((List.range' 24 4).map selected2562).sum=8176839962 := by
  decide +kernel

private theorem paid2562_28 : (∑ i∈Ico 0 28,selected2562 i)=110131371232 :=
  @UnitPairs282.append_credit selected2562 0 24 4 101954531270 8176839962 (by decide) paid2562_24 chunk2562_24

private theorem chunk2562_28 : ((List.range' 28 4).map selected2562).sum=6362767012 := by
  decide +kernel

private theorem paid2562_32 : (∑ i∈Ico 0 32,selected2562 i)=116494138244 :=
  @UnitPairs282.append_credit selected2562 0 28 4 110131371232 6362767012 (by decide) paid2562_28 chunk2562_28

private theorem chunk2562_32 : ((List.range' 32 4).map selected2562).sum=4791289333 := by
  decide +kernel

private theorem paid2562_36 : (∑ i∈Ico 0 36,selected2562 i)=121285427577 :=
  @UnitPairs282.append_credit selected2562 0 32 4 116494138244 4791289333 (by decide) paid2562_32 chunk2562_32

private theorem chunk2562_36 : ((List.range' 36 4).map selected2562).sum=3454178760 := by
  decide +kernel

private theorem paid2562_40 : (∑ i∈Ico 0 40,selected2562 i)=124739606337 :=
  @UnitPairs282.append_credit selected2562 0 36 4 121285427577 3454178760 (by decide) paid2562_36 chunk2562_36

private theorem chunk2562_40 : ((List.range' 40 4).map selected2562).sum=2344550875 := by
  decide +kernel

private theorem paid2562_44 : (∑ i∈Ico 0 44,selected2562 i)=127084157212 :=
  @UnitPairs282.append_credit selected2562 0 40 4 124739606337 2344550875 (by decide) paid2562_40 chunk2562_40

private theorem chunk2562_44 : ((List.range' 44 4).map selected2562).sum=1456099747 := by
  decide +kernel

private theorem paid2562_48 : (∑ i∈Ico 0 48,selected2562 i)=128540256959 :=
  @UnitPairs282.append_credit selected2562 0 44 4 127084157212 1456099747 (by decide) paid2562_44 chunk2562_44

private theorem chunk2562_48 : ((List.range' 48 4).map selected2562).sum=783201057 := by
  decide +kernel

private theorem paid2562_52 : (∑ i∈Ico 0 52,selected2562 i)=129323458016 :=
  @UnitPairs282.append_credit selected2562 0 48 4 128540256959 783201057 (by decide) paid2562_48 chunk2562_48

private theorem chunk2562_52 : ((List.range' 52 4).map selected2562).sum=321122566 := by
  decide +kernel

private theorem paid2562_56 : (∑ i∈Ico 0 56,selected2562 i)=129644580582 :=
  @UnitPairs282.append_credit selected2562 0 52 4 129323458016 321122566 (by decide) paid2562_52 chunk2562_52

private theorem chunk2562_56 : ((List.range' 56 4).map selected2562).sum=65779203 := by
  decide +kernel

private theorem paid2562_60 : (∑ i∈Ico 0 60,selected2562 i)=129710359785 :=
  @UnitPairs282.append_credit selected2562 0 56 4 129644580582 65779203 (by decide) paid2562_56 chunk2562_56

private theorem chunk2562_60 : ((List.range' 60 1).map selected2562).sum=445619 := by
  decide +kernel

private theorem paid2562_61 : (∑ i∈Ico 0 61,selected2562 i)=129710805404 :=
  @UnitPairs282.append_credit selected2562 0 60 1 129710359785 445619 (by decide) paid2562_60 chunk2562_60

theorem refund2562 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2562≤((n+1)^2-1)^4) (higher : 2563≤J) :
    (129710805404:ℝ)*1248*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1248 m :=
  @refund_from_read n A 264 2562 2563 J 1248 61 243 129710805404 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2562 2563 1248 61 243 prefix2562
      change (∑ i∈Ico 0 61,selected2562 i) ≤ _ at bound
      rwa [paid2562_61] at bound)

#print axioms refund2562

private def prefix2564 (i : ℕ) : ℕ := #[244, 240, 236, 232, 228, 224, 220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4][i]?.getD 0
private def selected2564 (i : ℕ) : ℕ := rowCredit 264 2564 2565 1248 (min 244 (prefix2564 i)) i

private theorem chunk2564_0 : ((List.range' 0 4).map selected2564).sum=24911686229 := by
  decide +kernel

private theorem paid2564_4 : (∑ i∈Ico 0 4,selected2564 i)=24911686229 :=
  @UnitPairs282.append_credit selected2564 0 0 4 0 24911686229 (by decide) (by simp only [Ico_self,sum_empty]) chunk2564_0

private theorem chunk2564_4 : ((List.range' 4 4).map selected2564).sum=21409772424 := by
  decide +kernel

private theorem paid2564_8 : (∑ i∈Ico 0 8,selected2564 i)=46321458653 :=
  @UnitPairs282.append_credit selected2564 0 4 4 24911686229 21409772424 (by decide) paid2564_4 chunk2564_4

private theorem chunk2564_8 : ((List.range' 8 4).map selected2564).sum=18217887500 := by
  decide +kernel

private theorem paid2564_12 : (∑ i∈Ico 0 12,selected2564 i)=64539346153 :=
  @UnitPairs282.append_credit selected2564 0 8 4 46321458653 18217887500 (by decide) paid2564_8 chunk2564_8

private theorem chunk2564_12 : ((List.range' 12 4).map selected2564).sum=15321973943 := by
  decide +kernel

private theorem paid2564_16 : (∑ i∈Ico 0 16,selected2564 i)=79861320096 :=
  @UnitPairs282.append_credit selected2564 0 12 4 64539346153 15321973943 (by decide) paid2564_12 chunk2564_12

private theorem chunk2564_16 : ((List.range' 16 4).map selected2564).sum=12709950323 := by
  decide +kernel

private theorem paid2564_20 : (∑ i∈Ico 0 20,selected2564 i)=92571270419 :=
  @UnitPairs282.append_credit selected2564 0 16 4 79861320096 12709950323 (by decide) paid2564_16 chunk2564_16

private theorem chunk2564_20 : ((List.range' 20 4).map selected2564).sum=10369687904 := by
  decide +kernel

private theorem paid2564_24 : (∑ i∈Ico 0 24,selected2564 i)=102940958323 :=
  @UnitPairs282.append_credit selected2564 0 20 4 92571270419 10369687904 (by decide) paid2564_20 chunk2564_20

private theorem chunk2564_24 : ((List.range' 24 4).map selected2564).sum=8290603056 := by
  decide +kernel

private theorem paid2564_28 : (∑ i∈Ico 0 28,selected2564 i)=111231561379 :=
  @UnitPairs282.append_credit selected2564 0 24 4 102940958323 8290603056 (by decide) paid2564_24 chunk2564_24

private theorem chunk2564_28 : ((List.range' 28 4).map selected2564).sum=6462905524 := by
  decide +kernel

private theorem paid2564_32 : (∑ i∈Ico 0 32,selected2564 i)=117694466903 :=
  @UnitPairs282.append_credit selected2564 0 28 4 111231561379 6462905524 (by decide) paid2564_28 chunk2564_28

private theorem chunk2564_32 : ((List.range' 32 4).map selected2564).sum=4878051476 := by
  decide +kernel

private theorem paid2564_36 : (∑ i∈Ico 0 36,selected2564 i)=122572518379 :=
  @UnitPairs282.append_credit selected2564 0 32 4 117694466903 4878051476 (by decide) paid2564_32 chunk2564_32

private theorem chunk2564_36 : ((List.range' 36 4).map selected2564).sum=3527776181 := by
  decide +kernel

private theorem paid2564_40 : (∑ i∈Ico 0 40,selected2564 i)=126100294560 :=
  @UnitPairs282.append_credit selected2564 0 36 4 122572518379 3527776181 (by decide) paid2564_36 chunk2564_36

private theorem chunk2564_40 : ((List.range' 40 4).map selected2564).sum=2405167329 := by
  decide +kernel

private theorem paid2564_44 : (∑ i∈Ico 0 44,selected2564 i)=128505461889 :=
  @UnitPairs282.append_credit selected2564 0 40 4 126100294560 2405167329 (by decide) paid2564_40 chunk2564_40

private theorem chunk2564_44 : ((List.range' 44 4).map selected2564).sum=1503888137 := by
  decide +kernel

private theorem paid2564_48 : (∑ i∈Ico 0 48,selected2564 i)=130009350026 :=
  @UnitPairs282.append_credit selected2564 0 44 4 128505461889 1503888137 (by decide) paid2564_44 chunk2564_44

private theorem chunk2564_48 : ((List.range' 48 4).map selected2564).sum=818279793 := by
  decide +kernel

private theorem paid2564_52 : (∑ i∈Ico 0 52,selected2564 i)=130827629819 :=
  @UnitPairs282.append_credit selected2564 0 48 4 130009350026 818279793 (by decide) paid2564_48 chunk2564_48

private theorem chunk2564_52 : ((List.range' 52 4).map selected2564).sum=343579100 := by
  decide +kernel

private theorem paid2564_56 : (∑ i∈Ico 0 56,selected2564 i)=131171208919 :=
  @UnitPairs282.append_credit selected2564 0 52 4 130827629819 343579100 (by decide) paid2564_52 chunk2564_52

private theorem chunk2564_56 : ((List.range' 56 4).map selected2564).sum=75666565 := by
  decide +kernel

private theorem paid2564_60 : (∑ i∈Ico 0 60,selected2564 i)=131246875484 :=
  @UnitPairs282.append_credit selected2564 0 56 4 131171208919 75666565 (by decide) paid2564_56 chunk2564_56

private theorem chunk2564_60 : ((List.range' 60 1).map selected2564).sum=956397 := by
  decide +kernel

private theorem paid2564_61 : (∑ i∈Ico 0 61,selected2564 i)=131247831881 :=
  @UnitPairs282.append_credit selected2564 0 60 1 131246875484 956397 (by decide) paid2564_60 chunk2564_60

theorem refund2564 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2564≤((n+1)^2-1)^4) (higher : 2565≤J) :
    (131247831881:ℝ)*1248*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1248 m :=
  @refund_from_read n A 264 2564 2565 J 1248 61 244 131247831881 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2564 2565 1248 61 244 prefix2564
      change (∑ i∈Ico 0 61,selected2564 i) ≤ _ at bound
      rwa [paid2564_61] at bound)

#print axioms refund2564

end OppermannP2.D9Terminal.H638Sharp
