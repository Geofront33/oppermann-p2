import OppermannP2.Analytic.D9UnitPairsEarly

/-! Sparse unit cofactor refunds for a weighted opening. -/

namespace OppermannP2.D9Terminal.H610Sharp

open Finset SievePointwise FineD9 UnitPairsEarly
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2440 (i : ℕ) : ℕ := #[214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 14, 10, 6, 2][i]?.getD 0
private def selected2440 (i : ℕ) : ℕ := rowCredit 256 2440 2441 1193 (min 214 (prefix2440 i)) i

private theorem chunk2440_0 : ((List.range' 0 4).map selected2440).sum=21808031915 := by
  decide +kernel

private theorem paid2440_4 : (∑ i∈Ico 0 4,selected2440 i)=21808031915 :=
  @UnitPairs282.append_credit selected2440 0 0 4 0 21808031915 (by decide) (by simp only [Ico_self,sum_empty]) chunk2440_0

private theorem chunk2440_4 : ((List.range' 4 4).map selected2440).sum=18355364929 := by
  decide +kernel

private theorem paid2440_8 : (∑ i∈Ico 0 8,selected2440 i)=40163396844 :=
  @UnitPairs282.append_credit selected2440 0 4 4 21808031915 18355364929 (by decide) paid2440_4 chunk2440_4

private theorem chunk2440_8 : ((List.range' 8 4).map selected2440).sum=15242749137 := by
  decide +kernel

private theorem paid2440_12 : (∑ i∈Ico 0 12,selected2440 i)=55406145981 :=
  @UnitPairs282.append_credit selected2440 0 8 4 40163396844 15242749137 (by decide) paid2440_8 chunk2440_8

private theorem chunk2440_12 : ((List.range' 12 4).map selected2440).sum=12455836156 := by
  decide +kernel

private theorem paid2440_16 : (∑ i∈Ico 0 16,selected2440 i)=67861982137 :=
  @UnitPairs282.append_credit selected2440 0 12 4 55406145981 12455836156 (by decide) paid2440_12 chunk2440_12

private theorem chunk2440_16 : ((List.range' 16 4).map selected2440).sum=9980228799 := by
  decide +kernel

private theorem paid2440_20 : (∑ i∈Ico 0 20,selected2440 i)=77842210936 :=
  @UnitPairs282.append_credit selected2440 0 16 4 67861982137 9980228799 (by decide) paid2440_16 chunk2440_16

private theorem chunk2440_20 : ((List.range' 20 4).map selected2440).sum=7803325242 := by
  decide +kernel

private theorem paid2440_24 : (∑ i∈Ico 0 24,selected2440 i)=85645536178 :=
  @UnitPairs282.append_credit selected2440 0 20 4 77842210936 7803325242 (by decide) paid2440_20 chunk2440_20

private theorem chunk2440_24 : ((List.range' 24 4).map selected2440).sum=5914113104 := by
  decide +kernel

private theorem paid2440_28 : (∑ i∈Ico 0 28,selected2440 i)=91559649282 :=
  @UnitPairs282.append_credit selected2440 0 24 4 85645536178 5914113104 (by decide) paid2440_24 chunk2440_24

private theorem chunk2440_28 : ((List.range' 28 4).map selected2440).sum=4302108976 := by
  decide +kernel

private theorem paid2440_32 : (∑ i∈Ico 0 32,selected2440 i)=95861758258 :=
  @UnitPairs282.append_credit selected2440 0 28 4 91559649282 4302108976 (by decide) paid2440_28 chunk2440_28

private theorem chunk2440_32 : ((List.range' 32 4).map selected2440).sum=2958202299 := by
  decide +kernel

private theorem paid2440_36 : (∑ i∈Ico 0 36,selected2440 i)=98819960557 :=
  @UnitPairs282.append_credit selected2440 0 32 4 95861758258 2958202299 (by decide) paid2440_32 chunk2440_32

private theorem chunk2440_36 : ((List.range' 36 4).map selected2440).sum=1874237733 := by
  decide +kernel

private theorem paid2440_40 : (∑ i∈Ico 0 40,selected2440 i)=100694198290 :=
  @UnitPairs282.append_credit selected2440 0 36 4 98819960557 1874237733 (by decide) paid2440_36 chunk2440_36

private theorem chunk2440_40 : ((List.range' 40 4).map selected2440).sum=1043138729 := by
  decide +kernel

private theorem paid2440_44 : (∑ i∈Ico 0 44,selected2440 i)=101737337019 :=
  @UnitPairs282.append_credit selected2440 0 40 4 100694198290 1043138729 (by decide) paid2440_40 chunk2440_40

private theorem chunk2440_44 : ((List.range' 44 4).map selected2440).sum=458637175 := by
  decide +kernel

private theorem paid2440_48 : (∑ i∈Ico 0 48,selected2440 i)=102195974194 :=
  @UnitPairs282.append_credit selected2440 0 44 4 101737337019 458637175 (by decide) paid2440_44 chunk2440_44

private theorem chunk2440_48 : ((List.range' 48 4).map selected2440).sum=115534000 := by
  decide +kernel

private theorem paid2440_52 : (∑ i∈Ico 0 52,selected2440 i)=102311508194 :=
  @UnitPairs282.append_credit selected2440 0 48 4 102195974194 115534000 (by decide) paid2440_48 chunk2440_48

private theorem chunk2440_52 : ((List.range' 52 2).map selected2440).sum=3324648 := by
  decide +kernel

private theorem paid2440_54 : (∑ i∈Ico 0 54,selected2440 i)=102314832842 :=
  @UnitPairs282.append_credit selected2440 0 52 2 102311508194 3324648 (by decide) paid2440_52 chunk2440_52

theorem refund2440 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2440≤((n+1)^2-1)^4) (higher : 2441≤J) :
    (102314832842:ℝ)*1193*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1193 m :=
  @refund_from_read n A 256 2440 2441 J 1193 54 214 102314832842 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2440 2441 1193 54 214 prefix2440
      change (∑ i∈Ico 0 54,selected2440 i) ≤ _ at bound
      rwa [paid2440_54] at bound)

#print axioms refund2440

private def prefix2442 (i : ℕ) : ℕ := #[215, 211, 207, 203, 199, 195, 191, 187, 183, 179, 175, 171, 167, 163, 159, 155, 151, 147, 143, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3][i]?.getD 0
private def selected2442 (i : ℕ) : ℕ := rowCredit 256 2442 2443 1193 (min 215 (prefix2442 i)) i

private theorem chunk2442_0 : ((List.range' 0 4).map selected2442).sum=22012264028 := by
  decide +kernel

private theorem paid2442_4 : (∑ i∈Ico 0 4,selected2442 i)=22012264028 :=
  @UnitPairs282.append_credit selected2442 0 0 4 0 22012264028 (by decide) (by simp only [Ico_self,sum_empty]) chunk2442_0

private theorem chunk2442_4 : ((List.range' 4 4).map selected2442).sum=18541815038 := by
  decide +kernel

private theorem paid2442_8 : (∑ i∈Ico 0 8,selected2442 i)=40554079066 :=
  @UnitPairs282.append_credit selected2442 0 4 4 22012264028 18541815038 (by decide) paid2442_4 chunk2442_4

private theorem chunk2442_8 : ((List.range' 8 4).map selected2442).sum=15411907277 := by
  decide +kernel

private theorem paid2442_12 : (∑ i∈Ico 0 12,selected2442 i)=55965986343 :=
  @UnitPairs282.append_credit selected2442 0 8 4 40554079066 15411907277 (by decide) paid2442_8 chunk2442_8

private theorem chunk2442_12 : ((List.range' 12 4).map selected2442).sum=12608158031 := by
  decide +kernel

private theorem paid2442_16 : (∑ i∈Ico 0 16,selected2442 i)=68574144374 :=
  @UnitPairs282.append_credit selected2442 0 12 4 55965986343 12608158031 (by decide) paid2442_12 chunk2442_12

private theorem chunk2442_16 : ((List.range' 16 4).map selected2442).sum=10116122235 := by
  decide +kernel

private theorem paid2442_20 : (∑ i∈Ico 0 20,selected2442 i)=78690266609 :=
  @UnitPairs282.append_credit selected2442 0 16 4 68574144374 10116122235 (by decide) paid2442_16 chunk2442_16

private theorem chunk2442_20 : ((List.range' 20 4).map selected2442).sum=7923155543 := by
  decide +kernel

private theorem paid2442_24 : (∑ i∈Ico 0 24,selected2442 i)=86613422152 :=
  @UnitPairs282.append_credit selected2442 0 20 4 78690266609 7923155543 (by decide) paid2442_20 chunk2442_20

private theorem chunk2442_24 : ((List.range' 24 4).map selected2442).sum=6018210322 := by
  decide +kernel

private theorem paid2442_28 : (∑ i∈Ico 0 28,selected2442 i)=92631632474 :=
  @UnitPairs282.append_credit selected2442 0 24 4 86613422152 6018210322 (by decide) paid2442_24 chunk2442_24

private theorem chunk2442_28 : ((List.range' 28 4).map selected2442).sum=4390759860 := by
  decide +kernel

private theorem paid2442_32 : (∑ i∈Ico 0 32,selected2442 i)=97022392334 :=
  @UnitPairs282.append_credit selected2442 0 28 4 92631632474 4390759860 (by decide) paid2442_28 chunk2442_28

private theorem chunk2442_32 : ((List.range' 32 4).map selected2442).sum=3031654279 := by
  decide +kernel

private theorem paid2442_36 : (∑ i∈Ico 0 36,selected2442 i)=100054046613 :=
  @UnitPairs282.append_credit selected2442 0 32 4 97022392334 3031654279 (by decide) paid2442_32 chunk2442_32

private theorem chunk2442_36 : ((List.range' 36 4).map selected2442).sum=1932697431 := by
  decide +kernel

private theorem paid2442_40 : (∑ i∈Ico 0 40,selected2442 i)=101986744044 :=
  @UnitPairs282.append_credit selected2442 0 36 4 100054046613 1932697431 (by decide) paid2442_36 chunk2442_36

private theorem chunk2442_40 : ((List.range' 40 4).map selected2442).sum=1086774644 := by
  decide +kernel

private theorem paid2442_44 : (∑ i∈Ico 0 44,selected2442 i)=103073518688 :=
  @UnitPairs282.append_credit selected2442 0 40 4 101986744044 1086774644 (by decide) paid2442_40 chunk2442_40

private theorem chunk2442_44 : ((List.range' 44 4).map selected2442).sum=487573602 := by
  decide +kernel

private theorem paid2442_48 : (∑ i∈Ico 0 48,selected2442 i)=103561092290 :=
  @UnitPairs282.append_credit selected2442 0 44 4 103073518688 487573602 (by decide) paid2442_44 chunk2442_44

private theorem chunk2442_48 : ((List.range' 48 4).map selected2442).sum=129854798 := by
  decide +kernel

private theorem paid2442_52 : (∑ i∈Ico 0 52,selected2442 i)=103690947088 :=
  @UnitPairs282.append_credit selected2442 0 48 4 103561092290 129854798 (by decide) paid2442_48 chunk2442_48

private theorem chunk2442_52 : ((List.range' 52 2).map selected2442).sum=5018375 := by
  decide +kernel

private theorem paid2442_54 : (∑ i∈Ico 0 54,selected2442 i)=103695965463 :=
  @UnitPairs282.append_credit selected2442 0 52 2 103690947088 5018375 (by decide) paid2442_52 chunk2442_52

theorem refund2442 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2442≤((n+1)^2-1)^4) (higher : 2443≤J) :
    (103695965463:ℝ)*1193*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1193 m :=
  @refund_from_read n A 256 2442 2443 J 1193 54 215 103695965463 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2442 2443 1193 54 215 prefix2442
      change (∑ i∈Ico 0 54,selected2442 i) ≤ _ at bound
      rwa [paid2442_54] at bound)

#print axioms refund2442

private def prefix2444 (i : ℕ) : ℕ := #[216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4][i]?.getD 0
private def selected2444 (i : ℕ) : ℕ := rowCredit 256 2444 2445 1193 (min 216 (prefix2444 i)) i

private theorem chunk2444_0 : ((List.range' 0 4).map selected2444).sum=22217328383 := by
  decide +kernel

private theorem paid2444_4 : (∑ i∈Ico 0 4,selected2444 i)=22217328383 :=
  @UnitPairs282.append_credit selected2444 0 0 4 0 22217328383 (by decide) (by simp only [Ico_self,sum_empty]) chunk2444_0

private theorem chunk2444_4 : ((List.range' 4 4).map selected2444).sum=18729100140 := by
  decide +kernel

private theorem paid2444_8 : (∑ i∈Ico 0 8,selected2444 i)=40946428523 :=
  @UnitPairs282.append_credit selected2444 0 4 4 22217328383 18729100140 (by decide) paid2444_4 chunk2444_4

private theorem chunk2444_8 : ((List.range' 8 4).map selected2444).sum=15581903317 := by
  decide +kernel

private theorem paid2444_12 : (∑ i∈Ico 0 12,selected2444 i)=56528331840 :=
  @UnitPairs282.append_credit selected2444 0 8 4 40946428523 15581903317 (by decide) paid2444_8 chunk2444_8

private theorem chunk2444_12 : ((List.range' 12 4).map selected2444).sum=12761320975 := by
  decide +kernel

private theorem paid2444_16 : (∑ i∈Ico 0 16,selected2444 i)=69289652815 :=
  @UnitPairs282.append_credit selected2444 0 12 4 56528331840 12761320975 (by decide) paid2444_12 chunk2444_12

private theorem chunk2444_16 : ((List.range' 16 4).map selected2444).sum=10252860280 := by
  decide +kernel

private theorem paid2444_20 : (∑ i∈Ico 0 20,selected2444 i)=79542513095 :=
  @UnitPairs282.append_credit selected2444 0 16 4 69289652815 10252860280 (by decide) paid2444_16 chunk2444_16

private theorem chunk2444_20 : ((List.range' 20 4).map selected2444).sum=8043834355 := by
  decide +kernel

private theorem paid2444_24 : (∑ i∈Ico 0 24,selected2444 i)=87586347450 :=
  @UnitPairs282.append_credit selected2444 0 20 4 79542513095 8043834355 (by decide) paid2444_20 chunk2444_20

private theorem chunk2444_24 : ((List.range' 24 4).map selected2444).sum=6123160528 := by
  decide +kernel

private theorem paid2444_28 : (∑ i∈Ico 0 28,selected2444 i)=93709507978 :=
  @UnitPairs282.append_credit selected2444 0 24 4 87586347450 6123160528 (by decide) paid2444_24 chunk2444_24

private theorem chunk2444_28 : ((List.range' 28 4).map selected2444).sum=4480268797 := by
  decide +kernel

private theorem paid2444_32 : (∑ i∈Ico 0 32,selected2444 i)=98189776775 :=
  @UnitPairs282.append_credit selected2444 0 28 4 93709507978 4480268797 (by decide) paid2444_28 chunk2444_28

private theorem chunk2444_32 : ((List.range' 32 4).map selected2444).sum=3105970062 := by
  decide +kernel

private theorem paid2444_36 : (∑ i∈Ico 0 36,selected2444 i)=101295746837 :=
  @UnitPairs282.append_credit selected2444 0 32 4 98189776775 3105970062 (by decide) paid2444_32 chunk2444_32

private theorem chunk2444_36 : ((List.range' 36 4).map selected2444).sum=1992027565 := by
  decide +kernel

private theorem paid2444_40 : (∑ i∈Ico 0 40,selected2444 i)=103287774402 :=
  @UnitPairs282.append_credit selected2444 0 36 4 101295746837 1992027565 (by decide) paid2444_36 chunk2444_36

private theorem chunk2444_40 : ((List.range' 40 4).map selected2444).sum=1131288601 := by
  decide +kernel

private theorem paid2444_44 : (∑ i∈Ico 0 44,selected2444 i)=104419063003 :=
  @UnitPairs282.append_credit selected2444 0 40 4 103287774402 1131288601 (by decide) paid2444_40 chunk2444_40

private theorem chunk2444_44 : ((List.range' 44 4).map selected2444).sum=517396798 := by
  decide +kernel

private theorem paid2444_48 : (∑ i∈Ico 0 48,selected2444 i)=104936459801 :=
  @UnitPairs282.append_credit selected2444 0 44 4 104419063003 517396798 (by decide) paid2444_44 chunk2444_44

private theorem chunk2444_48 : ((List.range' 48 4).map selected2444).sum=145072409 := by
  decide +kernel

private theorem paid2444_52 : (∑ i∈Ico 0 52,selected2444 i)=105081532210 :=
  @UnitPairs282.append_credit selected2444 0 48 4 104936459801 145072409 (by decide) paid2444_48 chunk2444_48

private theorem chunk2444_52 : ((List.range' 52 2).map selected2444).sum=7164752 := by
  decide +kernel

private theorem paid2444_54 : (∑ i∈Ico 0 54,selected2444 i)=105088696962 :=
  @UnitPairs282.append_credit selected2444 0 52 2 105081532210 7164752 (by decide) paid2444_52 chunk2444_52

theorem refund2444 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2444≤((n+1)^2-1)^4) (higher : 2445≤J) :
    (105088696962:ℝ)*1193*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1193 m :=
  @refund_from_read n A 256 2444 2445 J 1193 54 216 105088696962 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2444 2445 1193 54 216 prefix2444
      change (∑ i∈Ico 0 54,selected2444 i) ≤ _ at bound
      rwa [paid2444_54] at bound)

#print axioms refund2444

private def prefix2446 (i : ℕ) : ℕ := #[217, 213, 209, 205, 201, 197, 193, 189, 185, 181, 177, 173, 169, 165, 161, 157, 153, 149, 145, 141, 137, 133, 129, 125, 121, 117, 113, 109, 105, 101, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1][i]?.getD 0
private def selected2446 (i : ℕ) : ℕ := rowCredit 256 2446 2447 1193 (min 217 (prefix2446 i)) i

private theorem chunk2446_0 : ((List.range' 0 4).map selected2446).sum=22423222958 := by
  decide +kernel

private theorem paid2446_4 : (∑ i∈Ico 0 4,selected2446 i)=22423222958 :=
  @UnitPairs282.append_credit selected2446 0 0 4 0 22423222958 (by decide) (by simp only [Ico_self,sum_empty]) chunk2446_0

private theorem chunk2446_4 : ((List.range' 4 4).map selected2446).sum=18917218248 := by
  decide +kernel

private theorem paid2446_8 : (∑ i∈Ico 0 8,selected2446 i)=41340441206 :=
  @UnitPairs282.append_credit selected2446 0 4 4 22423222958 18917218248 (by decide) paid2446_4 chunk2446_4

private theorem chunk2446_8 : ((List.range' 8 4).map selected2446).sum=15752735359 := by
  decide +kernel

private theorem paid2446_12 : (∑ i∈Ico 0 12,selected2446 i)=57093176565 :=
  @UnitPairs282.append_credit selected2446 0 8 4 41340441206 15752735359 (by decide) paid2446_8 chunk2446_8

private theorem chunk2446_12 : ((List.range' 12 4).map selected2446).sum=12915323156 := by
  decide +kernel

private theorem paid2446_16 : (∑ i∈Ico 0 16,selected2446 i)=70008499721 :=
  @UnitPairs282.append_credit selected2446 0 12 4 57093176565 12915323156 (by decide) paid2446_12 chunk2446_12

private theorem chunk2446_16 : ((List.range' 16 4).map selected2446).sum=10390441120 := by
  decide +kernel

private theorem paid2446_20 : (∑ i∈Ico 0 20,selected2446 i)=80398940841 :=
  @UnitPairs282.append_credit selected2446 0 16 4 70008499721 10390441120 (by decide) paid2446_16 chunk2446_16

private theorem chunk2446_20 : ((List.range' 20 4).map selected2446).sum=8165359930 := by
  decide +kernel

private theorem paid2446_24 : (∑ i∈Ico 0 24,selected2446 i)=88564300771 :=
  @UnitPairs282.append_credit selected2446 0 20 4 80398940841 8165359930 (by decide) paid2446_20 chunk2446_20

private theorem chunk2446_24 : ((List.range' 24 4).map selected2446).sum=6228961974 := by
  decide +kernel

private theorem paid2446_28 : (∑ i∈Ico 0 28,selected2446 i)=94793262745 :=
  @UnitPairs282.append_credit selected2446 0 24 4 88564300771 6228961974 (by decide) paid2446_24 chunk2446_24

private theorem chunk2446_28 : ((List.range' 28 4).map selected2446).sum=4570634069 := by
  decide +kernel

private theorem paid2446_32 : (∑ i∈Ico 0 32,selected2446 i)=99363896814 :=
  @UnitPairs282.append_credit selected2446 0 28 4 94793262745 4570634069 (by decide) paid2446_28 chunk2446_28

private theorem chunk2446_32 : ((List.range' 32 4).map selected2446).sum=3181147993 := by
  decide +kernel

private theorem paid2446_36 : (∑ i∈Ico 0 36,selected2446 i)=102545044807 :=
  @UnitPairs282.append_credit selected2446 0 32 4 99363896814 3181147993 (by decide) paid2446_32 chunk2446_32

private theorem chunk2446_36 : ((List.range' 36 4).map selected2446).sum=2052226473 := by
  decide +kernel

private theorem paid2446_40 : (∑ i∈Ico 0 40,selected2446 i)=104597271280 :=
  @UnitPairs282.append_credit selected2446 0 36 4 102545044807 2052226473 (by decide) paid2446_36 chunk2446_36

private theorem chunk2446_40 : ((List.range' 40 4).map selected2446).sum=1176678980 := by
  decide +kernel

private theorem paid2446_44 : (∑ i∈Ico 0 44,selected2446 i)=105773950260 :=
  @UnitPairs282.append_credit selected2446 0 40 4 104597271280 1176678980 (by decide) paid2446_40 chunk2446_40

private theorem chunk2446_44 : ((List.range' 44 4).map selected2446).sum=548105179 := by
  decide +kernel

private theorem paid2446_48 : (∑ i∈Ico 0 48,selected2446 i)=106322055439 :=
  @UnitPairs282.append_credit selected2446 0 44 4 105773950260 548105179 (by decide) paid2446_44 chunk2446_44

private theorem chunk2446_48 : ((List.range' 48 4).map selected2446).sum=161185271 := by
  decide +kernel

private theorem paid2446_52 : (∑ i∈Ico 0 52,selected2446 i)=106483240710 :=
  @UnitPairs282.append_credit selected2446 0 48 4 106322055439 161185271 (by decide) paid2446_48 chunk2446_48

private theorem chunk2446_52 : ((List.range' 52 3).map selected2446).sum=9787436 := by
  decide +kernel

private theorem paid2446_55 : (∑ i∈Ico 0 55,selected2446 i)=106493028146 :=
  @UnitPairs282.append_credit selected2446 0 52 3 106483240710 9787436 (by decide) paid2446_52 chunk2446_52

theorem refund2446 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2446≤((n+1)^2-1)^4) (higher : 2447≤J) :
    (106493028146:ℝ)*1193*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1193 m :=
  @refund_from_read n A 256 2446 2447 J 1193 55 217 106493028146 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2446 2447 1193 55 217 prefix2446
      change (∑ i∈Ico 0 55,selected2446 i) ≤ _ at bound
      rwa [paid2446_55] at bound)

#print axioms refund2446

end OppermannP2.D9Terminal.H610Sharp
