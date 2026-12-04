import OppermannP2.Analytic.D9UnitPairsEarly

/-! Sparse unit cofactor refunds for a weighted opening. -/

namespace OppermannP2.D9Terminal.H604HalfShifted

open Finset SievePointwise FineD9 UnitPairsEarly
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2418 (i : ℕ) : ℕ := #[203, 199, 195, 191, 187, 183, 179, 175, 171, 167, 163, 159, 155, 151, 147, 143, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3][i]?.getD 0
private def selected2418 (i : ℕ) : ℕ := rowCredit 256 2418 2419 1181 (min 203 (prefix2418 i)) i

private theorem chunk2418_0 : ((List.range' 0 4).map selected2418).sum=20185845637 := by
  decide +kernel

private theorem paid2418_4 : (∑ i∈Ico 0 4,selected2418 i)=20185845637 :=
  @UnitPairs282.append_credit selected2418 0 0 4 0 20185845637 (by decide) (by simp only [Ico_self,sum_empty]) chunk2418_0

private theorem chunk2418_4 : ((List.range' 4 4).map selected2418).sum=16835776602 := by
  decide +kernel

private theorem paid2418_8 : (∑ i∈Ico 0 8,selected2418 i)=37021622239 :=
  @UnitPairs282.append_credit selected2418 0 4 4 20185845637 16835776602 (by decide) paid2418_4 chunk2418_4

private theorem chunk2418_8 : ((List.range' 8 4).map selected2418).sum=13829637389 := by
  decide +kernel

private theorem paid2418_12 : (∑ i∈Ico 0 12,selected2418 i)=50851259628 :=
  @UnitPairs282.append_credit selected2418 0 8 4 37021622239 13829637389 (by decide) paid2418_8 chunk2418_8

private theorem chunk2418_12 : ((List.range' 12 4).map selected2418).sum=11153130167 := by
  decide +kernel

private theorem paid2418_16 : (∑ i∈Ico 0 16,selected2418 i)=62004389795 :=
  @UnitPairs282.append_credit selected2418 0 12 4 50851259628 11153130167 (by decide) paid2418_12 chunk2418_12

private theorem chunk2418_16 : ((List.range' 16 4).map selected2418).sum=8792052121 := by
  decide +kernel

private theorem paid2418_20 : (∑ i∈Ico 0 20,selected2418 i)=70796441916 :=
  @UnitPairs282.append_credit selected2418 0 16 4 62004389795 8792052121 (by decide) paid2418_16 chunk2418_16

private theorem chunk2418_20 : ((List.range' 20 4).map selected2418).sum=6733987091 := by
  decide +kernel

private theorem paid2418_24 : (∑ i∈Ico 0 24,selected2418 i)=77530429007 :=
  @UnitPairs282.append_credit selected2418 0 20 4 70796441916 6733987091 (by decide) paid2418_20 chunk2418_20

private theorem chunk2418_24 : ((List.range' 24 4).map selected2418).sum=4968072437 := by
  decide +kernel

private theorem paid2418_28 : (∑ i∈Ico 0 28,selected2418 i)=82498501444 :=
  @UnitPairs282.append_credit selected2418 0 24 4 77530429007 4968072437 (by decide) paid2418_24 chunk2418_24

private theorem chunk2418_28 : ((List.range' 28 4).map selected2418).sum=3484077624 := by
  decide +kernel

private theorem paid2418_32 : (∑ i∈Ico 0 32,selected2418 i)=85982579068 :=
  @UnitPairs282.append_credit selected2418 0 28 4 82498501444 3484077624 (by decide) paid2418_28 chunk2418_28

private theorem chunk2418_32 : ((List.range' 32 4).map selected2418).sum=2273139721 := by
  decide +kernel

private theorem paid2418_36 : (∑ i∈Ico 0 36,selected2418 i)=88255718789 :=
  @UnitPairs282.append_credit selected2418 0 32 4 85982579068 2273139721 (by decide) paid2418_32 chunk2418_32

private theorem chunk2418_36 : ((List.range' 36 4).map selected2418).sum=1327394289 := by
  decide +kernel

private theorem paid2418_40 : (∑ i∈Ico 0 40,selected2418 i)=89583113078 :=
  @UnitPairs282.append_credit selected2418 0 36 4 88255718789 1327394289 (by decide) paid2418_36 chunk2418_36

private theorem chunk2418_40 : ((List.range' 40 4).map selected2418).sum=640060832 := by
  decide +kernel

private theorem paid2418_44 : (∑ i∈Ico 0 44,selected2418 i)=90223173910 :=
  @UnitPairs282.append_credit selected2418 0 40 4 89583113078 640060832 (by decide) paid2418_40 chunk2418_40

private theorem chunk2418_44 : ((List.range' 44 4).map selected2418).sum=205254168 := by
  decide +kernel

private theorem paid2418_48 : (∑ i∈Ico 0 48,selected2418 i)=90428428078 :=
  @UnitPairs282.append_credit selected2418 0 44 4 90223173910 205254168 (by decide) paid2418_44 chunk2418_44

private theorem chunk2418_48 : ((List.range' 48 3).map selected2418).sum=17764953 := by
  decide +kernel

private theorem paid2418_51 : (∑ i∈Ico 0 51,selected2418 i)=90446193031 :=
  @UnitPairs282.append_credit selected2418 0 48 3 90428428078 17764953 (by decide) paid2418_48 chunk2418_48

theorem refund2418 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2418≤((n+1)^2-1)^4) (higher : 2419≤J) :
    (90446193031:ℝ)*1181*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1181 m :=
  @refund_from_read n A 256 2418 2419 J 1181 51 203 90446193031 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2418 2419 1181 51 203 prefix2418
      change (∑ i∈Ico 0 51,selected2418 i) ≤ _ at bound
      rwa [paid2418_51] at bound)

#print axioms refund2418

private def prefix2420 (i : ℕ) : ℕ := #[204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4][i]?.getD 0
private def selected2420 (i : ℕ) : ℕ := rowCredit 256 2420 2421 1181 (min 204 (prefix2420 i)) i

private theorem chunk2420_0 : ((List.range' 0 4).map selected2420).sum=20385478852 := by
  decide +kernel

private theorem paid2420_4 : (∑ i∈Ico 0 4,selected2420 i)=20385478852 :=
  @UnitPairs282.append_credit selected2420 0 0 4 0 20385478852 (by decide) (by simp only [Ico_self,sum_empty]) chunk2420_0

private theorem chunk2420_4 : ((List.range' 4 4).map selected2420).sum=17017251464 := by
  decide +kernel

private theorem paid2420_8 : (∑ i∈Ico 0 8,selected2420 i)=37402730316 :=
  @UnitPairs282.append_credit selected2420 0 4 4 20385478852 17017251464 (by decide) paid2420_4 chunk2420_4

private theorem chunk2420_8 : ((List.range' 8 4).map selected2420).sum=13993439585 := by
  decide +kernel

private theorem paid2420_12 : (∑ i∈Ico 0 12,selected2420 i)=51396169901 :=
  @UnitPairs282.append_credit selected2420 0 8 4 37402730316 13993439585 (by decide) paid2420_8 chunk2420_8

private theorem chunk2420_12 : ((List.range' 12 4).map selected2420).sum=11299709162 := by
  decide +kernel

private theorem paid2420_16 : (∑ i∈Ico 0 16,selected2420 i)=62695879063 :=
  @UnitPairs282.append_credit selected2420 0 12 4 51396169901 11299709162 (by decide) paid2420_12 chunk2420_12

private theorem chunk2420_16 : ((List.range' 16 4).map selected2420).sum=8921807913 := by
  decide +kernel

private theorem paid2420_20 : (∑ i∈Ico 0 20,selected2420 i)=71617686976 :=
  @UnitPairs282.append_credit selected2420 0 16 4 62695879063 8921807913 (by decide) paid2420_16 chunk2420_16

private theorem chunk2420_20 : ((List.range' 20 4).map selected2420).sum=6847275444 := by
  decide +kernel

private theorem paid2420_24 : (∑ i∈Ico 0 24,selected2420 i)=78464962420 :=
  @UnitPairs282.append_credit selected2420 0 20 4 71617686976 6847275444 (by decide) paid2420_20 chunk2420_20

private theorem chunk2420_24 : ((List.range' 24 4).map selected2420).sum=5065211638 := by
  decide +kernel

private theorem paid2420_28 : (∑ i∈Ico 0 28,selected2420 i)=83530174058 :=
  @UnitPairs282.append_credit selected2420 0 24 4 78464962420 5065211638 (by decide) paid2420_24 chunk2420_24

private theorem chunk2420_28 : ((List.range' 28 4).map selected2420).sum=3565340590 := by
  decide +kernel

private theorem paid2420_32 : (∑ i∈Ico 0 32,selected2420 i)=87095514648 :=
  @UnitPairs282.append_credit selected2420 0 28 4 83530174058 3565340590 (by decide) paid2420_28 chunk2420_28

private theorem chunk2420_32 : ((List.range' 32 4).map selected2420).sum=2338757757 := by
  decide +kernel

private theorem paid2420_36 : (∑ i∈Ico 0 36,selected2420 i)=89434272405 :=
  @UnitPairs282.append_credit selected2420 0 32 4 87095514648 2338757757 (by decide) paid2420_32 chunk2420_32

private theorem chunk2420_36 : ((List.range' 36 4).map selected2420).sum=1377555420 := by
  decide +kernel

private theorem paid2420_40 : (∑ i∈Ico 0 40,selected2420 i)=90811827825 :=
  @UnitPairs282.append_credit selected2420 0 36 4 89434272405 1377555420 (by decide) paid2420_36 chunk2420_36

private theorem chunk2420_40 : ((List.range' 40 4).map selected2420).sum=674911825 := by
  decide +kernel

private theorem paid2420_44 : (∑ i∈Ico 0 44,selected2420 i)=91486739650 :=
  @UnitPairs282.append_credit selected2420 0 40 4 90811827825 674911825 (by decide) paid2420_40 chunk2420_40

private theorem chunk2420_44 : ((List.range' 44 4).map selected2420).sum=224894965 := by
  decide +kernel

private theorem paid2420_48 : (∑ i∈Ico 0 48,selected2420 i)=91711634615 :=
  @UnitPairs282.append_credit selected2420 0 44 4 91486739650 224894965 (by decide) paid2420_44 chunk2420_44

private theorem chunk2420_48 : ((List.range' 48 3).map selected2420).sum=22549320 := by
  decide +kernel

private theorem paid2420_51 : (∑ i∈Ico 0 51,selected2420 i)=91734183935 :=
  @UnitPairs282.append_credit selected2420 0 48 3 91711634615 22549320 (by decide) paid2420_48 chunk2420_48

theorem refund2420 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2420≤((n+1)^2-1)^4) (higher : 2421≤J) :
    (91734183935:ℝ)*1181*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1181 m :=
  @refund_from_read n A 256 2420 2421 J 1181 51 204 91734183935 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2420 2421 1181 51 204 prefix2420
      change (∑ i∈Ico 0 51,selected2420 i) ≤ _ at bound
      rwa [paid2420_51] at bound)

#print axioms refund2420

end OppermannP2.D9Terminal.H604HalfShifted
