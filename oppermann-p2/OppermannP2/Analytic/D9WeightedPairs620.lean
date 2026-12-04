import OppermannP2.Analytic.D9UnitPairsEarly

/-! Sparse unit cofactor refunds for the weighted cutoff-256 opening. -/

namespace OppermannP2.D9Terminal.H620

open Finset SievePointwise FineD9 UnitPairsEarly
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2480 (i : ℕ) : ℕ := #[234, 230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 14, 10, 6, 2][i]?.getD 0
private def selected2480 (i : ℕ) : ℕ := rowCredit 256 2480 2481 1211 (min 234 (prefix2480 i)) i

private theorem chunk2480_0 : ((List.range' 0 4).map selected2480).sum=24996870794 := by
  decide +kernel

private theorem paid2480_4 : (∑ i∈Ico 0 4,selected2480 i)=24996870794 :=
  @UnitPairs282.append_credit selected2480 0 0 4 0 24996870794 (by decide) (by simp only [Ico_self,sum_empty]) chunk2480_0

private theorem chunk2480_4 : ((List.range' 4 4).map selected2480).sum=21340692463 := by
  decide +kernel

private theorem paid2480_8 : (∑ i∈Ico 0 8,selected2480 i)=46337563257 :=
  @UnitPairs282.append_credit selected2480 0 4 4 24996870794 21340692463 (by decide) paid2480_4 chunk2480_4

private theorem chunk2480_8 : ((List.range' 8 4).map selected2480).sum=18020933761 := by
  decide +kernel

private theorem paid2480_12 : (∑ i∈Ico 0 12,selected2480 i)=64358497018 :=
  @UnitPairs282.append_credit selected2480 0 8 4 46337563257 18020933761 (by decide) paid2480_8 chunk2480_8

private theorem chunk2480_12 : ((List.range' 12 4).map selected2480).sum=15023095364 := by
  decide +kernel

private theorem paid2480_16 : (∑ i∈Ico 0 16,selected2480 i)=79381592382 :=
  @UnitPairs282.append_credit selected2480 0 12 4 64358497018 15023095364 (by decide) paid2480_12 chunk2480_12

private theorem chunk2480_16 : ((List.range' 16 4).map selected2480).sum=12332365448 := by
  decide +kernel

private theorem paid2480_20 : (∑ i∈Ico 0 20,selected2480 i)=91713957830 :=
  @UnitPairs282.append_credit selected2480 0 16 4 79381592382 12332365448 (by decide) paid2480_16 chunk2480_16

private theorem chunk2480_20 : ((List.range' 20 4).map selected2480).sum=9935762981 := by
  decide +kernel

private theorem paid2480_24 : (∑ i∈Ico 0 24,selected2480 i)=101649720811 :=
  @UnitPairs282.append_credit selected2480 0 20 4 91713957830 9935762981 (by decide) paid2480_20 chunk2480_20

private theorem chunk2480_24 : ((List.range' 24 4).map selected2480).sum=7821987282 := by
  decide +kernel

private theorem paid2480_28 : (∑ i∈Ico 0 28,selected2480 i)=109471708093 :=
  @UnitPairs282.append_credit selected2480 0 24 4 101649720811 7821987282 (by decide) paid2480_24 chunk2480_24

private theorem chunk2480_28 : ((List.range' 28 4).map selected2480).sum=5980083362 := by
  decide +kernel

private theorem paid2480_32 : (∑ i∈Ico 0 32,selected2480 i)=115451791455 :=
  @UnitPairs282.append_credit selected2480 0 28 4 109471708093 5980083362 (by decide) paid2480_28 chunk2480_28

private theorem chunk2480_32 : ((List.range' 32 4).map selected2480).sum=4400499320 := by
  decide +kernel

private theorem paid2480_36 : (∑ i∈Ico 0 36,selected2480 i)=119852290775 :=
  @UnitPairs282.append_credit selected2480 0 32 4 115451791455 4400499320 (by decide) paid2480_32 chunk2480_32

private theorem chunk2480_36 : ((List.range' 36 4).map selected2480).sum=3074573672 := by
  decide +kernel

private theorem paid2480_40 : (∑ i∈Ico 0 40,selected2480 i)=122926864447 :=
  @UnitPairs282.append_credit selected2480 0 36 4 119852290775 3074573672 (by decide) paid2480_36 chunk2480_36

private theorem chunk2480_40 : ((List.range' 40 4).map selected2480).sum=1994743486 := by
  decide +kernel

private theorem paid2480_44 : (∑ i∈Ico 0 44,selected2480 i)=124921607933 :=
  @UnitPairs282.append_credit selected2480 0 40 4 122926864447 1994743486 (by decide) paid2480_40 chunk2480_40

private theorem chunk2480_44 : ((List.range' 44 4).map selected2480).sum=1154093398 := by
  decide +kernel

private theorem paid2480_48 : (∑ i∈Ico 0 48,selected2480 i)=126075701331 :=
  @UnitPairs282.append_credit selected2480 0 44 4 124921607933 1154093398 (by decide) paid2480_44 chunk2480_44

private theorem chunk2480_48 : ((List.range' 48 4).map selected2480).sum=546824380 := by
  decide +kernel

private theorem paid2480_52 : (∑ i∈Ico 0 52,selected2480 i)=126622525711 :=
  @UnitPairs282.append_credit selected2480 0 48 4 126075701331 546824380 (by decide) paid2480_48 chunk2480_48

private theorem chunk2480_52 : ((List.range' 52 4).map selected2480).sum=167877849 := by
  decide +kernel

private theorem paid2480_56 : (∑ i∈Ico 0 56,selected2480 i)=126790403560 :=
  @UnitPairs282.append_credit selected2480 0 52 4 126622525711 167877849 (by decide) paid2480_52 chunk2480_52

private theorem chunk2480_56 : ((List.range' 56 3).map selected2480).sum=12176018 := by
  decide +kernel

private theorem paid2480_59 : (∑ i∈Ico 0 59,selected2480 i)=126802579578 :=
  @UnitPairs282.append_credit selected2480 0 56 3 126790403560 12176018 (by decide) paid2480_56 chunk2480_56

theorem refund2480 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2480≤((n+1)^2-1)^4) (higher : 2481≤J) :
    (126802579578:ℝ)*1211*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1211 m :=
  @refund_from_read n A 256 2480 2481 J 1211 59 234 126802579578 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2480 2481 1211 59 234 prefix2480
      change (∑ i∈Ico 0 59,selected2480 i) ≤ _ at bound
      rwa [paid2480_59] at bound)

#print axioms refund2480

private def prefix2482 (i : ℕ) : ℕ := #[235, 231, 227, 223, 219, 215, 211, 207, 203, 199, 195, 191, 187, 183, 179, 175, 171, 167, 163, 159, 155, 151, 147, 143, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3][i]?.getD 0
private def selected2482 (i : ℕ) : ℕ := rowCredit 256 2482 2483 1211 (min 235 (prefix2482 i)) i

private theorem chunk2482_0 : ((List.range' 0 4).map selected2482).sum=25210065485 := by
  decide +kernel

private theorem paid2482_4 : (∑ i∈Ico 0 4,selected2482 i)=25210065485 :=
  @UnitPairs282.append_credit selected2482 0 0 4 0 25210065485 (by decide) (by simp only [Ico_self,sum_empty]) chunk2482_0

private theorem chunk2482_4 : ((List.range' 4 4).map selected2482).sum=21536641822 := by
  decide +kernel

private theorem paid2482_8 : (∑ i∈Ico 0 8,selected2482 i)=46746707307 :=
  @UnitPairs282.append_credit selected2482 0 4 4 25210065485 21536641822 (by decide) paid2482_4 chunk2482_4

private theorem chunk2482_8 : ((List.range' 8 4).map selected2482).sum=18200132561 := by
  decide +kernel

private theorem paid2482_12 : (∑ i∈Ico 0 12,selected2482 i)=64946839868 :=
  @UnitPairs282.append_credit selected2482 0 8 4 46746707307 18200132561 (by decide) paid2482_8 chunk2482_8

private theorem chunk2482_12 : ((List.range' 12 4).map selected2482).sum=15186006957 := by
  decide +kernel

private theorem paid2482_16 : (∑ i∈Ico 0 16,selected2482 i)=80132846825 :=
  @UnitPairs282.append_credit selected2482 0 12 4 64946839868 15186006957 (by decide) paid2482_12 chunk2482_12

private theorem chunk2482_16 : ((List.range' 16 4).map selected2482).sum=12479407594 := by
  decide +kernel

private theorem paid2482_20 : (∑ i∈Ico 0 20,selected2482 i)=92612254419 :=
  @UnitPairs282.append_credit selected2482 0 16 4 80132846825 12479407594 (by decide) paid2482_16 chunk2482_16

private theorem chunk2482_20 : ((List.range' 20 4).map selected2482).sum=10067313286 := by
  decide +kernel

private theorem paid2482_24 : (∑ i∈Ico 0 24,selected2482 i)=102679567705 :=
  @UnitPairs282.append_credit selected2482 0 20 4 92612254419 10067313286 (by decide) paid2482_20 chunk2482_20

private theorem chunk2482_24 : ((List.range' 24 4).map selected2482).sum=7938391534 := by
  decide +kernel

private theorem paid2482_28 : (∑ i∈Ico 0 28,selected2482 i)=110617959239 :=
  @UnitPairs282.append_credit selected2482 0 24 4 102679567705 7938391534 (by decide) paid2482_24 chunk2482_24

private theorem chunk2482_28 : ((List.range' 28 4).map selected2482).sum=6081646818 := by
  decide +kernel

private theorem paid2482_32 : (∑ i∈Ico 0 32,selected2482 i)=116699606057 :=
  @UnitPairs282.append_credit selected2482 0 28 4 110617959239 6081646818 (by decide) paid2482_28 chunk2482_28

private theorem chunk2482_32 : ((List.range' 32 4).map selected2482).sum=4487491235 := by
  decide +kernel

private theorem paid2482_36 : (∑ i∈Ico 0 36,selected2482 i)=121187097292 :=
  @UnitPairs282.append_credit selected2482 0 32 4 116699606057 4487491235 (by decide) paid2482_32 chunk2482_32

private theorem chunk2482_36 : ((List.range' 36 4).map selected2482).sum=3147226068 := by
  decide +kernel

private theorem paid2482_40 : (∑ i∈Ico 0 40,selected2482 i)=124334323360 :=
  @UnitPairs282.append_credit selected2482 0 36 4 121187097292 3147226068 (by decide) paid2482_36 chunk2482_36

private theorem chunk2482_40 : ((List.range' 40 4).map selected2482).sum=2053254811 := by
  decide +kernel

private theorem paid2482_44 : (∑ i∈Ico 0 44,selected2482 i)=126387578171 :=
  @UnitPairs282.append_credit selected2482 0 40 4 124334323360 2053254811 (by decide) paid2482_40 chunk2482_40

private theorem chunk2482_44 : ((List.range' 44 4).map selected2482).sum=1198621490 := by
  decide +kernel

private theorem paid2482_48 : (∑ i∈Ico 0 48,selected2482 i)=127586199661 :=
  @UnitPairs282.append_credit selected2482 0 44 4 126387578171 1198621490 (by decide) paid2482_44 chunk2482_44

private theorem chunk2482_48 : ((List.range' 48 4).map selected2482).sum=577491945 := by
  decide +kernel

private theorem paid2482_52 : (∑ i∈Ico 0 52,selected2482 i)=128163691606 :=
  @UnitPairs282.append_credit selected2482 0 48 4 127586199661 577491945 (by decide) paid2482_48 chunk2482_48

private theorem chunk2482_52 : ((List.range' 52 4).map selected2482).sum=184769053 := by
  decide +kernel

private theorem paid2482_56 : (∑ i∈Ico 0 56,selected2482 i)=128348460659 :=
  @UnitPairs282.append_credit selected2482 0 52 4 128163691606 184769053 (by decide) paid2482_52 chunk2482_52

private theorem chunk2482_56 : ((List.range' 56 3).map selected2482).sum=15831142 := by
  decide +kernel

private theorem paid2482_59 : (∑ i∈Ico 0 59,selected2482 i)=128364291801 :=
  @UnitPairs282.append_credit selected2482 0 56 3 128348460659 15831142 (by decide) paid2482_56 chunk2482_56

theorem refund2482 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2482≤((n+1)^2-1)^4) (higher : 2483≤J) :
    (128364291801:ℝ)*1211*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1211 m :=
  @refund_from_read n A 256 2482 2483 J 1211 59 235 128364291801 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2482 2483 1211 59 235 prefix2482
      change (∑ i∈Ico 0 59,selected2482 i) ≤ _ at bound
      rwa [paid2482_59] at bound)

#print axioms refund2482

end OppermannP2.D9Terminal.H620
