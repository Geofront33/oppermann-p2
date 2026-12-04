import OppermannP2.Analytic.D9UnitPairsEarly

/-! Sparse unit cofactor refunds for a weighted opening. -/

namespace OppermannP2.D9Terminal.H608Shifted

open Finset SievePointwise FineD9 UnitPairsEarly
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2432 (i : ℕ) : ℕ := #[210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 14, 10, 6, 2][i]?.getD 0
private def selected2432 (i : ℕ) : ℕ := rowCredit 256 2432 2433 1189 (min 210 (prefix2432 i)) i

private theorem chunk2432_0 : ((List.range' 0 4).map selected2432).sum=21198752145 := by
  decide +kernel

private theorem paid2432_4 : (∑ i∈Ico 0 4,selected2432 i)=21198752145 :=
  @UnitPairs282.append_credit selected2432 0 0 4 0 21198752145 (by decide) (by simp only [Ico_self,sum_empty]) chunk2432_0

private theorem chunk2432_4 : ((List.range' 4 4).map selected2432).sum=17785587633 := by
  decide +kernel

private theorem paid2432_8 : (∑ i∈Ico 0 8,selected2432 i)=38984339778 :=
  @UnitPairs282.append_credit selected2432 0 4 4 21198752145 17785587633 (by decide) paid2432_4 chunk2432_4

private theorem chunk2432_8 : ((List.range' 8 4).map selected2432).sum=14713575679 := by
  decide +kernel

private theorem paid2432_12 : (∑ i∈Ico 0 12,selected2432 i)=53697915457 :=
  @UnitPairs282.append_credit selected2432 0 8 4 38984339778 14713575679 (by decide) paid2432_8 chunk2432_8

private theorem chunk2432_12 : ((List.range' 12 4).map selected2432).sum=11968394175 := by
  decide +kernel

private theorem paid2432_16 : (∑ i∈Ico 0 16,selected2432 i)=65666309632 :=
  @UnitPairs282.append_credit selected2432 0 12 4 53697915457 11968394175 (by decide) paid2432_12 chunk2432_12

private theorem chunk2432_16 : ((List.range' 16 4).map selected2432).sum=9535724442 := by
  decide +kernel

private theorem paid2432_20 : (∑ i∈Ico 0 20,selected2432 i)=75202034074 :=
  @UnitPairs282.append_credit selected2432 0 16 4 65666309632 9535724442 (by decide) paid2432_16 chunk2432_16

private theorem chunk2432_20 : ((List.range' 20 4).map selected2432).sum=7403038436 := by
  decide +kernel

private theorem paid2432_24 : (∑ i∈Ico 0 24,selected2432 i)=82605072510 :=
  @UnitPairs282.append_credit selected2432 0 20 4 75202034074 7403038436 (by decide) paid2432_20 chunk2432_20

private theorem chunk2432_24 : ((List.range' 24 4).map selected2432).sum=5559382538 := by
  decide +kernel

private theorem paid2432_28 : (∑ i∈Ico 0 28,selected2432 i)=88164455048 :=
  @UnitPairs282.append_credit selected2432 0 24 4 82605072510 5559382538 (by decide) paid2432_24 chunk2432_24

private theorem chunk2432_28 : ((List.range' 28 4).map selected2432).sum=3994369124 := by
  decide +kernel

private theorem paid2432_32 : (∑ i∈Ico 0 32,selected2432 i)=92158824172 :=
  @UnitPairs282.append_credit selected2432 0 28 4 88164455048 3994369124 (by decide) paid2432_28 chunk2432_28

private theorem chunk2432_32 : ((List.range' 32 4).map selected2432).sum=2698979928 := by
  decide +kernel

private theorem paid2432_36 : (∑ i∈Ico 0 36,selected2432 i)=94857804100 :=
  @UnitPairs282.append_credit selected2432 0 32 4 92158824172 2698979928 (by decide) paid2432_32 chunk2432_32

private theorem chunk2432_36 : ((List.range' 36 4).map selected2432).sum=1665166504 := by
  decide +kernel

private theorem paid2432_40 : (∑ i∈Ico 0 40,selected2432 i)=96522970604 :=
  @UnitPairs282.append_credit selected2432 0 36 4 94857804100 1665166504 (by decide) paid2432_36 chunk2432_36

private theorem chunk2432_40 : ((List.range' 40 4).map selected2432).sum=885959248 := by
  decide +kernel

private theorem paid2432_44 : (∑ i∈Ico 0 44,selected2432 i)=97408929852 :=
  @UnitPairs282.append_credit selected2432 0 40 4 96522970604 885959248 (by decide) paid2432_40 chunk2432_40

private theorem chunk2432_44 : ((List.range' 44 4).map selected2432).sum=355228185 := by
  decide +kernel

private theorem paid2432_48 : (∑ i∈Ico 0 48,selected2432 i)=97764158037 :=
  @UnitPairs282.append_credit selected2432 0 44 4 97408929852 355228185 (by decide) paid2432_44 chunk2432_44

private theorem chunk2432_48 : ((List.range' 48 4).map selected2432).sum=67908233 := by
  decide +kernel

private theorem paid2432_52 : (∑ i∈Ico 0 52,selected2432 i)=97832066270 :=
  @UnitPairs282.append_credit selected2432 0 48 4 97764158037 67908233 (by decide) paid2432_48 chunk2432_48

private theorem chunk2432_52 : ((List.range' 52 1).map selected2432).sum=195028 := by
  decide +kernel

private theorem paid2432_53 : (∑ i∈Ico 0 53,selected2432 i)=97832261298 :=
  @UnitPairs282.append_credit selected2432 0 52 1 97832066270 195028 (by decide) paid2432_52 chunk2432_52

theorem refund2432 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2432≤((n+1)^2-1)^4) (higher : 2433≤J) :
    (97832261298:ℝ)*1189*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1189 m :=
  @refund_from_read n A 256 2432 2433 J 1189 53 210 97832261298 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2432 2433 1189 53 210 prefix2432
      change (∑ i∈Ico 0 53,selected2432 i) ≤ _ at bound
      rwa [paid2432_53] at bound)

#print axioms refund2432

private def prefix2434 (i : ℕ) : ℕ := #[211, 207, 203, 199, 195, 191, 187, 183, 179, 175, 171, 167, 163, 159, 155, 151, 147, 143, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3][i]?.getD 0
private def selected2434 (i : ℕ) : ℕ := rowCredit 256 2434 2435 1189 (min 211 (prefix2434 i)) i

private theorem chunk2434_0 : ((List.range' 0 4).map selected2434).sum=21401211927 := by
  decide +kernel

private theorem paid2434_4 : (∑ i∈Ico 0 4,selected2434 i)=21401211927 :=
  @UnitPairs282.append_credit selected2434 0 0 4 0 21401211927 (by decide) (by simp only [Ico_self,sum_empty]) chunk2434_0

private theorem chunk2434_4 : ((List.range' 4 4).map selected2434).sum=17970141313 := by
  decide +kernel

private theorem paid2434_8 : (∑ i∈Ico 0 8,selected2434 i)=39371353240 :=
  @UnitPairs282.append_credit selected2434 0 4 4 21401211927 17970141313 (by decide) paid2434_4 chunk2434_4

private theorem chunk2434_8 : ((List.range' 8 4).map selected2434).sum=14880711911 := by
  decide +kernel

private theorem paid2434_12 : (∑ i∈Ico 0 12,selected2434 i)=54252065151 :=
  @UnitPairs282.append_credit selected2434 0 8 4 39371353240 14880711911 (by decide) paid2434_8 chunk2434_8

private theorem chunk2434_12 : ((List.range' 12 4).map selected2434).sum=12118566599 := by
  decide +kernel

private theorem paid2434_16 : (∑ i∈Ico 0 16,selected2434 i)=66370631750 :=
  @UnitPairs282.append_credit selected2434 0 12 4 54252065151 12118566599 (by decide) paid2434_12 chunk2434_12

private theorem chunk2434_16 : ((List.range' 16 4).map selected2434).sum=9669338367 := by
  decide +kernel

private theorem paid2434_20 : (∑ i∈Ico 0 20,selected2434 i)=76039970117 :=
  @UnitPairs282.append_credit selected2434 0 16 4 66370631750 9669338367 (by decide) paid2434_16 chunk2434_16

private theorem chunk2434_20 : ((List.range' 20 4).map selected2434).sum=7520456002 := by
  decide +kernel

private theorem paid2434_24 : (∑ i∈Ico 0 24,selected2434 i)=83560426119 :=
  @UnitPairs282.append_credit selected2434 0 20 4 76039970117 7520456002 (by decide) paid2434_20 chunk2434_20

private theorem chunk2434_24 : ((List.range' 24 4).map selected2434).sum=5660929950 := by
  decide +kernel

private theorem paid2434_28 : (∑ i∈Ico 0 28,selected2434 i)=89221356069 :=
  @UnitPairs282.append_credit selected2434 0 24 4 83560426119 5660929950 (by decide) paid2434_24 chunk2434_24

private theorem chunk2434_28 : ((List.range' 28 4).map selected2434).sum=4080328527 := by
  decide +kernel

private theorem paid2434_32 : (∑ i∈Ico 0 32,selected2434 i)=93301684596 :=
  @UnitPairs282.append_credit selected2434 0 28 4 89221356069 4080328527 (by decide) paid2434_28 chunk2434_28

private theorem chunk2434_32 : ((List.range' 32 4).map selected2434).sum=2769593400 := by
  decide +kernel

private theorem paid2434_36 : (∑ i∈Ico 0 36,selected2434 i)=96071277996 :=
  @UnitPairs282.append_credit selected2434 0 32 4 93301684596 2769593400 (by decide) paid2434_32 chunk2434_32

private theorem chunk2434_36 : ((List.range' 36 4).map selected2434).sum=1720634482 := by
  decide +kernel

private theorem paid2434_40 : (∑ i∈Ico 0 40,selected2434 i)=97791912478 :=
  @UnitPairs282.append_credit selected2434 0 36 4 96071277996 1720634482 (by decide) paid2434_36 chunk2434_36

private theorem chunk2434_40 : ((List.range' 40 4).map selected2434).sum=926442971 := by
  decide +kernel

private theorem paid2434_44 : (∑ i∈Ico 0 44,selected2434 i)=98718355449 :=
  @UnitPairs282.append_credit selected2434 0 40 4 97791912478 926442971 (by decide) paid2434_40 chunk2434_40

private theorem chunk2434_44 : ((List.range' 44 4).map selected2434).sum=380843825 := by
  decide +kernel

private theorem paid2434_48 : (∑ i∈Ico 0 48,selected2434 i)=99099199274 :=
  @UnitPairs282.append_credit selected2434 0 44 4 98718355449 380843825 (by decide) paid2434_44 chunk2434_44

private theorem chunk2434_48 : ((List.range' 48 4).map selected2434).sum=78730324 := by
  decide +kernel

private theorem paid2434_52 : (∑ i∈Ico 0 52,selected2434 i)=99177929598 :=
  @UnitPairs282.append_credit selected2434 0 48 4 99099199274 78730324 (by decide) paid2434_48 chunk2434_48

private theorem chunk2434_52 : ((List.range' 52 1).map selected2434).sum=593494 := by
  decide +kernel

private theorem paid2434_53 : (∑ i∈Ico 0 53,selected2434 i)=99178523092 :=
  @UnitPairs282.append_credit selected2434 0 52 1 99177929598 593494 (by decide) paid2434_52 chunk2434_52

theorem refund2434 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2434≤((n+1)^2-1)^4) (higher : 2435≤J) :
    (99178523092:ℝ)*1189*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1189 m :=
  @refund_from_read n A 256 2434 2435 J 1189 53 211 99178523092 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2434 2435 1189 53 211 prefix2434
      change (∑ i∈Ico 0 53,selected2434 i) ≤ _ at bound
      rwa [paid2434_53] at bound)

#print axioms refund2434

private def prefix2436 (i : ℕ) : ℕ := #[212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4][i]?.getD 0
private def selected2436 (i : ℕ) : ℕ := rowCredit 256 2436 2437 1189 (min 212 (prefix2436 i)) i

private theorem chunk2436_0 : ((List.range' 0 4).map selected2436).sum=21604515394 := by
  decide +kernel

private theorem paid2436_4 : (∑ i∈Ico 0 4,selected2436 i)=21604515394 :=
  @UnitPairs282.append_credit selected2436 0 0 4 0 21604515394 (by decide) (by simp only [Ico_self,sum_empty]) chunk2436_0

private theorem chunk2436_4 : ((List.range' 4 4).map selected2436).sum=18155541484 := by
  decide +kernel

private theorem paid2436_8 : (∑ i∈Ico 0 8,selected2436 i)=39760056878 :=
  @UnitPairs282.append_credit selected2436 0 4 4 21604515394 18155541484 (by decide) paid2436_4 chunk2436_4

private theorem chunk2436_8 : ((List.range' 8 4).map selected2436).sum=15048697646 := by
  decide +kernel

private theorem paid2436_12 : (∑ i∈Ico 0 12,selected2436 i)=54808754524 :=
  @UnitPairs282.append_credit selected2436 0 8 4 39760056878 15048697646 (by decide) paid2436_8 chunk2436_8

private theorem chunk2436_12 : ((List.range' 12 4).map selected2436).sum=12269591839 := by
  decide +kernel

private theorem paid2436_16 : (∑ i∈Ico 0 16,selected2436 i)=67078346363 :=
  @UnitPairs282.append_credit selected2436 0 12 4 54808754524 12269591839 (by decide) paid2436_12 chunk2436_12

private theorem chunk2436_16 : ((List.range' 16 4).map selected2436).sum=9803808808 := by
  decide +kernel

private theorem paid2436_20 : (∑ i∈Ico 0 20,selected2436 i)=76882155171 :=
  @UnitPairs282.append_credit selected2436 0 16 4 67078346363 9803808808 (by decide) paid2436_16 chunk2436_16

private theorem chunk2436_20 : ((List.range' 20 4).map selected2436).sum=7638734186 := by
  decide +kernel

private theorem paid2436_24 : (∑ i∈Ico 0 24,selected2436 i)=84520889357 :=
  @UnitPairs282.append_credit selected2436 0 20 4 76882155171 7638734186 (by decide) paid2436_20 chunk2436_20

private theorem chunk2436_24 : ((List.range' 24 4).map selected2436).sum=5763342624 := by
  decide +kernel

private theorem paid2436_28 : (∑ i∈Ico 0 28,selected2436 i)=90284231981 :=
  @UnitPairs282.append_credit selected2436 0 24 4 84520889357 5763342624 (by decide) paid2436_24 chunk2436_24

private theorem chunk2436_28 : ((List.range' 28 4).map selected2436).sum=4167158498 := by
  decide +kernel

private theorem paid2436_32 : (∑ i∈Ico 0 32,selected2436 i)=94451390479 :=
  @UnitPairs282.append_credit selected2436 0 28 4 90284231981 4167158498 (by decide) paid2436_28 chunk2436_28

private theorem chunk2436_32 : ((List.range' 32 4).map selected2436).sum=2841083475 := by
  decide +kernel

private theorem paid2436_36 : (∑ i∈Ico 0 36,selected2436 i)=97292473954 :=
  @UnitPairs282.append_credit selected2436 0 32 4 94451390479 2841083475 (by decide) paid2436_32 chunk2436_32

private theorem chunk2436_36 : ((List.range' 36 4).map selected2436).sum=1776986020 := by
  decide +kernel

private theorem paid2436_40 : (∑ i∈Ico 0 40,selected2436 i)=99069459974 :=
  @UnitPairs282.append_credit selected2436 0 36 4 97292473954 1776986020 (by decide) paid2436_36 chunk2436_36

private theorem chunk2436_40 : ((List.range' 40 4).map selected2436).sum=967818279 := by
  decide +kernel

private theorem paid2436_44 : (∑ i∈Ico 0 44,selected2436 i)=100037278253 :=
  @UnitPairs282.append_credit selected2436 0 40 4 99069459974 967818279 (by decide) paid2436_40 chunk2436_40

private theorem chunk2436_44 : ((List.range' 44 4).map selected2436).sum=407360233 := by
  decide +kernel

private theorem paid2436_48 : (∑ i∈Ico 0 48,selected2436 i)=100444638486 :=
  @UnitPairs282.append_credit selected2436 0 44 4 100037278253 407360233 (by decide) paid2436_44 chunk2436_44

private theorem chunk2436_48 : ((List.range' 48 4).map selected2436).sum=90463748 := by
  decide +kernel

private theorem paid2436_52 : (∑ i∈Ico 0 52,selected2436 i)=100535102234 :=
  @UnitPairs282.append_credit selected2436 0 48 4 100444638486 90463748 (by decide) paid2436_48 chunk2436_48

private theorem chunk2436_52 : ((List.range' 52 1).map selected2436).sum=1221634 := by
  decide +kernel

private theorem paid2436_53 : (∑ i∈Ico 0 53,selected2436 i)=100536323868 :=
  @UnitPairs282.append_credit selected2436 0 52 1 100535102234 1221634 (by decide) paid2436_52 chunk2436_52

theorem refund2436 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2436≤((n+1)^2-1)^4) (higher : 2437≤J) :
    (100536323868:ℝ)*1189*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1189 m :=
  @refund_from_read n A 256 2436 2437 J 1189 53 212 100536323868 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2436 2437 1189 53 212 prefix2436
      change (∑ i∈Ico 0 53,selected2436 i) ≤ _ at bound
      rwa [paid2436_53] at bound)

#print axioms refund2436

private def prefix2438 (i : ℕ) : ℕ := #[213, 209, 205, 201, 197, 193, 189, 185, 181, 177, 173, 169, 165, 161, 157, 153, 149, 145, 141, 137, 133, 129, 125, 121, 117, 113, 109, 105, 101, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1][i]?.getD 0
private def selected2438 (i : ℕ) : ℕ := rowCredit 256 2438 2439 1189 (min 213 (prefix2438 i)) i

private theorem chunk2438_0 : ((List.range' 0 4).map selected2438).sum=21808660534 := by
  decide +kernel

private theorem paid2438_4 : (∑ i∈Ico 0 4,selected2438 i)=21808660534 :=
  @UnitPairs282.append_credit selected2438 0 0 4 0 21808660534 (by decide) (by simp only [Ico_self,sum_empty]) chunk2438_0

private theorem chunk2438_4 : ((List.range' 4 4).map selected2438).sum=18341786228 := by
  decide +kernel

private theorem paid2438_8 : (∑ i∈Ico 0 8,selected2438 i)=40150446762 :=
  @UnitPairs282.append_credit selected2438 0 4 4 21808660534 18341786228 (by decide) paid2438_4 chunk2438_4

private theorem chunk2438_8 : ((List.range' 8 4).map selected2438).sum=15217531008 := by
  decide +kernel

private theorem paid2438_12 : (∑ i∈Ico 0 12,selected2438 i)=55367977770 :=
  @UnitPairs282.append_credit selected2438 0 8 4 40150446762 15217531008 (by decide) paid2438_8 chunk2438_8

private theorem chunk2438_12 : ((List.range' 12 4).map selected2438).sum=12421468094 := by
  decide +kernel

private theorem paid2438_16 : (∑ i∈Ico 0 16,selected2438 i)=67789445864 :=
  @UnitPairs282.append_credit selected2438 0 12 4 55367977770 12421468094 (by decide) paid2438_12 chunk2438_12

private theorem chunk2438_16 : ((List.range' 16 4).map selected2438).sum=9939133947 := by
  decide +kernel

private theorem paid2438_20 : (∑ i∈Ico 0 20,selected2438 i)=77728579811 :=
  @UnitPairs282.append_credit selected2438 0 16 4 67789445864 9939133947 (by decide) paid2438_16 chunk2438_16

private theorem chunk2438_20 : ((List.range' 20 4).map selected2438).sum=7757871205 := by
  decide +kernel

private theorem paid2438_24 : (∑ i∈Ico 0 24,selected2438 i)=85486451016 :=
  @UnitPairs282.append_credit selected2438 0 20 4 77728579811 7757871205 (by decide) paid2438_20 chunk2438_20

private theorem chunk2438_24 : ((List.range' 24 4).map selected2438).sum=5866618825 := by
  decide +kernel

private theorem paid2438_28 : (∑ i∈Ico 0 28,selected2438 i)=91353069841 :=
  @UnitPairs282.append_credit selected2438 0 24 4 85486451016 5866618825 (by decide) paid2438_24 chunk2438_24

private theorem chunk2438_28 : ((List.range' 28 4).map selected2438).sum=4254857345 := by
  decide +kernel

private theorem paid2438_32 : (∑ i∈Ico 0 32,selected2438 i)=95607927186 :=
  @UnitPairs282.append_credit selected2438 0 28 4 91353069841 4254857345 (by decide) paid2438_28 chunk2438_28

private theorem chunk2438_32 : ((List.range' 32 4).map selected2438).sum=2913448548 := by
  decide +kernel

private theorem paid2438_36 : (∑ i∈Ico 0 36,selected2438 i)=98521375734 :=
  @UnitPairs282.append_credit selected2438 0 32 4 95607927186 2913448548 (by decide) paid2438_32 chunk2438_32

private theorem chunk2438_36 : ((List.range' 36 4).map selected2438).sum=1834219523 := by
  decide +kernel

private theorem paid2438_40 : (∑ i∈Ico 0 40,selected2438 i)=100355595257 :=
  @UnitPairs282.append_credit selected2438 0 36 4 98521375734 1834219523 (by decide) paid2438_36 chunk2438_36

private theorem chunk2438_40 : ((List.range' 40 4).map selected2438).sum=1010083564 := by
  decide +kernel

private theorem paid2438_44 : (∑ i∈Ico 0 44,selected2438 i)=101365678821 :=
  @UnitPairs282.append_credit selected2438 0 40 4 100355595257 1010083564 (by decide) paid2438_40 chunk2438_40

private theorem chunk2438_44 : ((List.range' 44 4).map selected2438).sum=434775831 := by
  decide +kernel

private theorem paid2438_48 : (∑ i∈Ico 0 48,selected2438 i)=101800454652 :=
  @UnitPairs282.append_credit selected2438 0 44 4 101365678821 434775831 (by decide) paid2438_44 chunk2438_44

private theorem chunk2438_48 : ((List.range' 48 4).map selected2438).sum=103106938 := by
  decide +kernel

private theorem paid2438_52 : (∑ i∈Ico 0 52,selected2438 i)=101903561590 :=
  @UnitPairs282.append_credit selected2438 0 48 4 101800454652 103106938 (by decide) paid2438_48 chunk2438_48

private theorem chunk2438_52 : ((List.range' 52 2).map selected2438).sum=2104693 := by
  decide +kernel

private theorem paid2438_54 : (∑ i∈Ico 0 54,selected2438 i)=101905666283 :=
  @UnitPairs282.append_credit selected2438 0 52 2 101903561590 2104693 (by decide) paid2438_52 chunk2438_52

theorem refund2438 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2438≤((n+1)^2-1)^4) (higher : 2439≤J) :
    (101905666283:ℝ)*1189*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1189 m :=
  @refund_from_read n A 256 2438 2439 J 1189 54 213 101905666283 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2438 2439 1189 54 213 prefix2438
      change (∑ i∈Ico 0 54,selected2438 i) ≤ _ at bound
      rwa [paid2438_54] at bound)

#print axioms refund2438

end OppermannP2.D9Terminal.H608Shifted
