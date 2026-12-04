import OppermannP2.Analytic.D9UnitPairsEarly

/-! Sparse unit cofactor refunds for a weighted opening. -/

namespace OppermannP2.D9Terminal.H607Shifted

open Finset SievePointwise FineD9 UnitPairsEarly
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2428 (i : ℕ) : ℕ := #[208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4][i]?.getD 0
private def selected2428 (i : ℕ) : ℕ := rowCredit 256 2428 2429 1186 (min 208 (prefix2428 i)) i

private theorem chunk2428_0 : ((List.range' 0 4).map selected2428).sum=20944346850 := by
  decide +kernel

private theorem paid2428_4 : (∑ i∈Ico 0 4,selected2428 i)=20944346850 :=
  @UnitPairs282.append_credit selected2428 0 0 4 0 20944346850 (by decide) (by simp only [Ico_self,sum_empty]) chunk2428_0

private theorem chunk2428_4 : ((List.range' 4 4).map selected2428).sum=17543296084 := by
  decide +kernel

private theorem paid2428_8 : (∑ i∈Ico 0 8,selected2428 i)=38487642934 :=
  @UnitPairs282.append_credit selected2428 0 4 4 20944346850 17543296084 (by decide) paid2428_4 chunk2428_4

private theorem chunk2428_8 : ((List.range' 8 4).map selected2428).sum=14484730607 := by
  decide +kernel

private theorem paid2428_12 : (∑ i∈Ico 0 12,selected2428 i)=52972373541 :=
  @UnitPairs282.append_credit selected2428 0 8 4 38487642934 14484730607 (by decide) paid2428_8 chunk2428_8

private theorem chunk2428_12 : ((List.range' 12 4).map selected2428).sum=11754314232 := by
  decide +kernel

private theorem paid2428_16 : (∑ i∈Ico 0 16,selected2428 i)=64726687773 :=
  @UnitPairs282.append_credit selected2428 0 12 4 52972373541 11754314232 (by decide) paid2428_12 chunk2428_12

private theorem chunk2428_16 : ((List.range' 16 4).map selected2428).sum=9337740217 := by
  decide +kernel

private theorem paid2428_20 : (∑ i∈Ico 0 20,selected2428 i)=74064427990 :=
  @UnitPairs282.append_credit selected2428 0 16 4 64726687773 9337740217 (by decide) paid2428_16 chunk2428_16

private theorem chunk2428_20 : ((List.range' 20 4).map selected2428).sum=7222494105 := by
  decide +kernel

private theorem paid2428_24 : (∑ i∈Ico 0 24,selected2428 i)=81286922095 :=
  @UnitPairs282.append_credit selected2428 0 20 4 74064427990 7222494105 (by decide) paid2428_20 chunk2428_20

private theorem chunk2428_24 : ((List.range' 24 4).map selected2428).sum=5397632185 := by
  decide +kernel

private theorem paid2428_28 : (∑ i∈Ico 0 28,selected2428 i)=86684554280 :=
  @UnitPairs282.append_credit selected2428 0 24 4 81286922095 5397632185 (by decide) paid2428_24 chunk2428_24

private theorem chunk2428_28 : ((List.range' 28 4).map selected2428).sum=3852796444 := by
  decide +kernel

private theorem paid2428_32 : (∑ i∈Ico 0 32,selected2428 i)=90537350724 :=
  @UnitPairs282.append_credit selected2428 0 28 4 86684554280 3852796444 (by decide) paid2428_28 chunk2428_28

private theorem chunk2428_32 : ((List.range' 32 4).map selected2428).sum=2578999856 := by
  decide +kernel

private theorem paid2428_36 : (∑ i∈Ico 0 36,selected2428 i)=93116350580 :=
  @UnitPairs282.append_credit selected2428 0 32 4 90537350724 2578999856 (by decide) paid2428_32 chunk2428_32

private theorem chunk2428_36 : ((List.range' 36 4).map selected2428).sum=1568234776 := by
  decide +kernel

private theorem paid2428_40 : (∑ i∈Ico 0 40,selected2428 i)=94684585356 :=
  @UnitPairs282.append_credit selected2428 0 36 4 93116350580 1568234776 (by decide) paid2428_36 chunk2428_36

private theorem chunk2428_40 : ((List.range' 40 4).map selected2428).sum=813575354 := by
  decide +kernel

private theorem paid2428_44 : (∑ i∈Ico 0 44,selected2428 i)=95498160710 :=
  @UnitPairs282.append_credit selected2428 0 40 4 94684585356 813575354 (by decide) paid2428_40 chunk2428_40

private theorem chunk2428_44 : ((List.range' 44 4).map selected2428).sum=308952781 := by
  decide +kernel

private theorem paid2428_48 : (∑ i∈Ico 0 48,selected2428 i)=95807113491 :=
  @UnitPairs282.append_credit selected2428 0 44 4 95498160710 308952781 (by decide) paid2428_44 chunk2428_44

private theorem chunk2428_48 : ((List.range' 48 4).map selected2428).sum=49364120 := by
  decide +kernel

private theorem paid2428_52 : (∑ i∈Ico 0 52,selected2428 i)=95856477611 :=
  @UnitPairs282.append_credit selected2428 0 48 4 95807113491 49364120 (by decide) paid2428_48 chunk2428_48

theorem refund2428 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2428≤((n+1)^2-1)^4) (higher : 2429≤J) :
    (95856477611:ℝ)*1186*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1186 m :=
  @refund_from_read n A 256 2428 2429 J 1186 52 208 95856477611 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2428 2429 1186 52 208 prefix2428
      change (∑ i∈Ico 0 52,selected2428 i) ≤ _ at bound
      rwa [paid2428_52] at bound)

#print axioms refund2428

private def prefix2430 (i : ℕ) : ℕ := #[209, 205, 201, 197, 193, 189, 185, 181, 177, 173, 169, 165, 161, 157, 153, 149, 145, 141, 137, 133, 129, 125, 121, 117, 113, 109, 105, 101, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1][i]?.getD 0
private def selected2430 (i : ℕ) : ℕ := rowCredit 256 2430 2431 1186 (min 209 (prefix2430 i)) i

private theorem chunk2430_0 : ((List.range' 0 4).map selected2430).sum=21146297561 := by
  decide +kernel

private theorem paid2430_4 : (∑ i∈Ico 0 4,selected2430 i)=21146297561 :=
  @UnitPairs282.append_credit selected2430 0 0 4 0 21146297561 (by decide) (by simp only [Ico_self,sum_empty]) chunk2430_0

private theorem chunk2430_4 : ((List.range' 4 4).map selected2430).sum=17727248974 := by
  decide +kernel

private theorem paid2430_8 : (∑ i∈Ico 0 8,selected2430 i)=38873546535 :=
  @UnitPairs282.append_credit selected2430 0 4 4 21146297561 17727248974 (by decide) paid2430_4 chunk2430_4

private theorem chunk2430_8 : ((List.range' 8 4).map selected2430).sum=14651173392 := by
  decide +kernel

private theorem paid2430_12 : (∑ i∈Ico 0 12,selected2430 i)=53524719927 :=
  @UnitPairs282.append_credit selected2430 0 8 4 38873546535 14651173392 (by decide) paid2430_8 chunk2430_8

private theorem chunk2430_12 : ((List.range' 12 4).map selected2430).sum=11903699253 := by
  decide +kernel

private theorem paid2430_16 : (∑ i∈Ico 0 16,selected2430 i)=65428419180 :=
  @UnitPairs282.append_credit selected2430 0 12 4 53524719927 11903699253 (by decide) paid2430_12 chunk2430_12

private theorem chunk2430_16 : ((List.range' 16 4).map selected2430).sum=9470471151 := by
  decide +kernel

private theorem paid2430_20 : (∑ i∈Ico 0 20,selected2430 i)=74898890331 :=
  @UnitPairs282.append_credit selected2430 0 16 4 65428419180 9470471151 (by decide) paid2430_16 chunk2430_16

private theorem chunk2430_20 : ((List.range' 20 4).map selected2430).sum=7338931040 := by
  decide +kernel

private theorem paid2430_24 : (∑ i∈Ico 0 24,selected2430 i)=82237821371 :=
  @UnitPairs282.append_credit selected2430 0 20 4 74898890331 7338931040 (by decide) paid2430_20 chunk2430_20

private theorem chunk2430_24 : ((List.range' 24 4).map selected2430).sum=5498098823 := by
  decide +kernel

private theorem paid2430_28 : (∑ i∈Ico 0 28,selected2430 i)=87735920194 :=
  @UnitPairs282.append_credit selected2430 0 24 4 82237821371 5498098823 (by decide) paid2430_24 chunk2430_24

private theorem chunk2430_28 : ((List.range' 28 4).map selected2430).sum=3937572021 := by
  decide +kernel

private theorem paid2430_32 : (∑ i∈Ico 0 32,selected2430 i)=91673492215 :=
  @UnitPairs282.append_credit selected2430 0 28 4 87735920194 3937572021 (by decide) paid2430_28 chunk2430_28

private theorem chunk2430_32 : ((List.range' 32 4).map selected2430).sum=2648322984 := by
  decide +kernel

private theorem paid2430_36 : (∑ i∈Ico 0 36,selected2430 i)=94321815199 :=
  @UnitPairs282.append_credit selected2430 0 32 4 91673492215 2648322984 (by decide) paid2430_32 chunk2430_32

private theorem chunk2430_36 : ((List.range' 36 4).map selected2430).sum=1622301995 := by
  decide +kernel

private theorem paid2430_40 : (∑ i∈Ico 0 40,selected2430 i)=95944117194 :=
  @UnitPairs282.append_credit selected2430 0 36 4 94321815199 1622301995 (by decide) paid2430_36 chunk2430_36

private theorem chunk2430_40 : ((List.range' 40 4).map selected2430).sum=852543319 := by
  decide +kernel

private theorem paid2430_44 : (∑ i∈Ico 0 44,selected2430 i)=96796660513 :=
  @UnitPairs282.append_credit selected2430 0 40 4 95944117194 852543319 (by decide) paid2430_40 chunk2430_40

private theorem chunk2430_44 : ((List.range' 44 4).map selected2430).sum=332932525 := by
  decide +kernel

private theorem paid2430_48 : (∑ i∈Ico 0 48,selected2430 i)=97129593038 :=
  @UnitPairs282.append_credit selected2430 0 44 4 96796660513 332932525 (by decide) paid2430_44 chunk2430_44

private theorem chunk2430_48 : ((List.range' 48 4).map selected2430).sum=58424291 := by
  decide +kernel

private theorem paid2430_52 : (∑ i∈Ico 0 52,selected2430 i)=97188017329 :=
  @UnitPairs282.append_credit selected2430 0 48 4 97129593038 58424291 (by decide) paid2430_48 chunk2430_48

private theorem chunk2430_52 : ((List.range' 52 1).map selected2430).sum=26813 := by
  decide +kernel

private theorem paid2430_53 : (∑ i∈Ico 0 53,selected2430 i)=97188044142 :=
  @UnitPairs282.append_credit selected2430 0 52 1 97188017329 26813 (by decide) paid2430_52 chunk2430_52

theorem refund2430 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2430≤((n+1)^2-1)^4) (higher : 2431≤J) :
    (97188044142:ℝ)*1186*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1186 m :=
  @refund_from_read n A 256 2430 2431 J 1186 53 209 97188044142 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2430 2431 1186 53 209 prefix2430
      change (∑ i∈Ico 0 53,selected2430 i) ≤ _ at bound
      rwa [paid2430_53] at bound)

#print axioms refund2430

end OppermannP2.D9Terminal.H607Shifted
