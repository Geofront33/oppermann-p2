import OppermannP2.Analytic.D9UnitPairsEarly

/-! Sparse unit cofactor refunds for a weighted opening. -/

namespace OppermannP2.D9Terminal.H620Wide

open Finset SievePointwise FineD9 UnitPairsEarly
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2483 (i : ℕ) : ℕ := #[235, 231, 227, 223, 219, 215, 211, 207, 203, 199, 195, 191, 187, 183, 179, 175, 171, 167, 163, 159, 155, 151, 147, 143, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3][i]?.getD 0
private def selected2483 (i : ℕ) : ℕ := rowCredit 256 2483 2484 1212 (min 235 (prefix2483 i)) i

private theorem chunk2483_0 : ((List.range' 0 4).map selected2483).sum=25189265110 := by
  decide +kernel

private theorem paid2483_4 : (∑ i∈Ico 0 4,selected2483 i)=25189265110 :=
  @UnitPairs282.append_credit selected2483 0 0 4 0 25189265110 (by decide) (by simp only [Ico_self,sum_empty]) chunk2483_0

private theorem chunk2483_4 : ((List.range' 4 4).map selected2483).sum=21518872322 := by
  decide +kernel

private theorem paid2483_8 : (∑ i∈Ico 0 8,selected2483 i)=46708137432 :=
  @UnitPairs282.append_credit selected2483 0 4 4 25189265110 21518872322 (by decide) paid2483_4 chunk2483_4

private theorem chunk2483_8 : ((List.range' 8 4).map selected2483).sum=18185115955 := by
  decide +kernel

private theorem paid2483_12 : (∑ i∈Ico 0 12,selected2483 i)=64893253387 :=
  @UnitPairs282.append_credit selected2483 0 8 4 46708137432 18185115955 (by decide) paid2483_8 chunk2483_8

private theorem chunk2483_12 : ((List.range' 12 4).map selected2483).sum=15173477254 := by
  decide +kernel

private theorem paid2483_16 : (∑ i∈Ico 0 16,selected2483 i)=80066730641 :=
  @UnitPairs282.append_credit selected2483 0 12 4 64893253387 15173477254 (by decide) paid2483_12 chunk2483_12

private theorem chunk2483_16 : ((List.range' 16 4).map selected2483).sum=12469111046 := by
  decide +kernel

private theorem paid2483_20 : (∑ i∈Ico 0 20,selected2483 i)=92535841687 :=
  @UnitPairs282.append_credit selected2483 0 16 4 80066730641 12469111046 (by decide) paid2483_16 chunk2483_16

private theorem chunk2483_20 : ((List.range' 20 4).map selected2483).sum=10059006935 := by
  decide +kernel

private theorem paid2483_24 : (∑ i∈Ico 0 24,selected2483 i)=102594848622 :=
  @UnitPairs282.append_credit selected2483 0 20 4 92535841687 10059006935 (by decide) paid2483_20 chunk2483_20

private theorem chunk2483_24 : ((List.range' 24 4).map selected2483).sum=7931841710 := by
  decide +kernel

private theorem paid2483_28 : (∑ i∈Ico 0 28,selected2483 i)=110526690332 :=
  @UnitPairs282.append_credit selected2483 0 24 4 102594848622 7931841710 (by decide) paid2483_24 chunk2483_24

private theorem chunk2483_28 : ((List.range' 28 4).map selected2483).sum=6076628947 := by
  decide +kernel

private theorem paid2483_32 : (∑ i∈Ico 0 32,selected2483 i)=116603319279 :=
  @UnitPairs282.append_credit selected2483 0 28 4 110526690332 6076628947 (by decide) paid2483_28 chunk2483_28

private theorem chunk2483_32 : ((List.range' 32 4).map selected2483).sum=4483788687 := by
  decide +kernel

private theorem paid2483_36 : (∑ i∈Ico 0 36,selected2483 i)=121087107966 :=
  @UnitPairs282.append_credit selected2483 0 32 4 116603319279 4483788687 (by decide) paid2483_32 chunk2483_32

private theorem chunk2483_36 : ((List.range' 36 4).map selected2483).sum=3144629338 := by
  decide +kernel

private theorem paid2483_40 : (∑ i∈Ico 0 40,selected2483 i)=124231737304 :=
  @UnitPairs282.append_credit selected2483 0 36 4 121087107966 3144629338 (by decide) paid2483_36 chunk2483_36

private theorem chunk2483_40 : ((List.range' 40 4).map selected2483).sum=2051560697 := by
  decide +kernel

private theorem paid2483_44 : (∑ i∈Ico 0 44,selected2483 i)=126283298001 :=
  @UnitPairs282.append_credit selected2483 0 40 4 124231737304 2051560697 (by decide) paid2483_40 chunk2483_40

private theorem chunk2483_44 : ((List.range' 44 4).map selected2483).sum=1197632523 := by
  decide +kernel

private theorem paid2483_48 : (∑ i∈Ico 0 48,selected2483 i)=127480930524 :=
  @UnitPairs282.append_credit selected2483 0 44 4 126283298001 1197632523 (by decide) paid2483_44 chunk2483_44

private theorem chunk2483_48 : ((List.range' 48 4).map selected2483).sum=577015467 := by
  decide +kernel

private theorem paid2483_52 : (∑ i∈Ico 0 52,selected2483 i)=128057945991 :=
  @UnitPairs282.append_credit selected2483 0 48 4 127480930524 577015467 (by decide) paid2483_48 chunk2483_48

private theorem chunk2483_52 : ((List.range' 52 4).map selected2483).sum=184616601 := by
  decide +kernel

private theorem paid2483_56 : (∑ i∈Ico 0 56,selected2483 i)=128242562592 :=
  @UnitPairs282.append_credit selected2483 0 52 4 128057945991 184616601 (by decide) paid2483_52 chunk2483_52

private theorem chunk2483_56 : ((List.range' 56 3).map selected2483).sum=15818080 := by
  decide +kernel

private theorem paid2483_59 : (∑ i∈Ico 0 59,selected2483 i)=128258380672 :=
  @UnitPairs282.append_credit selected2483 0 56 3 128242562592 15818080 (by decide) paid2483_56 chunk2483_56

theorem refund2483 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2483≤((n+1)^2-1)^4) (higher : 2484≤J) :
    (128258380672:ℝ)*1212*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1212 m :=
  @refund_from_read n A 256 2483 2484 J 1212 59 235 128258380672 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2483 2484 1212 59 235 prefix2483
      change (∑ i∈Ico 0 59,selected2483 i) ≤ _ at bound
      rwa [paid2483_59] at bound)

#print axioms refund2483

private def prefix2484 (i : ℕ) : ℕ := #[236, 232, 228, 224, 220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4][i]?.getD 0
private def selected2484 (i : ℕ) : ℕ := rowCredit 256 2484 2485 1212 (min 236 (prefix2484 i)) i

private theorem chunk2484_0 : ((List.range' 0 4).map selected2484).sum=25365732405 := by
  decide +kernel

private theorem paid2484_4 : (∑ i∈Ico 0 4,selected2484 i)=25365732405 :=
  @UnitPairs282.append_credit selected2484 0 0 4 0 25365732405 (by decide) (by simp only [Ico_self,sum_empty]) chunk2484_0

private theorem chunk2484_4 : ((List.range' 4 4).map selected2484).sum=21683405077 := by
  decide +kernel

private theorem paid2484_8 : (∑ i∈Ico 0 8,selected2484 i)=47049137482 :=
  @UnitPairs282.append_credit selected2484 0 4 4 25365732405 21683405077 (by decide) paid2484_4 chunk2484_4

private theorem chunk2484_8 : ((List.range' 8 4).map selected2484).sum=18337750975 := by
  decide +kernel

private theorem paid2484_12 : (∑ i∈Ico 0 12,selected2484 i)=65386888457 :=
  @UnitPairs282.append_credit selected2484 0 8 4 47049137482 18337750975 (by decide) paid2484_8 chunk2484_8

private theorem chunk2484_12 : ((List.range' 12 4).map selected2484).sum=15314236218 := by
  decide +kernel

private theorem paid2484_16 : (∑ i∈Ico 0 16,selected2484 i)=80701124675 :=
  @UnitPairs282.append_credit selected2484 0 12 4 65386888457 15314236218 (by decide) paid2484_12 chunk2484_12

private theorem chunk2484_16 : ((List.range' 16 4).map selected2484).sum=12597987111 := by
  decide +kernel

private theorem paid2484_20 : (∑ i∈Ico 0 20,selected2484 i)=93299111786 :=
  @UnitPairs282.append_credit selected2484 0 16 4 80701124675 12597987111 (by decide) paid2484_16 chunk2484_16

private theorem chunk2484_20 : ((List.range' 20 4).map selected2484).sum=10175967677 := by
  decide +kernel

private theorem paid2484_24 : (∑ i∈Ico 0 24,selected2484 i)=103475079463 :=
  @UnitPairs282.append_credit selected2484 0 20 4 93299111786 10175967677 (by decide) paid2484_20 chunk2484_20

private theorem chunk2484_24 : ((List.range' 24 4).map selected2484).sum=8036835220 := by
  decide +kernel

private theorem paid2484_28 : (∑ i∈Ico 0 28,selected2484 i)=111511914683 :=
  @UnitPairs282.append_credit selected2484 0 24 4 103475079463 8036835220 (by decide) paid2484_24 chunk2484_24

private theorem chunk2484_28 : ((List.range' 28 4).map selected2484).sum=6169574743 := by
  decide +kernel

private theorem paid2484_32 : (∑ i∈Ico 0 32,selected2484 i)=117681489426 :=
  @UnitPairs282.append_credit selected2484 0 28 4 111511914683 6169574743 (by decide) paid2484_28 chunk2484_28

private theorem chunk2484_32 : ((List.range' 32 4).map selected2484).sum=4564580339 := by
  decide +kernel

private theorem paid2484_36 : (∑ i∈Ico 0 36,selected2484 i)=122246069765 :=
  @UnitPairs282.append_credit selected2484 0 32 4 117681489426 4564580339 (by decide) paid2484_32 chunk2484_32

private theorem chunk2484_36 : ((List.range' 36 4).map selected2484).sum=3213131970 := by
  decide +kernel

private theorem paid2484_40 : (∑ i∈Ico 0 40,selected2484 i)=125459201735 :=
  @UnitPairs282.append_credit selected2484 0 36 4 122246069765 3213131970 (by decide) paid2484_36 chunk2484_36

private theorem chunk2484_40 : ((List.range' 40 4).map selected2484).sum=2107613288 := by
  decide +kernel

private theorem paid2484_44 : (∑ i∈Ico 0 44,selected2484 i)=127566815023 :=
  @UnitPairs282.append_credit selected2484 0 40 4 125459201735 2107613288 (by decide) paid2484_40 chunk2484_40

private theorem chunk2484_44 : ((List.range' 44 4).map selected2484).sum=1241039834 := by
  decide +kernel

private theorem paid2484_48 : (∑ i∈Ico 0 48,selected2484 i)=128807854857 :=
  @UnitPairs282.append_credit selected2484 0 44 4 127566815023 1241039834 (by decide) paid2484_44 chunk2484_44

private theorem chunk2484_48 : ((List.range' 48 4).map selected2484).sum=607552051 := by
  decide +kernel

private theorem paid2484_52 : (∑ i∈Ico 0 52,selected2484 i)=129415406908 :=
  @UnitPairs282.append_credit selected2484 0 48 4 128807854857 607552051 (by decide) paid2484_48 chunk2484_48

private theorem chunk2484_52 : ((List.range' 52 4).map selected2484).sum=202022277 := by
  decide +kernel

private theorem paid2484_56 : (∑ i∈Ico 0 56,selected2484 i)=129617429185 :=
  @UnitPairs282.append_credit selected2484 0 52 4 129415406908 202022277 (by decide) paid2484_52 chunk2484_52

private theorem chunk2484_56 : ((List.range' 56 3).map selected2484).sum=20076967 := by
  decide +kernel

private theorem paid2484_59 : (∑ i∈Ico 0 59,selected2484 i)=129637506152 :=
  @UnitPairs282.append_credit selected2484 0 56 3 129617429185 20076967 (by decide) paid2484_56 chunk2484_56

theorem refund2484 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2484≤((n+1)^2-1)^4) (higher : 2485≤J) :
    (129637506152:ℝ)*1212*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1212 m :=
  @refund_from_read n A 256 2484 2485 J 1212 59 236 129637506152 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2484 2485 1212 59 236 prefix2484
      change (∑ i∈Ico 0 59,selected2484 i) ≤ _ at bound
      rwa [paid2484_59] at bound)

#print axioms refund2484

private def prefix2488 (i : ℕ) : ℕ := #[238, 234, 230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 14, 10, 6, 2][i]?.getD 0
private def selected2488 (i : ℕ) : ℕ := rowCredit 256 2488 2489 1212 (min 238 (prefix2488 i)) i

private theorem chunk2488_0 : ((List.range' 0 4).map selected2488).sum=25795208604 := by
  decide +kernel

private theorem paid2488_4 : (∑ i∈Ico 0 4,selected2488 i)=25795208604 :=
  @UnitPairs282.append_credit selected2488 0 0 4 0 25795208604 (by decide) (by simp only [Ico_self,sum_empty]) chunk2488_0

private theorem chunk2488_4 : ((List.range' 4 4).map selected2488).sum=22078454784 := by
  decide +kernel

private theorem paid2488_8 : (∑ i∈Ico 0 8,selected2488 i)=47873663388 :=
  @UnitPairs282.append_credit selected2488 0 4 4 25795208604 22078454784 (by decide) paid2488_4 chunk2488_4

private theorem chunk2488_8 : ((List.range' 8 4).map selected2488).sum=18699364373 := by
  decide +kernel

private theorem paid2488_12 : (∑ i∈Ico 0 12,selected2488 i)=66573027761 :=
  @UnitPairs282.append_credit selected2488 0 8 4 47873663388 18699364373 (by decide) paid2488_8 chunk2488_8

private theorem chunk2488_12 : ((List.range' 12 4).map selected2488).sum=15643341210 := by
  decide +kernel

private theorem paid2488_16 : (∑ i∈Ico 0 16,selected2488 i)=82216368971 :=
  @UnitPairs282.append_credit selected2488 0 12 4 66573027761 15643341210 (by decide) paid2488_12 chunk2488_12

private theorem chunk2488_16 : ((List.range' 16 4).map selected2488).sum=12895420740 := by
  decide +kernel

private theorem paid2488_20 : (∑ i∈Ico 0 20,selected2488 i)=95111789711 :=
  @UnitPairs282.append_credit selected2488 0 16 4 82216368971 12895420740 (by decide) paid2488_16 chunk2488_16

private theorem chunk2488_20 : ((List.range' 20 4).map selected2488).sum=10442487133 := by
  decide +kernel

private theorem paid2488_24 : (∑ i∈Ico 0 24,selected2488 i)=105554276844 :=
  @UnitPairs282.append_credit selected2488 0 20 4 95111789711 10442487133 (by decide) paid2488_20 chunk2488_20

private theorem chunk2488_24 : ((List.range' 24 4).map selected2488).sum=8273134631 := by
  decide +kernel

private theorem paid2488_28 : (∑ i∈Ico 0 28,selected2488 i)=113827411475 :=
  @UnitPairs282.append_credit selected2488 0 24 4 105554276844 8273134631 (by decide) paid2488_24 chunk2488_24

private theorem chunk2488_28 : ((List.range' 28 4).map selected2488).sum=6376267572 := by
  decide +kernel

private theorem paid2488_32 : (∑ i∈Ico 0 32,selected2488 i)=120203679047 :=
  @UnitPairs282.append_credit selected2488 0 28 4 113827411475 6376267572 (by decide) paid2488_28 chunk2488_28

private theorem chunk2488_32 : ((List.range' 32 4).map selected2488).sum=4742208813 := by
  decide +kernel

private theorem paid2488_36 : (∑ i∈Ico 0 36,selected2488 i)=124945887860 :=
  @UnitPairs282.append_credit selected2488 0 32 4 120203679047 4742208813 (by decide) paid2488_32 chunk2488_32

private theorem chunk2488_36 : ((List.range' 36 4).map selected2488).sum=3362164218 := by
  decide +kernel

private theorem paid2488_40 : (∑ i∈Ico 0 40,selected2488 i)=128308052078 :=
  @UnitPairs282.append_credit selected2488 0 36 4 124945887860 3362164218 (by decide) paid2488_36 chunk2488_36

private theorem chunk2488_40 : ((List.range' 40 4).map selected2488).sum=2228451345 := by
  decide +kernel

private theorem paid2488_44 : (∑ i∈Ico 0 44,selected2488 i)=130536503423 :=
  @UnitPairs282.append_credit selected2488 0 40 4 128308052078 2228451345 (by decide) paid2488_40 chunk2488_40

private theorem chunk2488_44 : ((List.range' 44 4).map selected2488).sum=1334004993 := by
  decide +kernel

private theorem paid2488_48 : (∑ i∈Ico 0 48,selected2488 i)=131870508416 :=
  @UnitPairs282.append_credit selected2488 0 44 4 130536503423 1334004993 (by decide) paid2488_44 chunk2488_44

private theorem chunk2488_48 : ((List.range' 48 4).map selected2488).sum=672896345 := by
  decide +kernel

private theorem paid2488_52 : (∑ i∈Ico 0 52,selected2488 i)=132543404761 :=
  @UnitPairs282.append_credit selected2488 0 48 4 131870508416 672896345 (by decide) paid2488_48 chunk2488_48

private theorem chunk2488_52 : ((List.range' 52 4).map selected2488).sum=239921697 := by
  decide +kernel

private theorem paid2488_56 : (∑ i∈Ico 0 56,selected2488 i)=132783326458 :=
  @UnitPairs282.append_credit selected2488 0 52 4 132543404761 239921697 (by decide) paid2488_52 chunk2488_52

private theorem chunk2488_56 : ((List.range' 56 4).map selected2488).sum=30713988 := by
  decide +kernel

private theorem paid2488_60 : (∑ i∈Ico 0 60,selected2488 i)=132814040446 :=
  @UnitPairs282.append_credit selected2488 0 56 4 132783326458 30713988 (by decide) paid2488_56 chunk2488_56

theorem refund2488 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2488≤((n+1)^2-1)^4) (higher : 2489≤J) :
    (132814040446:ℝ)*1212*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1212 m :=
  @refund_from_read n A 256 2488 2489 J 1212 60 238 132814040446 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2488 2489 1212 60 238 prefix2488
      change (∑ i∈Ico 0 60,selected2488 i) ≤ _ at bound
      rwa [paid2488_60] at bound)

#print axioms refund2488

private def prefix2490 (i : ℕ) : ℕ := #[239, 235, 231, 227, 223, 219, 215, 211, 207, 203, 199, 195, 191, 187, 183, 179, 175, 171, 167, 163, 159, 155, 151, 147, 143, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3][i]?.getD 0
private def selected2490 (i : ℕ) : ℕ := rowCredit 256 2490 2491 1212 (min 239 (prefix2490 i)) i

private theorem chunk2490_0 : ((List.range' 0 4).map selected2490).sum=26011106884 := by
  decide +kernel

private theorem paid2490_4 : (∑ i∈Ico 0 4,selected2490 i)=26011106884 :=
  @UnitPairs282.append_credit selected2490 0 0 4 0 26011106884 (by decide) (by simp only [Ico_self,sum_empty]) chunk2490_0

private theorem chunk2490_4 : ((List.range' 4 4).map selected2490).sum=22277143661 := by
  decide +kernel

private theorem paid2490_8 : (∑ i∈Ico 0 8,selected2490 i)=48288250545 :=
  @UnitPairs282.append_credit selected2490 0 4 4 26011106884 22277143661 (by decide) paid2490_4 chunk2490_4

private theorem chunk2490_8 : ((List.range' 8 4).map selected2490).sum=18881339130 := by
  decide +kernel

private theorem paid2490_12 : (∑ i∈Ico 0 12,selected2490 i)=67169589675 :=
  @UnitPairs282.append_credit selected2490 0 8 4 48288250545 18881339130 (by decide) paid2490_8 chunk2490_8

private theorem chunk2490_12 : ((List.range' 12 4).map selected2490).sum=15809066058 := by
  decide +kernel

private theorem paid2490_16 : (∑ i∈Ico 0 16,selected2490 i)=82978655733 :=
  @UnitPairs282.append_credit selected2490 0 12 4 67169589675 15809066058 (by decide) paid2490_12 chunk2490_12

private theorem chunk2490_16 : ((List.range' 16 4).map selected2490).sum=13045314564 := by
  decide +kernel

private theorem paid2490_20 : (∑ i∈Ico 0 20,selected2490 i)=96023970297 :=
  @UnitPairs282.append_credit selected2490 0 16 4 82978655733 13045314564 (by decide) paid2490_16 chunk2490_16

private theorem chunk2490_20 : ((List.range' 20 4).map selected2490).sum=10576928928 := by
  decide +kernel

private theorem paid2490_24 : (∑ i∈Ico 0 24,selected2490 i)=106600899225 :=
  @UnitPairs282.append_credit selected2490 0 20 4 96023970297 10576928928 (by decide) paid2490_20 chunk2490_20

private theorem chunk2490_24 : ((List.range' 24 4).map selected2490).sum=8392472047 := by
  decide +kernel

private theorem paid2490_28 : (∑ i∈Ico 0 28,selected2490 i)=114993371272 :=
  @UnitPairs282.append_credit selected2490 0 24 4 106600899225 8392472047 (by decide) paid2490_24 chunk2490_24

private theorem chunk2490_28 : ((List.range' 28 4).map selected2490).sum=6480808056 := by
  decide +kernel

private theorem paid2490_32 : (∑ i∈Ico 0 32,selected2490 i)=121474179328 :=
  @UnitPairs282.append_credit selected2490 0 28 4 114993371272 6480808056 (by decide) paid2490_28 chunk2490_28

private theorem chunk2490_32 : ((List.range' 32 4).map selected2490).sum=4832224232 := by
  decide +kernel

private theorem paid2490_36 : (∑ i∈Ico 0 36,selected2490 i)=126306403560 :=
  @UnitPairs282.append_credit selected2490 0 32 4 121474179328 4832224232 (by decide) paid2490_32 chunk2490_32

private theorem chunk2490_36 : ((List.range' 36 4).map selected2490).sum=3437889599 := by
  decide +kernel

private theorem paid2490_40 : (∑ i∈Ico 0 40,selected2490 i)=129744293159 :=
  @UnitPairs282.append_credit selected2490 0 36 4 126306403560 3437889599 (by decide) paid2490_36 chunk2490_36

private theorem chunk2490_40 : ((List.range' 40 4).map selected2490).sum=2290088828 := by
  decide +kernel

private theorem paid2490_44 : (∑ i∈Ico 0 44,selected2490 i)=132034381987 :=
  @UnitPairs282.append_credit selected2490 0 40 4 129744293159 2290088828 (by decide) paid2490_40 chunk2490_40

private theorem chunk2490_44 : ((List.range' 44 4).map selected2490).sum=1381716534 := by
  decide +kernel

private theorem paid2490_48 : (∑ i∈Ico 0 48,selected2490 i)=133416098521 :=
  @UnitPairs282.append_credit selected2490 0 44 4 132034381987 1381716534 (by decide) paid2490_44 chunk2490_44

private theorem chunk2490_48 : ((List.range' 48 4).map selected2490).sum=706809447 := by
  decide +kernel

private theorem paid2490_52 : (∑ i∈Ico 0 52,selected2490 i)=134122907968 :=
  @UnitPairs282.append_credit selected2490 0 48 4 133416098521 706809447 (by decide) paid2490_48 chunk2490_48

private theorem chunk2490_52 : ((List.range' 52 4).map selected2490).sum=260126136 := by
  decide +kernel

private theorem paid2490_56 : (∑ i∈Ico 0 56,selected2490 i)=134383034104 :=
  @UnitPairs282.append_credit selected2490 0 52 4 134122907968 260126136 (by decide) paid2490_52 chunk2490_52

private theorem chunk2490_56 : ((List.range' 56 4).map selected2490).sum=37259136 := by
  decide +kernel

private theorem paid2490_60 : (∑ i∈Ico 0 60,selected2490 i)=134420293240 :=
  @UnitPairs282.append_credit selected2490 0 56 4 134383034104 37259136 (by decide) paid2490_56 chunk2490_56

theorem refund2490 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2490≤((n+1)^2-1)^4) (higher : 2491≤J) :
    (134420293240:ℝ)*1212*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1212 m :=
  @refund_from_read n A 256 2490 2491 J 1212 60 239 134420293240 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2490 2491 1212 60 239 prefix2490
      change (∑ i∈Ico 0 60,selected2490 i) ≤ _ at bound
      rwa [paid2490_60] at bound)

#print axioms refund2490

end OppermannP2.D9Terminal.H620Wide
