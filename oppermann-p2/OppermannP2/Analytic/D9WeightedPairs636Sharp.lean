import OppermannP2.Analytic.D9UnitPairsEarly

/-! Sparse unit cofactor refunds for a weighted opening. -/

namespace OppermannP2.D9Terminal.H636Sharp

open Finset SievePointwise FineD9 UnitPairsEarly
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2546 (i : ℕ) : ℕ := #[235, 231, 227, 223, 219, 215, 211, 207, 203, 199, 195, 191, 187, 183, 179, 175, 171, 167, 163, 159, 155, 151, 147, 143, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3][i]?.getD 0
private def selected2546 (i : ℕ) : ℕ := rowCredit 264 2546 2547 1243 (min 235 (prefix2546 i)) i

private theorem chunk2546_0 : ((List.range' 0 4).map selected2546).sum=23376548323 := by
  decide +kernel

private theorem paid2546_4 : (∑ i∈Ico 0 4,selected2546 i)=23376548323 :=
  @UnitPairs282.append_credit selected2546 0 0 4 0 23376548323 (by decide) (by simp only [Ico_self,sum_empty]) chunk2546_0

private theorem chunk2546_4 : ((List.range' 4 4).map selected2546).sum=19979262451 := by
  decide +kernel

private theorem paid2546_8 : (∑ i∈Ico 0 8,selected2546 i)=43355810774 :=
  @UnitPairs282.append_credit selected2546 0 4 4 23376548323 19979262451 (by decide) paid2546_4 chunk2546_4

private theorem chunk2546_8 : ((List.range' 8 4).map selected2546).sum=16891320062 := by
  decide +kernel

private theorem paid2546_12 : (∑ i∈Ico 0 12,selected2546 i)=60247130836 :=
  @UnitPairs282.append_credit selected2546 0 8 4 43355810774 16891320062 (by decide) paid2546_8 chunk2546_8

private theorem chunk2546_12 : ((List.range' 12 4).map selected2546).sum=14098869003 := by
  decide +kernel

private theorem paid2546_16 : (∑ i∈Ico 0 16,selected2546 i)=74345999839 :=
  @UnitPairs282.append_credit selected2546 0 12 4 60247130836 14098869003 (by decide) paid2546_12 chunk2546_12

private theorem chunk2546_16 : ((List.range' 16 4).map selected2546).sum=11589964962 := by
  decide +kernel

private theorem paid2546_20 : (∑ i∈Ico 0 20,selected2546 i)=85935964801 :=
  @UnitPairs282.append_credit selected2546 0 16 4 74345999839 11589964962 (by decide) paid2546_16 chunk2546_16

private theorem chunk2546_20 : ((List.range' 20 4).map selected2546).sum=9352703868 := by
  decide +kernel

private theorem paid2546_24 : (∑ i∈Ico 0 24,selected2546 i)=95288668669 :=
  @UnitPairs282.append_credit selected2546 0 20 4 85935964801 9352703868 (by decide) paid2546_20 chunk2546_20

private theorem chunk2546_24 : ((List.range' 24 4).map selected2546).sum=7376693573 := by
  decide +kernel

private theorem paid2546_28 : (∑ i∈Ico 0 28,selected2546 i)=102665362242 :=
  @UnitPairs282.append_credit selected2546 0 24 4 95288668669 7376693573 (by decide) paid2546_24 chunk2546_24

private theorem chunk2546_28 : ((List.range' 28 4).map selected2546).sum=5652355870 := by
  decide +kernel

private theorem paid2546_32 : (∑ i∈Ico 0 32,selected2546 i)=108317718112 :=
  @UnitPairs282.append_credit selected2546 0 28 4 102665362242 5652355870 (by decide) paid2546_28 chunk2546_28

private theorem chunk2546_32 : ((List.range' 32 4).map selected2546).sum=4171320524 := by
  decide +kernel

private theorem paid2546_36 : (∑ i∈Ico 0 36,selected2546 i)=112489038636 :=
  @UnitPairs282.append_credit selected2546 0 32 4 108317718112 4171320524 (by decide) paid2546_32 chunk2546_32

private theorem chunk2546_36 : ((List.range' 36 4).map selected2546).sum=2925581927 := by
  decide +kernel

private theorem paid2546_40 : (∑ i∈Ico 0 40,selected2546 i)=115414620563 :=
  @UnitPairs282.append_credit selected2546 0 36 4 112489038636 2925581927 (by decide) paid2546_36 chunk2546_36

private theorem chunk2546_40 : ((List.range' 40 4).map selected2546).sum=1908426062 := by
  decide +kernel

private theorem paid2546_44 : (∑ i∈Ico 0 44,selected2546 i)=117323046625 :=
  @UnitPairs282.append_credit selected2546 0 40 4 115414620563 1908426062 (by decide) paid2546_40 chunk2546_40

private theorem chunk2546_44 : ((List.range' 44 4).map selected2546).sum=1113747066 := by
  decide +kernel

private theorem paid2546_48 : (∑ i∈Ico 0 48,selected2546 i)=118436793691 :=
  @UnitPairs282.append_credit selected2546 0 44 4 117323046625 1113747066 (by decide) paid2546_44 chunk2546_44

private theorem chunk2546_48 : ((List.range' 48 4).map selected2546).sum=536157455 := by
  decide +kernel

private theorem paid2546_52 : (∑ i∈Ico 0 52,selected2546 i)=118972951146 :=
  @UnitPairs282.append_credit selected2546 0 48 4 118436793691 536157455 (by decide) paid2546_48 chunk2546_48

private theorem chunk2546_52 : ((List.range' 52 4).map selected2546).sum=171144947 := by
  decide +kernel

private theorem paid2546_56 : (∑ i∈Ico 0 56,selected2546 i)=119144096093 :=
  @UnitPairs282.append_credit selected2546 0 52 4 118972951146 171144947 (by decide) paid2546_52 chunk2546_52

private theorem chunk2546_56 : ((List.range' 56 3).map selected2546).sum=14516158 := by
  decide +kernel

private theorem paid2546_59 : (∑ i∈Ico 0 59,selected2546 i)=119158612251 :=
  @UnitPairs282.append_credit selected2546 0 56 3 119144096093 14516158 (by decide) paid2546_56 chunk2546_56

theorem refund2546 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2546≤((n+1)^2-1)^4) (higher : 2547≤J) :
    (119158612251:ℝ)*1243*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1243 m :=
  @refund_from_read n A 264 2546 2547 J 1243 59 235 119158612251 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2546 2547 1243 59 235 prefix2546
      change (∑ i∈Ico 0 59,selected2546 i) ≤ _ at bound
      rwa [paid2546_59] at bound)

#print axioms refund2546

private def prefix2548 (i : ℕ) : ℕ := #[236, 232, 228, 224, 220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4][i]?.getD 0
private def selected2548 (i : ℕ) : ℕ := rowCredit 264 2548 2549 1243 (min 236 (prefix2548 i)) i

private theorem chunk2548_0 : ((List.range' 0 4).map selected2548).sum=23575081392 := by
  decide +kernel

private theorem paid2548_4 : (∑ i∈Ico 0 4,selected2548 i)=23575081392 :=
  @UnitPairs282.append_credit selected2548 0 0 4 0 23575081392 (by decide) (by simp only [Ico_self,sum_empty]) chunk2548_0

private theorem chunk2548_4 : ((List.range' 4 4).map selected2548).sum=20161888035 := by
  decide +kernel

private theorem paid2548_8 : (∑ i∈Ico 0 8,selected2548 i)=43736969427 :=
  @UnitPairs282.append_credit selected2548 0 4 4 23575081392 20161888035 (by decide) paid2548_4 chunk2548_4

private theorem chunk2548_8 : ((List.range' 8 4).map selected2548).sum=17058479137 := by
  decide +kernel

private theorem paid2548_12 : (∑ i∈Ico 0 12,selected2548 i)=60795448564 :=
  @UnitPairs282.append_credit selected2548 0 8 4 43736969427 17058479137 (by decide) paid2548_8 chunk2548_8

private theorem chunk2548_12 : ((List.range' 12 4).map selected2548).sum=14250964523 := by
  decide +kernel

private theorem paid2548_16 : (∑ i∈Ico 0 16,selected2548 i)=75046413087 :=
  @UnitPairs282.append_credit selected2548 0 12 4 60795448564 14250964523 (by decide) paid2548_12 chunk2548_12

private theorem chunk2548_16 : ((List.range' 16 4).map selected2548).sum=11727371763 := by
  decide +kernel

private theorem paid2548_20 : (∑ i∈Ico 0 20,selected2548 i)=86773784850 :=
  @UnitPairs282.append_credit selected2548 0 16 4 75046413087 11727371763 (by decide) paid2548_16 chunk2548_16

private theorem chunk2548_20 : ((List.range' 20 4).map selected2548).sum=9475758868 := by
  decide +kernel

private theorem paid2548_24 : (∑ i∈Ico 0 24,selected2548 i)=96249543718 :=
  @UnitPairs282.append_credit selected2548 0 20 4 86773784850 9475758868 (by decide) paid2548_20 chunk2548_20

private theorem chunk2548_24 : ((List.range' 24 4).map selected2548).sum=7485701197 := by
  decide +kernel

private theorem paid2548_28 : (∑ i∈Ico 0 28,selected2548 i)=103735244915 :=
  @UnitPairs282.append_credit selected2548 0 24 4 96249543718 7485701197 (by decide) paid2548_24 chunk2548_24

private theorem chunk2548_28 : ((List.range' 28 4).map selected2548).sum=5747586713 := by
  decide +kernel

private theorem paid2548_32 : (∑ i∈Ico 0 32,selected2548 i)=109482831628 :=
  @UnitPairs282.append_credit selected2548 0 28 4 103735244915 5747586713 (by decide) paid2548_28 chunk2548_28

private theorem chunk2548_32 : ((List.range' 32 4).map selected2548).sum=4253016877 := by
  decide +kernel

private theorem paid2548_36 : (∑ i∈Ico 0 36,selected2548 i)=113735848505 :=
  @UnitPairs282.append_credit selected2548 0 32 4 109482831628 4253016877 (by decide) paid2548_32 chunk2548_32

private theorem chunk2548_36 : ((List.range' 36 4).map selected2548).sum=2993948818 := by
  decide +kernel

private theorem paid2548_40 : (∑ i∈Ico 0 40,selected2548 i)=116729797323 :=
  @UnitPairs282.append_credit selected2548 0 36 4 113735848505 2993948818 (by decide) paid2548_36 chunk2548_36

private theorem chunk2548_40 : ((List.range' 40 4).map selected2548).sum=1963639402 := by
  decide +kernel

private theorem paid2548_44 : (∑ i∈Ico 0 44,selected2548 i)=118693436725 :=
  @UnitPairs282.append_credit selected2548 0 40 4 116729797323 1963639402 (by decide) paid2548_40 chunk2548_40

private theorem chunk2548_44 : ((List.range' 44 4).map selected2548).sum=1155950648 := by
  decide +kernel

private theorem paid2548_48 : (∑ i∈Ico 0 48,selected2548 i)=119849387373 :=
  @UnitPairs282.append_credit selected2548 0 44 4 118693436725 1155950648 (by decide) paid2548_44 chunk2548_44

private theorem chunk2548_48 : ((List.range' 48 4).map selected2548).sum=565459422 := by
  decide +kernel

private theorem paid2548_52 : (∑ i∈Ico 0 52,selected2548 i)=120414846795 :=
  @UnitPairs282.append_credit selected2548 0 48 4 119849387373 565459422 (by decide) paid2548_48 chunk2548_48

private theorem chunk2548_52 : ((List.range' 52 4).map selected2548).sum=187620890 := by
  decide +kernel

private theorem paid2548_56 : (∑ i∈Ico 0 56,selected2548 i)=120602467685 :=
  @UnitPairs282.append_credit selected2548 0 52 4 120414846795 187620890 (by decide) paid2548_52 chunk2548_52

private theorem chunk2548_56 : ((List.range' 56 3).map selected2548).sum=18481232 := by
  decide +kernel

private theorem paid2548_59 : (∑ i∈Ico 0 59,selected2548 i)=120620948917 :=
  @UnitPairs282.append_credit selected2548 0 56 3 120602467685 18481232 (by decide) paid2548_56 chunk2548_56

theorem refund2548 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2548≤((n+1)^2-1)^4) (higher : 2549≤J) :
    (120620948917:ℝ)*1243*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1243 m :=
  @refund_from_read n A 264 2548 2549 J 1243 59 236 120620948917 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2548 2549 1243 59 236 prefix2548
      change (∑ i∈Ico 0 59,selected2548 i) ≤ _ at bound
      rwa [paid2548_59] at bound)

#print axioms refund2548

private def prefix2550 (i : ℕ) : ℕ := #[237, 233, 229, 225, 221, 217, 213, 209, 205, 201, 197, 193, 189, 185, 181, 177, 173, 169, 165, 161, 157, 153, 149, 145, 141, 137, 133, 129, 125, 121, 117, 113, 109, 105, 101, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1][i]?.getD 0
private def selected2550 (i : ℕ) : ℕ := rowCredit 264 2550 2551 1243 (min 237 (prefix2550 i)) i

private theorem chunk2550_0 : ((List.range' 0 4).map selected2550).sum=23774339979 := by
  decide +kernel

private theorem paid2550_4 : (∑ i∈Ico 0 4,selected2550 i)=23774339979 :=
  @UnitPairs282.append_credit selected2550 0 0 4 0 23774339979 (by decide) (by simp only [Ico_self,sum_empty]) chunk2550_0

private theorem chunk2550_4 : ((List.range' 4 4).map selected2550).sum=20345241505 := by
  decide +kernel

private theorem paid2550_8 : (∑ i∈Ico 0 8,selected2550 i)=44119581484 :=
  @UnitPairs282.append_credit selected2550 0 4 4 23774339979 20345241505 (by decide) paid2550_4 chunk2550_4

private theorem chunk2550_8 : ((List.range' 8 4).map selected2550).sum=17226368524 := by
  decide +kernel

private theorem paid2550_12 : (∑ i∈Ico 0 12,selected2550 i)=61345950008 :=
  @UnitPairs282.append_credit selected2550 0 8 4 44119581484 17226368524 (by decide) paid2550_8 chunk2550_8

private theorem chunk2550_12 : ((List.range' 12 4).map selected2550).sum=14403792993 := by
  decide +kernel

private theorem paid2550_16 : (∑ i∈Ico 0 16,selected2550 i)=75749743001 :=
  @UnitPairs282.append_credit selected2550 0 12 4 61345950008 14403792993 (by decide) paid2550_12 chunk2550_12

private theorem chunk2550_16 : ((List.range' 16 4).map selected2550).sum=11865514375 := by
  decide +kernel

private theorem paid2550_20 : (∑ i∈Ico 0 20,selected2550 i)=87615257376 :=
  @UnitPairs282.append_credit selected2550 0 16 4 75749743001 11865514375 (by decide) paid2550_16 chunk2550_16

private theorem chunk2550_20 : ((List.range' 20 4).map selected2550).sum=9599552825 := by
  decide +kernel

private theorem paid2550_24 : (∑ i∈Ico 0 24,selected2550 i)=97214810201 :=
  @UnitPairs282.append_credit selected2550 0 20 4 87615257376 9599552825 (by decide) paid2550_20 chunk2550_20

private theorem chunk2550_24 : ((List.range' 24 4).map selected2550).sum=7595451251 := by
  decide +kernel

private theorem paid2550_28 : (∑ i∈Ico 0 28,selected2550 i)=104810261452 :=
  @UnitPairs282.append_credit selected2550 0 24 4 97214810201 7595451251 (by decide) paid2550_24 chunk2550_24

private theorem chunk2550_28 : ((List.range' 28 4).map selected2550).sum=5843563883 := by
  decide +kernel

private theorem paid2550_32 : (∑ i∈Ico 0 32,selected2550 i)=110653825335 :=
  @UnitPairs282.append_credit selected2550 0 28 4 104810261452 5843563883 (by decide) paid2550_28 chunk2550_28

private theorem chunk2550_32 : ((List.range' 32 4).map selected2550).sum=4335463950 := by
  decide +kernel

private theorem paid2550_36 : (∑ i∈Ico 0 36,selected2550 i)=114989289285 :=
  @UnitPairs282.append_credit selected2550 0 32 4 110653825335 4335463950 (by decide) paid2550_32 chunk2550_32

private theorem chunk2550_36 : ((List.range' 36 4).map selected2550).sum=3063071445 := by
  decide +kernel

private theorem paid2550_40 : (∑ i∈Ico 0 40,selected2550 i)=118052360730 :=
  @UnitPairs282.append_credit selected2550 0 36 4 114989289285 3063071445 (by decide) paid2550_36 chunk2550_36

private theorem chunk2550_40 : ((List.range' 40 4).map selected2550).sum=2019614153 := by
  decide +kernel

private theorem paid2550_44 : (∑ i∈Ico 0 44,selected2550 i)=120071974883 :=
  @UnitPairs282.append_credit selected2550 0 40 4 118052360730 2019614153 (by decide) paid2550_40 chunk2550_40

private theorem chunk2550_44 : ((List.range' 44 4).map selected2550).sum=1198922145 := by
  decide +kernel

private theorem paid2550_48 : (∑ i∈Ico 0 48,selected2550 i)=121270897028 :=
  @UnitPairs282.append_credit selected2550 0 44 4 120071974883 1198922145 (by decide) paid2550_44 chunk2550_44

private theorem chunk2550_48 : ((List.range' 48 4).map selected2550).sum=595536715 := by
  decide +kernel

private theorem paid2550_52 : (∑ i∈Ico 0 52,selected2550 i)=121866433743 :=
  @UnitPairs282.append_credit selected2550 0 48 4 121270897028 595536715 (by decide) paid2550_48 chunk2550_48

private theorem chunk2550_52 : ((List.range' 52 4).map selected2550).sum=204880647 := by
  decide +kernel

private theorem paid2550_56 : (∑ i∈Ico 0 56,selected2550 i)=122071314390 :=
  @UnitPairs282.append_credit selected2550 0 52 4 121866433743 204880647 (by decide) paid2550_52 chunk2550_52

private theorem chunk2550_56 : ((List.range' 56 4).map selected2550).sum=23052124 := by
  decide +kernel

private theorem paid2550_60 : (∑ i∈Ico 0 60,selected2550 i)=122094366514 :=
  @UnitPairs282.append_credit selected2550 0 56 4 122071314390 23052124 (by decide) paid2550_56 chunk2550_56

theorem refund2550 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2550≤((n+1)^2-1)^4) (higher : 2551≤J) :
    (122094366514:ℝ)*1243*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1243 m :=
  @refund_from_read n A 264 2550 2551 J 1243 60 237 122094366514 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2550 2551 1243 60 237 prefix2550
      change (∑ i∈Ico 0 60,selected2550 i) ≤ _ at bound
      rwa [paid2550_60] at bound)

#print axioms refund2550

private def prefix2552 (i : ℕ) : ℕ := #[238, 234, 230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 14, 10, 6, 2][i]?.getD 0
private def selected2552 (i : ℕ) : ℕ := rowCredit 264 2552 2553 1243 (min 238 (prefix2552 i)) i

private theorem chunk2552_0 : ((List.range' 0 4).map selected2552).sum=23974322366 := by
  decide +kernel

private theorem paid2552_4 : (∑ i∈Ico 0 4,selected2552 i)=23974322366 :=
  @UnitPairs282.append_credit selected2552 0 0 4 0 23974322366 (by decide) (by simp only [Ico_self,sum_empty]) chunk2552_0

private theorem chunk2552_4 : ((List.range' 4 4).map selected2552).sum=20529321192 := by
  decide +kernel

private theorem paid2552_8 : (∑ i∈Ico 0 8,selected2552 i)=44503643558 :=
  @UnitPairs282.append_credit selected2552 0 4 4 23974322366 20529321192 (by decide) paid2552_4 chunk2552_4

private theorem chunk2552_8 : ((List.range' 8 4).map selected2552).sum=17394986617 := by
  decide +kernel

private theorem paid2552_12 : (∑ i∈Ico 0 12,selected2552 i)=61898630175 :=
  @UnitPairs282.append_credit selected2552 0 8 4 44503643558 17394986617 (by decide) paid2552_8 chunk2552_8

private theorem chunk2552_12 : ((List.range' 12 4).map selected2552).sum=14557352839 := by
  decide +kernel

private theorem paid2552_16 : (∑ i∈Ico 0 16,selected2552 i)=76455983014 :=
  @UnitPairs282.append_credit selected2552 0 12 4 61898630175 14557352839 (by decide) paid2552_12 chunk2552_12

private theorem chunk2552_16 : ((List.range' 16 4).map selected2552).sum=12004391228 := by
  decide +kernel

private theorem paid2552_20 : (∑ i∈Ico 0 20,selected2552 i)=88460374242 :=
  @UnitPairs282.append_credit selected2552 0 16 4 76455983014 12004391228 (by decide) paid2552_16 chunk2552_16

private theorem chunk2552_20 : ((List.range' 20 4).map selected2552).sum=9724084184 := by
  decide +kernel

private theorem paid2552_24 : (∑ i∈Ico 0 24,selected2552 i)=98184458426 :=
  @UnitPairs282.append_credit selected2552 0 20 4 88460374242 9724084184 (by decide) paid2552_20 chunk2552_20

private theorem chunk2552_24 : ((List.range' 24 4).map selected2552).sum=7705942260 := by
  decide +kernel

private theorem paid2552_28 : (∑ i∈Ico 0 28,selected2552 i)=105890400686 :=
  @UnitPairs282.append_credit selected2552 0 24 4 98184458426 7705942260 (by decide) paid2552_24 chunk2552_24

private theorem chunk2552_28 : ((List.range' 28 4).map selected2552).sum=5940285926 := by
  decide +kernel

private theorem paid2552_32 : (∑ i∈Ico 0 32,selected2552 i)=111830686612 :=
  @UnitPairs282.append_credit selected2552 0 28 4 105890400686 5940285926 (by decide) paid2552_28 chunk2552_28

private theorem chunk2552_32 : ((List.range' 32 4).map selected2552).sum=4418660373 := by
  decide +kernel

private theorem paid2552_36 : (∑ i∈Ico 0 36,selected2552 i)=116249346985 :=
  @UnitPairs282.append_credit selected2552 0 32 4 111830686612 4418660373 (by decide) paid2552_32 chunk2552_32

private theorem chunk2552_36 : ((List.range' 36 4).map selected2552).sum=3132948420 := by
  decide +kernel

private theorem paid2552_40 : (∑ i∈Ico 0 40,selected2552 i)=119382295405 :=
  @UnitPairs282.append_credit selected2552 0 36 4 116249346985 3132948420 (by decide) paid2552_36 chunk2552_36

private theorem chunk2552_40 : ((List.range' 40 4).map selected2552).sum=2076348969 := by
  decide +kernel

private theorem paid2552_44 : (∑ i∈Ico 0 44,selected2552 i)=121458644374 :=
  @UnitPairs282.append_credit selected2552 0 40 4 119382295405 2076348969 (by decide) paid2552_40 chunk2552_40

private theorem chunk2552_44 : ((List.range' 44 4).map selected2552).sum=1242660214 := by
  decide +kernel

private theorem paid2552_48 : (∑ i∈Ico 0 48,selected2552 i)=122701304588 :=
  @UnitPairs282.append_credit selected2552 0 44 4 121458644374 1242660214 (by decide) paid2552_44 chunk2552_44

private theorem chunk2552_48 : ((List.range' 48 4).map selected2552).sum=626387998 := by
  decide +kernel

private theorem paid2552_52 : (∑ i∈Ico 0 52,selected2552 i)=123327692586 :=
  @UnitPairs282.append_credit selected2552 0 48 4 122701304588 626387998 (by decide) paid2552_48 chunk2552_48

private theorem chunk2552_52 : ((List.range' 52 4).map selected2552).sum=222922870 := by
  decide +kernel

private theorem paid2552_56 : (∑ i∈Ico 0 56,selected2552 i)=123550615456 :=
  @UnitPairs282.append_credit selected2552 0 52 4 123327692586 222922870 (by decide) paid2552_52 chunk2552_52

private theorem chunk2552_56 : ((List.range' 56 4).map selected2552).sum=28327323 := by
  decide +kernel

private theorem paid2552_60 : (∑ i∈Ico 0 60,selected2552 i)=123578942779 :=
  @UnitPairs282.append_credit selected2552 0 56 4 123550615456 28327323 (by decide) paid2552_56 chunk2552_56

theorem refund2552 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2552≤((n+1)^2-1)^4) (higher : 2553≤J) :
    (123578942779:ℝ)*1243*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1243 m :=
  @refund_from_read n A 264 2552 2553 J 1243 60 238 123578942779 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2552 2553 1243 60 238 prefix2552
      change (∑ i∈Ico 0 60,selected2552 i) ≤ _ at bound
      rwa [paid2552_60] at bound)

#print axioms refund2552

private def prefix2554 (i : ℕ) : ℕ := #[239, 235, 231, 227, 223, 219, 215, 211, 207, 203, 199, 195, 191, 187, 183, 179, 175, 171, 167, 163, 159, 155, 151, 147, 143, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3][i]?.getD 0
private def selected2554 (i : ℕ) : ℕ := rowCredit 264 2554 2555 1243 (min 239 (prefix2554 i)) i

private theorem chunk2554_0 : ((List.range' 0 4).map selected2554).sum=24175026820 := by
  decide +kernel

private theorem paid2554_4 : (∑ i∈Ico 0 4,selected2554 i)=24175026820 :=
  @UnitPairs282.append_credit selected2554 0 0 4 0 24175026820 (by decide) (by simp only [Ico_self,sum_empty]) chunk2554_0

private theorem chunk2554_4 : ((List.range' 4 4).map selected2554).sum=20714125350 := by
  decide +kernel

private theorem paid2554_8 : (∑ i∈Ico 0 8,selected2554 i)=44889152170 :=
  @UnitPairs282.append_credit selected2554 0 4 4 24175026820 20714125350 (by decide) paid2554_4 chunk2554_4

private theorem chunk2554_8 : ((List.range' 8 4).map selected2554).sum=17564331741 := by
  decide +kernel

private theorem paid2554_12 : (∑ i∈Ico 0 12,selected2554 i)=62453483911 :=
  @UnitPairs282.append_credit selected2554 0 8 4 44889152170 17564331741 (by decide) paid2554_8 chunk2554_8

private theorem chunk2554_12 : ((List.range' 12 4).map selected2554).sum=14711642394 := by
  decide +kernel

private theorem paid2554_16 : (∑ i∈Ico 0 16,selected2554 i)=77165126305 :=
  @UnitPairs282.append_credit selected2554 0 12 4 62453483911 14711642394 (by decide) paid2554_12 chunk2554_12

private theorem chunk2554_16 : ((List.range' 16 4).map selected2554).sum=12144000757 := by
  decide +kernel

private theorem paid2554_20 : (∑ i∈Ico 0 20,selected2554 i)=89309127062 :=
  @UnitPairs282.append_credit selected2554 0 16 4 77165126305 12144000757 (by decide) paid2554_16 chunk2554_16

private theorem chunk2554_20 : ((List.range' 20 4).map selected2554).sum=9849351452 := by
  decide +kernel

private theorem paid2554_24 : (∑ i∈Ico 0 24,selected2554 i)=99158478514 :=
  @UnitPairs282.append_credit selected2554 0 20 4 89309127062 9849351452 (by decide) paid2554_20 chunk2554_20

private theorem chunk2554_24 : ((List.range' 24 4).map selected2554).sum=7817172710 := by
  decide +kernel

private theorem paid2554_28 : (∑ i∈Ico 0 28,selected2554 i)=106975651224 :=
  @UnitPairs282.append_credit selected2554 0 24 4 99158478514 7817172710 (by decide) paid2554_24 chunk2554_24

private theorem chunk2554_28 : ((List.range' 28 4).map selected2554).sum=6037751394 := by
  decide +kernel

private theorem paid2554_32 : (∑ i∈Ico 0 32,selected2554 i)=113013402618 :=
  @UnitPairs282.append_credit selected2554 0 28 4 106975651224 6037751394 (by decide) paid2554_28 chunk2554_28

private theorem chunk2554_32 : ((List.range' 32 4).map selected2554).sum=4502604701 := by
  decide +kernel

private theorem paid2554_36 : (∑ i∈Ico 0 36,selected2554 i)=117516007319 :=
  @UnitPairs282.append_credit selected2554 0 32 4 113013402618 4502604701 (by decide) paid2554_32 chunk2554_32

private theorem chunk2554_36 : ((List.range' 36 4).map selected2554).sum=3203578353 := by
  decide +kernel

private theorem paid2554_40 : (∑ i∈Ico 0 40,selected2554 i)=120719585672 :=
  @UnitPairs282.append_credit selected2554 0 36 4 117516007319 3203578353 (by decide) paid2554_36 chunk2554_36

private theorem chunk2554_40 : ((List.range' 40 4).map selected2554).sum=2133842459 := by
  decide +kernel

private theorem paid2554_44 : (∑ i∈Ico 0 44,selected2554 i)=122853428131 :=
  @UnitPairs282.append_credit selected2554 0 40 4 120719585672 2133842459 (by decide) paid2554_40 chunk2554_40

private theorem chunk2554_44 : ((List.range' 44 4).map selected2554).sum=1287163503 := by
  decide +kernel

private theorem paid2554_48 : (∑ i∈Ico 0 48,selected2554 i)=124140591634 :=
  @UnitPairs282.append_credit selected2554 0 44 4 122853428131 1287163503 (by decide) paid2554_44 chunk2554_44

private theorem chunk2554_48 : ((List.range' 48 4).map selected2554).sum=658011934 := by
  decide +kernel

private theorem paid2554_52 : (∑ i∈Ico 0 52,selected2554 i)=124798603568 :=
  @UnitPairs282.append_credit selected2554 0 48 4 124140591634 658011934 (by decide) paid2554_48 chunk2554_48

private theorem chunk2554_52 : ((List.range' 52 4).map selected2554).sum=241746243 := by
  decide +kernel

private theorem paid2554_56 : (∑ i∈Ico 0 56,selected2554 i)=125040349811 :=
  @UnitPairs282.append_credit selected2554 0 52 4 124798603568 241746243 (by decide) paid2554_52 chunk2554_52

private theorem chunk2554_56 : ((List.range' 56 4).map selected2554).sum=34393346 := by
  decide +kernel

private theorem paid2554_60 : (∑ i∈Ico 0 60,selected2554 i)=125074743157 :=
  @UnitPairs282.append_credit selected2554 0 56 4 125040349811 34393346 (by decide) paid2554_56 chunk2554_56

theorem refund2554 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2554≤((n+1)^2-1)^4) (higher : 2555≤J) :
    (125074743157:ℝ)*1243*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1243 m :=
  @refund_from_read n A 264 2554 2555 J 1243 60 239 125074743157 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2554 2555 1243 60 239 prefix2554
      change (∑ i∈Ico 0 60,selected2554 i) ≤ _ at bound
      rwa [paid2554_60] at bound)

#print axioms refund2554

end OppermannP2.D9Terminal.H636Sharp
