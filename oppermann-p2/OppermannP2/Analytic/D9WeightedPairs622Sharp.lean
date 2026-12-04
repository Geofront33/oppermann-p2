import OppermannP2.Analytic.D9UnitPairsEarly

/-! Sparse unit cofactor refunds for a weighted opening. -/

namespace OppermannP2.D9Terminal.H622Sharp

open Finset SievePointwise FineD9 UnitPairsEarly
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2495 (i : ℕ) : ℕ := #[241, 237, 233, 229, 225, 221, 217, 213, 209, 205, 201, 197, 193, 189, 185, 181, 177, 173, 169, 165, 161, 157, 153, 149, 145, 141, 137, 133, 129, 125, 121, 117, 113, 109, 105, 101, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1][i]?.getD 0
private def selected2495 (i : ℕ) : ℕ := rowCredit 256 2495 2496 1212 (min 241 (prefix2495 i)) i

private theorem chunk2495_0 : ((List.range' 0 4).map selected2495).sum=26483661375 := by
  decide +kernel

private theorem paid2495_4 : (∑ i∈Ico 0 4,selected2495 i)=26483661375 :=
  @UnitPairs282.append_credit selected2495 0 0 4 0 26483661375 (by decide) (by simp only [Ico_self,sum_empty]) chunk2495_0

private theorem chunk2495_4 : ((List.range' 4 4).map selected2495).sum=22709936503 := by
  decide +kernel

private theorem paid2495_8 : (∑ i∈Ico 0 8,selected2495 i)=49193597878 :=
  @UnitPairs282.append_credit selected2495 0 4 4 26483661375 22709936503 (by decide) paid2495_4 chunk2495_4

private theorem chunk2495_8 : ((List.range' 8 4).map selected2495).sum=19275816357 := by
  decide +kernel

private theorem paid2495_12 : (∑ i∈Ico 0 12,selected2495 i)=68469414235 :=
  @UnitPairs282.append_credit selected2495 0 8 4 49193597878 19275816357 (by decide) paid2495_8 chunk2495_8

private theorem chunk2495_12 : ((List.range' 12 4).map selected2495).sum=16166595717 := by
  decide +kernel

private theorem paid2495_16 : (∑ i∈Ico 0 16,selected2495 i)=84636009952 :=
  @UnitPairs282.append_credit selected2495 0 12 4 68469414235 16166595717 (by decide) paid2495_12 chunk2495_12

private theorem chunk2495_16 : ((List.range' 16 4).map selected2495).sum=13367156890 := by
  decide +kernel

private theorem paid2495_20 : (∑ i∈Ico 0 20,selected2495 i)=98003166842 :=
  @UnitPairs282.append_credit selected2495 0 16 4 84636009952 13367156890 (by decide) paid2495_16 chunk2495_16

private theorem chunk2495_20 : ((List.range' 20 4).map selected2495).sum=10864250012 := by
  decide +kernel

private theorem paid2495_24 : (∑ i∈Ico 0 24,selected2495 i)=108867416854 :=
  @UnitPairs282.append_credit selected2495 0 20 4 98003166842 10864250012 (by decide) paid2495_20 chunk2495_20

private theorem chunk2495_24 : ((List.range' 24 4).map selected2495).sum=8646363320 := by
  decide +kernel

private theorem paid2495_28 : (∑ i∈Ico 0 28,selected2495 i)=117513780174 :=
  @UnitPairs282.append_credit selected2495 0 24 4 108867416854 8646363320 (by decide) paid2495_24 chunk2495_24

private theorem chunk2495_28 : ((List.range' 28 4).map selected2495).sum=6702268533 := by
  decide +kernel

private theorem paid2495_32 : (∑ i∈Ico 0 32,selected2495 i)=124216048707 :=
  @UnitPairs282.append_credit selected2495 0 28 4 117513780174 6702268533 (by decide) paid2495_28 chunk2495_28

private theorem chunk2495_32 : ((List.range' 32 4).map selected2495).sum=5022172135 := by
  decide +kernel

private theorem paid2495_36 : (∑ i∈Ico 0 36,selected2495 i)=129238220842 :=
  @UnitPairs282.append_credit selected2495 0 32 4 124216048707 5022172135 (by decide) paid2495_32 chunk2495_32

private theorem chunk2495_36 : ((List.range' 36 4).map selected2495).sum=3597160681 := by
  decide +kernel

private theorem paid2495_40 : (∑ i∈Ico 0 40,selected2495 i)=132835381523 :=
  @UnitPairs282.append_credit selected2495 0 36 4 129238220842 3597160681 (by decide) paid2495_36 chunk2495_36

private theorem chunk2495_40 : ((List.range' 40 4).map selected2495).sum=2419446176 := by
  decide +kernel

private theorem paid2495_44 : (∑ i∈Ico 0 44,selected2495 i)=135254827699 :=
  @UnitPairs282.append_credit selected2495 0 40 4 132835381523 2419446176 (by decide) paid2495_40 chunk2495_40

private theorem chunk2495_44 : ((List.range' 44 4).map selected2495).sum=1481836358 := by
  decide +kernel

private theorem paid2495_48 : (∑ i∈Ico 0 48,selected2495 i)=136736664057 :=
  @UnitPairs282.append_credit selected2495 0 44 4 135254827699 1481836358 (by decide) paid2495_44 chunk2495_44

private theorem chunk2495_48 : ((List.range' 48 4).map selected2495).sum=778294726 := by
  decide +kernel

private theorem paid2495_52 : (∑ i∈Ico 0 52,selected2495 i)=137514958783 :=
  @UnitPairs282.append_credit selected2495 0 48 4 136736664057 778294726 (by decide) paid2495_48 chunk2495_48

private theorem chunk2495_52 : ((List.range' 52 4).map selected2495).sum=303500899 := by
  decide +kernel

private theorem paid2495_56 : (∑ i∈Ico 0 56,selected2495 i)=137818459682 :=
  @UnitPairs282.append_credit selected2495 0 52 4 137514958783 303500899 (by decide) paid2495_52 chunk2495_52

private theorem chunk2495_56 : ((List.range' 56 4).map selected2495).sum=52964308 := by
  decide +kernel

private theorem paid2495_60 : (∑ i∈Ico 0 60,selected2495 i)=137871423990 :=
  @UnitPairs282.append_credit selected2495 0 56 4 137818459682 52964308 (by decide) paid2495_56 chunk2495_56

private theorem chunk2495_60 : ((List.range' 60 1).map selected2495).sum=18063 := by
  decide +kernel

private theorem paid2495_61 : (∑ i∈Ico 0 61,selected2495 i)=137871442053 :=
  @UnitPairs282.append_credit selected2495 0 60 1 137871423990 18063 (by decide) paid2495_60 chunk2495_60

theorem refund2495 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2495≤((n+1)^2-1)^4) (higher : 2496≤J) :
    (137871442053:ℝ)*1212*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1212 m :=
  @refund_from_read n A 256 2495 2496 J 1212 61 241 137871442053 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2495 2496 1212 61 241 prefix2495
      change (∑ i∈Ico 0 61,selected2495 i) ≤ _ at bound
      rwa [paid2495_61] at bound)

#print axioms refund2495

private def prefix2498 (i : ℕ) : ℕ := #[243, 239, 235, 231, 227, 223, 219, 215, 211, 207, 203, 199, 195, 191, 187, 183, 179, 175, 171, 167, 163, 159, 155, 151, 147, 143, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3][i]?.getD 0
private def selected2498 (i : ℕ) : ℕ := rowCredit 256 2498 2499 1212 (min 243 (prefix2498 i)) i

private theorem chunk2498_0 : ((List.range' 0 4).map selected2498).sum=26882389709 := by
  decide +kernel

private theorem paid2498_4 : (∑ i∈Ico 0 4,selected2498 i)=26882389709 :=
  @UnitPairs282.append_credit selected2498 0 0 4 0 26882389709 (by decide) (by simp only [Ico_self,sum_empty]) chunk2498_0

private theorem chunk2498_4 : ((List.range' 4 4).map selected2498).sum=23079615963 := by
  decide +kernel

private theorem paid2498_8 : (∑ i∈Ico 0 8,selected2498 i)=49962005672 :=
  @UnitPairs282.append_credit selected2498 0 4 4 26882389709 23079615963 (by decide) paid2498_4 chunk2498_4

private theorem chunk2498_8 : ((List.range' 8 4).map selected2498).sum=19616982795 := by
  decide +kernel

private theorem paid2498_12 : (∑ i∈Ico 0 12,selected2498 i)=69578988467 :=
  @UnitPairs282.append_credit selected2498 0 8 4 49962005672 19616982795 (by decide) paid2498_8 chunk2498_8

private theorem chunk2498_12 : ((List.range' 12 4).map selected2498).sum=16479739864 := by
  decide +kernel

private theorem paid2498_16 : (∑ i∈Ico 0 16,selected2498 i)=86058728331 :=
  @UnitPairs282.append_credit selected2498 0 12 4 69578988467 16479739864 (by decide) paid2498_12 chunk2498_12

private theorem chunk2498_16 : ((List.range' 16 4).map selected2498).sum=13652696188 := by
  decide +kernel

private theorem paid2498_20 : (∑ i∈Ico 0 20,selected2498 i)=99711424519 :=
  @UnitPairs282.append_credit selected2498 0 16 4 86058728331 13652696188 (by decide) paid2498_16 chunk2498_16

private theorem chunk2498_20 : ((List.range' 20 4).map selected2498).sum=11122537196 := by
  decide +kernel

private theorem paid2498_24 : (∑ i∈Ico 0 24,selected2498 i)=110833961715 :=
  @UnitPairs282.append_credit selected2498 0 20 4 99711424519 11122537196 (by decide) paid2498_20 chunk2498_20

private theorem chunk2498_24 : ((List.range' 24 4).map selected2498).sum=8877701430 := by
  decide +kernel

private theorem paid2498_28 : (∑ i∈Ico 0 28,selected2498 i)=119711663145 :=
  @UnitPairs282.append_credit selected2498 0 24 4 110833961715 8877701430 (by decide) paid2498_24 chunk2498_24

private theorem chunk2498_28 : ((List.range' 28 4).map selected2498).sum=6906892649 := by
  decide +kernel

private theorem paid2498_32 : (∑ i∈Ico 0 32,selected2498 i)=126618555794 :=
  @UnitPairs282.append_credit selected2498 0 28 4 119711663145 6906892649 (by decide) paid2498_28 chunk2498_28

private theorem chunk2498_32 : ((List.range' 32 4).map selected2498).sum=5200256992 := by
  decide +kernel

private theorem paid2498_36 : (∑ i∈Ico 0 36,selected2498 i)=131818812786 :=
  @UnitPairs282.append_credit selected2498 0 32 4 126618555794 5200256992 (by decide) paid2498_32 chunk2498_32

private theorem chunk2498_36 : ((List.range' 36 4).map selected2498).sum=3748816772 := by
  decide +kernel

private theorem paid2498_40 : (∑ i∈Ico 0 40,selected2498 i)=135567629558 :=
  @UnitPairs282.append_credit selected2498 0 36 4 131818812786 3748816772 (by decide) paid2498_36 chunk2498_36

private theorem chunk2498_40 : ((List.range' 40 4).map selected2498).sum=2544726632 := by
  decide +kernel

private theorem paid2498_44 : (∑ i∈Ico 0 44,selected2498 i)=138112356190 :=
  @UnitPairs282.append_credit selected2498 0 40 4 135567629558 2544726632 (by decide) paid2498_40 chunk2498_40

private theorem chunk2498_44 : ((List.range' 44 4).map selected2498).sum=1580721017 := by
  decide +kernel

private theorem paid2498_48 : (∑ i∈Ico 0 48,selected2498 i)=139693077207 :=
  @UnitPairs282.append_credit selected2498 0 44 4 138112356190 1580721017 (by decide) paid2498_44 chunk2498_44

private theorem chunk2498_48 : ((List.range' 48 4).map selected2498).sum=850700651 := by
  decide +kernel

private theorem paid2498_52 : (∑ i∈Ico 0 52,selected2498 i)=140543777858 :=
  @UnitPairs282.append_credit selected2498 0 48 4 139693077207 850700651 (by decide) paid2498_48 chunk2498_48

private theorem chunk2498_52 : ((List.range' 52 4).map selected2498).sum=349274737 := by
  decide +kernel

private theorem paid2498_56 : (∑ i∈Ico 0 56,selected2498 i)=140893052595 :=
  @UnitPairs282.append_credit selected2498 0 52 4 140543777858 349274737 (by decide) paid2498_52 chunk2498_52

private theorem chunk2498_56 : ((List.range' 56 4).map selected2498).sum=71875547 := by
  decide +kernel

private theorem paid2498_60 : (∑ i∈Ico 0 60,selected2498 i)=140964928142 :=
  @UnitPairs282.append_credit selected2498 0 56 4 140893052595 71875547 (by decide) paid2498_56 chunk2498_56

private theorem chunk2498_60 : ((List.range' 60 1).map selected2498).sum=514436 := by
  decide +kernel

private theorem paid2498_61 : (∑ i∈Ico 0 61,selected2498 i)=140965442578 :=
  @UnitPairs282.append_credit selected2498 0 60 1 140964928142 514436 (by decide) paid2498_60 chunk2498_60

theorem refund2498 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2498≤((n+1)^2-1)^4) (higher : 2499≤J) :
    (140965442578:ℝ)*1212*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1212 m :=
  @refund_from_read n A 256 2498 2499 J 1212 61 243 140965442578 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2498 2499 1212 61 243 prefix2498
      change (∑ i∈Ico 0 61,selected2498 i) ≤ _ at bound
      rwa [paid2498_61] at bound)

#print axioms refund2498

private def prefix2500 (i : ℕ) : ℕ := #[244, 240, 236, 232, 228, 224, 220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4][i]?.getD 0
private def selected2500 (i : ℕ) : ℕ := rowCredit 256 2500 2501 1212 (min 244 (prefix2500 i)) i

private theorem chunk2500_0 : ((List.range' 0 4).map selected2500).sum=27102123297 := by
  decide +kernel

private theorem paid2500_4 : (∑ i∈Ico 0 4,selected2500 i)=27102123297 :=
  @UnitPairs282.append_credit selected2500 0 0 4 0 27102123297 (by decide) (by simp only [Ico_self,sum_empty]) chunk2500_0

private theorem chunk2500_4 : ((List.range' 4 4).map selected2500).sum=23282153878 := by
  decide +kernel

private theorem paid2500_8 : (∑ i∈Ico 0 8,selected2500 i)=50384277175 :=
  @UnitPairs282.append_credit selected2500 0 4 4 27102123297 23282153878 (by decide) paid2500_4 chunk2500_4

private theorem chunk2500_8 : ((List.range' 8 4).map selected2500).sum=19802820736 := by
  decide +kernel

private theorem paid2500_12 : (∑ i∈Ico 0 12,selected2500 i)=70187097911 :=
  @UnitPairs282.append_credit selected2500 0 8 4 50384277175 19802820736 (by decide) paid2500_8 chunk2500_8

private theorem chunk2500_12 : ((List.range' 12 4).map selected2500).sum=16649342986 := by
  decide +kernel

private theorem paid2500_16 : (∑ i∈Ico 0 16,selected2500 i)=86836440897 :=
  @UnitPairs282.append_credit selected2500 0 12 4 70187097911 16649342986 (by decide) paid2500_12 chunk2500_12

private theorem chunk2500_16 : ((List.range' 16 4).map selected2500).sum=13806484468 := by
  decide +kernel

private theorem paid2500_20 : (∑ i∈Ico 0 20,selected2500 i)=100642925365 :=
  @UnitPairs282.append_credit selected2500 0 16 4 86836440897 13806484468 (by decide) paid2500_16 chunk2500_16

private theorem chunk2500_20 : ((List.range' 20 4).map selected2500).sum=11260891073 := by
  decide +kernel

private theorem paid2500_24 : (∑ i∈Ico 0 24,selected2500 i)=111903816438 :=
  @UnitPairs282.append_credit selected2500 0 20 4 100642925365 11260891073 (by decide) paid2500_20 chunk2500_20

private theorem chunk2500_24 : ((List.range' 24 4).map selected2500).sum=9000970400 := by
  decide +kernel

private theorem paid2500_28 : (∑ i∈Ico 0 28,selected2500 i)=120904786838 :=
  @UnitPairs282.append_credit selected2500 0 24 4 111903816438 9000970400 (by decide) paid2500_24 chunk2500_24

private theorem chunk2500_28 : ((List.range' 28 4).map selected2500).sum=7015386400 := by
  decide +kernel

private theorem paid2500_32 : (∑ i∈Ico 0 32,selected2500 i)=127920173238 :=
  @UnitPairs282.append_credit selected2500 0 28 4 120904786838 7015386400 (by decide) paid2500_28 chunk2500_28

private theorem chunk2500_32 : ((List.range' 32 4).map selected2500).sum=5294250044 := by
  decide +kernel

private theorem paid2500_36 : (∑ i∈Ico 0 36,selected2500 i)=133214423282 :=
  @UnitPairs282.append_credit selected2500 0 32 4 127920173238 5294250044 (by decide) paid2500_32 chunk2500_32

private theorem chunk2500_36 : ((List.range' 36 4).map selected2500).sum=3828547211 := by
  decide +kernel

private theorem paid2500_40 : (∑ i∈Ico 0 40,selected2500 i)=137042970493 :=
  @UnitPairs282.append_credit selected2500 0 36 4 133214423282 3828547211 (by decide) paid2500_36 chunk2500_36

private theorem chunk2500_40 : ((List.range' 40 4).map selected2500).sum=2610400420 := by
  decide +kernel

private theorem paid2500_44 : (∑ i∈Ico 0 44,selected2500 i)=139653370913 :=
  @UnitPairs282.append_credit selected2500 0 40 4 137042970493 2610400420 (by decide) paid2500_40 chunk2500_40

private theorem chunk2500_44 : ((List.range' 44 4).map selected2500).sum=1632504213 := by
  decide +kernel

private theorem paid2500_48 : (∑ i∈Ico 0 48,selected2500 i)=141285875126 :=
  @UnitPairs282.append_credit selected2500 0 44 4 139653370913 1632504213 (by decide) paid2500_44 chunk2500_44

private theorem chunk2500_48 : ((List.range' 48 4).map selected2500).sum=888725727 := by
  decide +kernel

private theorem paid2500_52 : (∑ i∈Ico 0 52,selected2500 i)=142174600853 :=
  @UnitPairs282.append_credit selected2500 0 48 4 141285875126 888725727 (by decide) paid2500_48 chunk2500_48

private theorem chunk2500_52 : ((List.range' 52 4).map selected2500).sum=373637230 := by
  decide +kernel

private theorem paid2500_56 : (∑ i∈Ico 0 56,selected2500 i)=142548238083 :=
  @UnitPairs282.append_credit selected2500 0 52 4 142174600853 373637230 (by decide) paid2500_52 chunk2500_52

private theorem chunk2500_56 : ((List.range' 56 4).map selected2500).sum=82631245 := by
  decide +kernel

private theorem paid2500_60 : (∑ i∈Ico 0 60,selected2500 i)=142630869328 :=
  @UnitPairs282.append_credit selected2500 0 56 4 142548238083 82631245 (by decide) paid2500_56 chunk2500_56

private theorem chunk2500_60 : ((List.range' 60 1).map selected2500).sum=1080222 := by
  decide +kernel

private theorem paid2500_61 : (∑ i∈Ico 0 61,selected2500 i)=142631949550 :=
  @UnitPairs282.append_credit selected2500 0 60 1 142630869328 1080222 (by decide) paid2500_60 chunk2500_60

theorem refund2500 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2500≤((n+1)^2-1)^4) (higher : 2501≤J) :
    (142631949550:ℝ)*1212*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1212 m :=
  @refund_from_read n A 256 2500 2501 J 1212 61 244 142631949550 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2500 2501 1212 61 244 prefix2500
      change (∑ i∈Ico 0 61,selected2500 i) ≤ _ at bound
      rwa [paid2500_61] at bound)

#print axioms refund2500

end OppermannP2.D9Terminal.H622Sharp
