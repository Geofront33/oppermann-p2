import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H662

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2648 (i : ℕ) : ℕ := #[214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 14, 10, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2648 (i : ℕ) : ℕ := rowCredit 2648 2649 1296 (min 767 (prefix2648 i)) i

private theorem chunk2648_0 : ((List.range' 0 4).map selected2648).sum=17154062205 := by
  decide +kernel

private theorem paid2648_4 : (∑ i∈Ico 0 4,selected2648 i)=17154062205 :=
  @append_credit selected2648 0 0 4 0 17154062205 (by decide) (by simp only [Ico_self,sum_empty]) chunk2648_0

private theorem chunk2648_4 : ((List.range' 4 4).map selected2648).sum=14456470731 := by
  decide +kernel

private theorem paid2648_8 : (∑ i∈Ico 0 8,selected2648 i)=31610532936 :=
  @append_credit selected2648 0 4 4 17154062205 14456470731 (by decide) paid2648_4 chunk2648_4

private theorem chunk2648_8 : ((List.range' 8 4).map selected2648).sum=12019219602 := by
  decide +kernel

private theorem paid2648_12 : (∑ i∈Ico 0 12,selected2648 i)=43629752538 :=
  @append_credit selected2648 0 8 4 31610532936 12019219602 (by decide) paid2648_8 chunk2648_8

private theorem chunk2648_12 : ((List.range' 12 4).map selected2648).sum=9831481359 := by
  decide +kernel

private theorem paid2648_16 : (∑ i∈Ico 0 16,selected2648 i)=53461233897 :=
  @append_credit selected2648 0 12 4 43629752538 9831481359 (by decide) paid2648_12 chunk2648_12

private theorem chunk2648_16 : ((List.range' 16 4).map selected2648).sum=7884351365 := by
  decide +kernel

private theorem paid2648_20 : (∑ i∈Ico 0 20,selected2648 i)=61345585262 :=
  @append_credit selected2648 0 16 4 53461233897 7884351365 (by decide) paid2648_16 chunk2648_16

private theorem chunk2648_20 : ((List.range' 20 4).map selected2648).sum=6169308875 := by
  decide +kernel

private theorem paid2648_24 : (∑ i∈Ico 0 24,selected2648 i)=67514894137 :=
  @append_credit selected2648 0 20 4 61345585262 6169308875 (by decide) paid2648_20 chunk2648_20

private theorem chunk2648_24 : ((List.range' 24 4).map selected2648).sum=4678170962 := by
  decide +kernel

private theorem paid2648_28 : (∑ i∈Ico 0 28,selected2648 i)=72193065099 :=
  @append_credit selected2648 0 24 4 67514894137 4678170962 (by decide) paid2648_24 chunk2648_24

private theorem chunk2648_28 : ((List.range' 28 4).map selected2648).sum=3404094624 := by
  decide +kernel

private theorem paid2648_32 : (∑ i∈Ico 0 32,selected2648 i)=75597159723 :=
  @append_credit selected2648 0 28 4 72193065099 3404094624 (by decide) paid2648_28 chunk2648_28

private theorem chunk2648_32 : ((List.range' 32 4).map selected2648).sum=2340726625 := by
  decide +kernel

private theorem paid2648_36 : (∑ i∈Ico 0 36,selected2648 i)=77937886348 :=
  @append_credit selected2648 0 32 4 75597159723 2340726625 (by decide) paid2648_32 chunk2648_32

private theorem chunk2648_36 : ((List.range' 36 4).map selected2648).sum=1482283428 := by
  decide +kernel

private theorem paid2648_40 : (∑ i∈Ico 0 40,selected2648 i)=79420169776 :=
  @append_credit selected2648 0 36 4 77937886348 1482283428 (by decide) paid2648_36 chunk2648_36

private theorem chunk2648_40 : ((List.range' 40 4).map selected2648).sum=823794425 := by
  decide +kernel

private theorem paid2648_44 : (∑ i∈Ico 0 44,selected2648 i)=80243964201 :=
  @append_credit selected2648 0 40 4 79420169776 823794425 (by decide) paid2648_40 chunk2648_40

private theorem chunk2648_44 : ((List.range' 44 4).map selected2648).sum=360911711 := by
  decide +kernel

private theorem paid2648_48 : (∑ i∈Ico 0 48,selected2648 i)=80604875912 :=
  @append_credit selected2648 0 44 4 80243964201 360911711 (by decide) paid2648_44 chunk2648_44

private theorem chunk2648_48 : ((List.range' 48 4).map selected2648).sum=89888750 := by
  decide +kernel

private theorem paid2648_52 : (∑ i∈Ico 0 52,selected2648 i)=80694764662 :=
  @append_credit selected2648 0 48 4 80604875912 89888750 (by decide) paid2648_48 chunk2648_48

private theorem chunk2648_52 : ((List.range' 52 4).map selected2648).sum=2402960 := by
  decide +kernel

private theorem paid2648_56 : (∑ i∈Ico 0 56,selected2648 i)=80697167622 :=
  @append_credit selected2648 0 52 4 80694764662 2402960 (by decide) paid2648_52 chunk2648_52

private theorem chunk2648_56 : ((List.range' 56 4).map selected2648).sum=0 := by
  decide +kernel

private theorem paid2648_60 : (∑ i∈Ico 0 60,selected2648 i)=80697167622 :=
  @append_credit selected2648 0 56 4 80697167622 0 (by decide) paid2648_56 chunk2648_56

private theorem chunk2648_60 : ((List.range' 60 4).map selected2648).sum=0 := by
  decide +kernel

private theorem paid2648_64 : (∑ i∈Ico 0 64,selected2648 i)=80697167622 :=
  @append_credit selected2648 0 60 4 80697167622 0 (by decide) paid2648_60 chunk2648_60

private theorem chunk2648_64 : ((List.range' 64 4).map selected2648).sum=0 := by
  decide +kernel

private theorem paid2648_68 : (∑ i∈Ico 0 68,selected2648 i)=80697167622 :=
  @append_credit selected2648 0 64 4 80697167622 0 (by decide) paid2648_64 chunk2648_64

private theorem chunk2648_68 : ((List.range' 68 4).map selected2648).sum=0 := by
  decide +kernel

private theorem paid2648_72 : (∑ i∈Ico 0 72,selected2648 i)=80697167622 :=
  @append_credit selected2648 0 68 4 80697167622 0 (by decide) paid2648_68 chunk2648_68

private theorem chunk2648_72 : ((List.range' 72 4).map selected2648).sum=0 := by
  decide +kernel

private theorem paid2648_76 : (∑ i∈Ico 0 76,selected2648 i)=80697167622 :=
  @append_credit selected2648 0 72 4 80697167622 0 (by decide) paid2648_72 chunk2648_72

private theorem chunk2648_76 : ((List.range' 76 4).map selected2648).sum=0 := by
  decide +kernel

private theorem paid2648_80 : (∑ i∈Ico 0 80,selected2648 i)=80697167622 :=
  @append_credit selected2648 0 76 4 80697167622 0 (by decide) paid2648_76 chunk2648_76

private theorem chunk2648_80 : ((List.range' 80 4).map selected2648).sum=0 := by
  decide +kernel

private theorem paid2648_84 : (∑ i∈Ico 0 84,selected2648 i)=80697167622 :=
  @append_credit selected2648 0 80 4 80697167622 0 (by decide) paid2648_80 chunk2648_80

private theorem chunk2648_84 : ((List.range' 84 4).map selected2648).sum=0 := by
  decide +kernel

private theorem paid2648_88 : (∑ i∈Ico 0 88,selected2648 i)=80697167622 :=
  @append_credit selected2648 0 84 4 80697167622 0 (by decide) paid2648_84 chunk2648_84

private theorem chunk2648_88 : ((List.range' 88 4).map selected2648).sum=0 := by
  decide +kernel

private theorem paid2648_92 : (∑ i∈Ico 0 92,selected2648 i)=80697167622 :=
  @append_credit selected2648 0 88 4 80697167622 0 (by decide) paid2648_88 chunk2648_88

private theorem chunk2648_92 : ((List.range' 92 4).map selected2648).sum=0 := by
  decide +kernel

private theorem paid2648_96 : (∑ i∈Ico 0 96,selected2648 i)=80697167622 :=
  @append_credit selected2648 0 92 4 80697167622 0 (by decide) paid2648_92 chunk2648_92

private theorem chunk2648_96 : ((List.range' 96 4).map selected2648).sum=0 := by
  decide +kernel

private theorem paid2648_100 : (∑ i∈Ico 0 100,selected2648 i)=80697167622 :=
  @append_credit selected2648 0 96 4 80697167622 0 (by decide) paid2648_96 chunk2648_96

private theorem chunk2648_100 : ((List.range' 100 2).map selected2648).sum=0 := by
  decide +kernel

private theorem paid2648_102 : (∑ i∈Ico 0 102,selected2648 i)=80697167622 :=
  @append_credit selected2648 0 100 2 80697167622 0 (by decide) paid2648_100 chunk2648_100

theorem refund2648 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2648≤((n+1)^2-1)^4) (higher : 2649≤J) :
    (80697167622:ℝ)*1296*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1296 m :=
  @refund_from_read n A 2648 2649 J 1296 767 80697167622 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2648 2649 1296 767 prefix2648
      change (∑ i∈Ico 0 102,selected2648 i) ≤ _ at bound
      rwa [paid2648_102] at bound)

#print axioms refund2648

private def prefix2662 (i : ℕ) : ℕ := #[221, 217, 213, 209, 205, 201, 197, 193, 189, 185, 181, 177, 173, 169, 165, 161, 157, 153, 149, 145, 141, 137, 133, 129, 125, 121, 117, 113, 109, 105, 101, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2662 (i : ℕ) : ℕ := rowCredit 2662 2663 1296 (min 774 (prefix2662 i)) i

private theorem chunk2662_0 : ((List.range' 0 4).map selected2662).sum=18294405213 := by
  decide +kernel

private theorem paid2662_4 : (∑ i∈Ico 0 4,selected2662 i)=18294405213 :=
  @append_credit selected2662 0 0 4 0 18294405213 (by decide) (by simp only [Ico_self,sum_empty]) chunk2662_0

private theorem chunk2662_4 : ((List.range' 4 4).map selected2662).sum=15500283515 := by
  decide +kernel

private theorem paid2662_8 : (∑ i∈Ico 0 8,selected2662 i)=33794688728 :=
  @append_credit selected2662 0 4 4 18294405213 15500283515 (by decide) paid2662_4 chunk2662_4

private theorem chunk2662_8 : ((List.range' 8 4).map selected2662).sum=12968856570 := by
  decide +kernel

private theorem paid2662_12 : (∑ i∈Ico 0 12,selected2662 i)=46763545298 :=
  @append_credit selected2662 0 8 4 33794688728 12968856570 (by decide) paid2662_8 chunk2662_8

private theorem chunk2662_12 : ((List.range' 12 4).map selected2662).sum=10689054012 := by
  decide +kernel

private theorem paid2662_16 : (∑ i∈Ico 0 16,selected2662 i)=57452599310 :=
  @append_credit selected2662 0 12 4 46763545298 10689054012 (by decide) paid2662_12 chunk2662_12

private theorem chunk2662_16 : ((List.range' 16 4).map selected2662).sum=8651813699 := by
  decide +kernel

private theorem paid2662_20 : (∑ i∈Ico 0 20,selected2662 i)=66104413009 :=
  @append_credit selected2662 0 16 4 57452599310 8651813699 (by decide) paid2662_16 chunk2662_16

private theorem chunk2662_20 : ((List.range' 20 4).map selected2662).sum=6848436401 := by
  decide +kernel

private theorem paid2662_24 : (∑ i∈Ico 0 24,selected2662 i)=72952849410 :=
  @append_credit selected2662 0 20 4 66104413009 6848436401 (by decide) paid2662_20 chunk2662_20

private theorem chunk2662_24 : ((List.range' 24 4).map selected2662).sum=5270511914 := by
  decide +kernel

private theorem paid2662_28 : (∑ i∈Ico 0 28,selected2662 i)=78223361324 :=
  @append_credit selected2662 0 24 4 72952849410 5270511914 (by decide) paid2662_24 chunk2662_24

private theorem chunk2662_28 : ((List.range' 28 4).map selected2662).sum=3911031699 := by
  decide +kernel

private theorem paid2662_32 : (∑ i∈Ico 0 32,selected2662 i)=82134393023 :=
  @append_credit selected2662 0 28 4 78223361324 3911031699 (by decide) paid2662_28 chunk2662_28

private theorem chunk2662_32 : ((List.range' 32 4).map selected2662).sum=2763460244 := by
  decide +kernel

private theorem paid2662_36 : (∑ i∈Ico 0 36,selected2662 i)=84897853267 :=
  @append_credit selected2662 0 32 4 82134393023 2763460244 (by decide) paid2662_32 chunk2662_32

private theorem chunk2662_36 : ((List.range' 36 4).map selected2662).sum=1821807418 := by
  decide +kernel

private theorem paid2662_40 : (∑ i∈Ico 0 40,selected2662 i)=86719660685 :=
  @append_credit selected2662 0 36 4 84897853267 1821807418 (by decide) paid2662_36 chunk2662_36

private theorem chunk2662_40 : ((List.range' 40 4).map selected2662).sum=1080914385 := by
  decide +kernel

private theorem paid2662_44 : (∑ i∈Ico 0 44,selected2662 i)=87800575070 :=
  @append_credit selected2662 0 40 4 86719660685 1080914385 (by decide) paid2662_40 chunk2662_40

private theorem chunk2662_44 : ((List.range' 44 4).map selected2662).sum=536241822 := by
  decide +kernel

private theorem paid2662_48 : (∑ i∈Ico 0 48,selected2662 i)=88336816892 :=
  @append_credit selected2662 0 44 4 87800575070 536241822 (by decide) paid2662_44 chunk2662_44

private theorem chunk2662_48 : ((List.range' 48 4).map selected2662).sum=183836335 := by
  decide +kernel

private theorem paid2662_52 : (∑ i∈Ico 0 52,selected2662 i)=88520653227 :=
  @append_credit selected2662 0 48 4 88336816892 183836335 (by decide) paid2662_48 chunk2662_48

private theorem chunk2662_52 : ((List.range' 52 4).map selected2662).sum=20390624 := by
  decide +kernel

private theorem paid2662_56 : (∑ i∈Ico 0 56,selected2662 i)=88541043851 :=
  @append_credit selected2662 0 52 4 88520653227 20390624 (by decide) paid2662_52 chunk2662_52

private theorem chunk2662_56 : ((List.range' 56 4).map selected2662).sum=0 := by
  decide +kernel

private theorem paid2662_60 : (∑ i∈Ico 0 60,selected2662 i)=88541043851 :=
  @append_credit selected2662 0 56 4 88541043851 0 (by decide) paid2662_56 chunk2662_56

private theorem chunk2662_60 : ((List.range' 60 4).map selected2662).sum=0 := by
  decide +kernel

private theorem paid2662_64 : (∑ i∈Ico 0 64,selected2662 i)=88541043851 :=
  @append_credit selected2662 0 60 4 88541043851 0 (by decide) paid2662_60 chunk2662_60

private theorem chunk2662_64 : ((List.range' 64 4).map selected2662).sum=0 := by
  decide +kernel

private theorem paid2662_68 : (∑ i∈Ico 0 68,selected2662 i)=88541043851 :=
  @append_credit selected2662 0 64 4 88541043851 0 (by decide) paid2662_64 chunk2662_64

private theorem chunk2662_68 : ((List.range' 68 4).map selected2662).sum=0 := by
  decide +kernel

private theorem paid2662_72 : (∑ i∈Ico 0 72,selected2662 i)=88541043851 :=
  @append_credit selected2662 0 68 4 88541043851 0 (by decide) paid2662_68 chunk2662_68

private theorem chunk2662_72 : ((List.range' 72 4).map selected2662).sum=0 := by
  decide +kernel

private theorem paid2662_76 : (∑ i∈Ico 0 76,selected2662 i)=88541043851 :=
  @append_credit selected2662 0 72 4 88541043851 0 (by decide) paid2662_72 chunk2662_72

private theorem chunk2662_76 : ((List.range' 76 4).map selected2662).sum=0 := by
  decide +kernel

private theorem paid2662_80 : (∑ i∈Ico 0 80,selected2662 i)=88541043851 :=
  @append_credit selected2662 0 76 4 88541043851 0 (by decide) paid2662_76 chunk2662_76

private theorem chunk2662_80 : ((List.range' 80 4).map selected2662).sum=0 := by
  decide +kernel

private theorem paid2662_84 : (∑ i∈Ico 0 84,selected2662 i)=88541043851 :=
  @append_credit selected2662 0 80 4 88541043851 0 (by decide) paid2662_80 chunk2662_80

private theorem chunk2662_84 : ((List.range' 84 4).map selected2662).sum=0 := by
  decide +kernel

private theorem paid2662_88 : (∑ i∈Ico 0 88,selected2662 i)=88541043851 :=
  @append_credit selected2662 0 84 4 88541043851 0 (by decide) paid2662_84 chunk2662_84

private theorem chunk2662_88 : ((List.range' 88 4).map selected2662).sum=0 := by
  decide +kernel

private theorem paid2662_92 : (∑ i∈Ico 0 92,selected2662 i)=88541043851 :=
  @append_credit selected2662 0 88 4 88541043851 0 (by decide) paid2662_88 chunk2662_88

private theorem chunk2662_92 : ((List.range' 92 4).map selected2662).sum=0 := by
  decide +kernel

private theorem paid2662_96 : (∑ i∈Ico 0 96,selected2662 i)=88541043851 :=
  @append_credit selected2662 0 92 4 88541043851 0 (by decide) paid2662_92 chunk2662_92

private theorem chunk2662_96 : ((List.range' 96 4).map selected2662).sum=0 := by
  decide +kernel

private theorem paid2662_100 : (∑ i∈Ico 0 100,selected2662 i)=88541043851 :=
  @append_credit selected2662 0 96 4 88541043851 0 (by decide) paid2662_96 chunk2662_96

private theorem chunk2662_100 : ((List.range' 100 2).map selected2662).sum=0 := by
  decide +kernel

private theorem paid2662_102 : (∑ i∈Ico 0 102,selected2662 i)=88541043851 :=
  @append_credit selected2662 0 100 2 88541043851 0 (by decide) paid2662_100 chunk2662_100

theorem refund2662 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2662≤((n+1)^2-1)^4) (higher : 2663≤J) :
    (88541043851:ℝ)*1296*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1296 m :=
  @refund_from_read n A 2662 2663 J 1296 774 88541043851 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2662 2663 1296 774 prefix2662
      change (∑ i∈Ico 0 102,selected2662 i) ≤ _ at bound
      rwa [paid2662_102] at bound)

#print axioms refund2662

end OppermannP2.D9Terminal.H662
