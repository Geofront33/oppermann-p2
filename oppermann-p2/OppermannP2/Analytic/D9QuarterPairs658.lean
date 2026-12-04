import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H658

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2634 (i : ℕ) : ℕ := #[207, 203, 199, 195, 191, 187, 183, 179, 175, 171, 167, 163, 159, 155, 151, 147, 143, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2634 (i : ℕ) : ℕ := rowCredit 2634 2635 1288 (min 760 (prefix2634 i)) i

private theorem chunk2634_0 : ((List.range' 0 4).map selected2634).sum=16329758889 := by
  decide +kernel

private theorem paid2634_4 : (∑ i∈Ico 0 4,selected2634 i)=16329758889 :=
  @append_credit selected2634 0 0 4 0 16329758889 (by decide) (by simp only [Ico_self,sum_empty]) chunk2634_0

private theorem chunk2634_4 : ((List.range' 4 4).map selected2634).sum=13683457139 := by
  decide +kernel

private theorem paid2634_8 : (∑ i∈Ico 0 8,selected2634 i)=30013216028 :=
  @append_credit selected2634 0 4 4 16329758889 13683457139 (by decide) paid2634_4 chunk2634_4

private theorem chunk2634_8 : ((List.range' 8 4).map selected2634).sum=11299506058 := by
  decide +kernel

private theorem paid2634_12 : (∑ i∈Ico 0 12,selected2634 i)=41312722086 :=
  @append_credit selected2634 0 8 4 30013216028 11299506058 (by decide) paid2634_8 chunk2634_8

private theorem chunk2634_12 : ((List.range' 12 4).map selected2634).sum=9167165087 := by
  decide +kernel

private theorem paid2634_16 : (∑ i∈Ico 0 16,selected2634 i)=50479887173 :=
  @append_credit selected2634 0 12 4 41312722086 9167165087 (by decide) paid2634_12 chunk2634_12

private theorem chunk2634_16 : ((List.range' 16 4).map selected2634).sum=7277565661 := by
  decide +kernel

private theorem paid2634_20 : (∑ i∈Ico 0 20,selected2634 i)=57757452834 :=
  @append_credit selected2634 0 16 4 50479887173 7277565661 (by decide) paid2634_16 chunk2634_16

private theorem chunk2634_20 : ((List.range' 20 4).map selected2634).sum=5622249979 := by
  decide +kernel

private theorem paid2634_24 : (∑ i∈Ico 0 24,selected2634 i)=63379702813 :=
  @append_credit selected2634 0 20 4 57757452834 5622249979 (by decide) paid2634_20 chunk2634_20

private theorem chunk2634_24 : ((List.range' 24 4).map selected2634).sum=4193150387 := by
  decide +kernel

private theorem paid2634_28 : (∑ i∈Ico 0 28,selected2634 i)=67572853200 :=
  @append_credit selected2634 0 24 4 63379702813 4193150387 (by decide) paid2634_24 chunk2634_24

private theorem chunk2634_28 : ((List.range' 28 4).map selected2634).sum=2983502568 := by
  decide +kernel

private theorem paid2634_32 : (∑ i∈Ico 0 32,selected2634 i)=70556355768 :=
  @append_credit selected2634 0 28 4 67572853200 2983502568 (by decide) paid2634_28 chunk2634_28

private theorem chunk2634_32 : ((List.range' 32 4).map selected2634).sum=1987057088 := by
  decide +kernel

private theorem paid2634_36 : (∑ i∈Ico 0 36,selected2634 i)=72543412856 :=
  @append_credit selected2634 0 32 4 70556355768 1987057088 (by decide) paid2634_32 chunk2634_32

private theorem chunk2634_36 : ((List.range' 36 4).map selected2634).sum=1198167251 := by
  decide +kernel

private theorem paid2634_40 : (∑ i∈Ico 0 40,selected2634 i)=73741580107 :=
  @append_credit selected2634 0 36 4 72543412856 1198167251 (by decide) paid2634_36 chunk2634_36

private theorem chunk2634_40 : ((List.range' 40 4).map selected2634).sum=611996372 := by
  decide +kernel

private theorem paid2634_44 : (∑ i∈Ico 0 44,selected2634 i)=74353576479 :=
  @append_credit selected2634 0 40 4 73741580107 611996372 (by decide) paid2634_40 chunk2634_40

private theorem chunk2634_44 : ((List.range' 44 4).map selected2634).sum=224345872 := by
  decide +kernel

private theorem paid2634_48 : (∑ i∈Ico 0 48,selected2634 i)=74577922351 :=
  @append_credit selected2634 0 44 4 74353576479 224345872 (by decide) paid2634_44 chunk2634_44

private theorem chunk2634_48 : ((List.range' 48 4).map selected2634).sum=31644355 := by
  decide +kernel

private theorem paid2634_52 : (∑ i∈Ico 0 52,selected2634 i)=74609566706 :=
  @append_credit selected2634 0 48 4 74577922351 31644355 (by decide) paid2634_48 chunk2634_48

private theorem chunk2634_52 : ((List.range' 52 4).map selected2634).sum=0 := by
  decide +kernel

private theorem paid2634_56 : (∑ i∈Ico 0 56,selected2634 i)=74609566706 :=
  @append_credit selected2634 0 52 4 74609566706 0 (by decide) paid2634_52 chunk2634_52

private theorem chunk2634_56 : ((List.range' 56 4).map selected2634).sum=0 := by
  decide +kernel

private theorem paid2634_60 : (∑ i∈Ico 0 60,selected2634 i)=74609566706 :=
  @append_credit selected2634 0 56 4 74609566706 0 (by decide) paid2634_56 chunk2634_56

private theorem chunk2634_60 : ((List.range' 60 4).map selected2634).sum=0 := by
  decide +kernel

private theorem paid2634_64 : (∑ i∈Ico 0 64,selected2634 i)=74609566706 :=
  @append_credit selected2634 0 60 4 74609566706 0 (by decide) paid2634_60 chunk2634_60

private theorem chunk2634_64 : ((List.range' 64 4).map selected2634).sum=0 := by
  decide +kernel

private theorem paid2634_68 : (∑ i∈Ico 0 68,selected2634 i)=74609566706 :=
  @append_credit selected2634 0 64 4 74609566706 0 (by decide) paid2634_64 chunk2634_64

private theorem chunk2634_68 : ((List.range' 68 4).map selected2634).sum=0 := by
  decide +kernel

private theorem paid2634_72 : (∑ i∈Ico 0 72,selected2634 i)=74609566706 :=
  @append_credit selected2634 0 68 4 74609566706 0 (by decide) paid2634_68 chunk2634_68

private theorem chunk2634_72 : ((List.range' 72 4).map selected2634).sum=0 := by
  decide +kernel

private theorem paid2634_76 : (∑ i∈Ico 0 76,selected2634 i)=74609566706 :=
  @append_credit selected2634 0 72 4 74609566706 0 (by decide) paid2634_72 chunk2634_72

private theorem chunk2634_76 : ((List.range' 76 4).map selected2634).sum=0 := by
  decide +kernel

private theorem paid2634_80 : (∑ i∈Ico 0 80,selected2634 i)=74609566706 :=
  @append_credit selected2634 0 76 4 74609566706 0 (by decide) paid2634_76 chunk2634_76

private theorem chunk2634_80 : ((List.range' 80 4).map selected2634).sum=0 := by
  decide +kernel

private theorem paid2634_84 : (∑ i∈Ico 0 84,selected2634 i)=74609566706 :=
  @append_credit selected2634 0 80 4 74609566706 0 (by decide) paid2634_80 chunk2634_80

private theorem chunk2634_84 : ((List.range' 84 4).map selected2634).sum=0 := by
  decide +kernel

private theorem paid2634_88 : (∑ i∈Ico 0 88,selected2634 i)=74609566706 :=
  @append_credit selected2634 0 84 4 74609566706 0 (by decide) paid2634_84 chunk2634_84

private theorem chunk2634_88 : ((List.range' 88 4).map selected2634).sum=0 := by
  decide +kernel

private theorem paid2634_92 : (∑ i∈Ico 0 92,selected2634 i)=74609566706 :=
  @append_credit selected2634 0 88 4 74609566706 0 (by decide) paid2634_88 chunk2634_88

private theorem chunk2634_92 : ((List.range' 92 4).map selected2634).sum=0 := by
  decide +kernel

private theorem paid2634_96 : (∑ i∈Ico 0 96,selected2634 i)=74609566706 :=
  @append_credit selected2634 0 92 4 74609566706 0 (by decide) paid2634_92 chunk2634_92

private theorem chunk2634_96 : ((List.range' 96 4).map selected2634).sum=0 := by
  decide +kernel

private theorem paid2634_100 : (∑ i∈Ico 0 100,selected2634 i)=74609566706 :=
  @append_credit selected2634 0 96 4 74609566706 0 (by decide) paid2634_96 chunk2634_96

private theorem chunk2634_100 : ((List.range' 100 2).map selected2634).sum=0 := by
  decide +kernel

private theorem paid2634_102 : (∑ i∈Ico 0 102,selected2634 i)=74609566706 :=
  @append_credit selected2634 0 100 2 74609566706 0 (by decide) paid2634_100 chunk2634_100

theorem refund2634 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2634≤((n+1)^2-1)^4) (higher : 2635≤J) :
    (74609566706:ℝ)*1288*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1288 m :=
  @refund_from_read n A 2634 2635 J 1288 760 74609566706 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2634 2635 1288 760 prefix2634
      change (∑ i∈Ico 0 102,selected2634 i) ≤ _ at bound
      rwa [paid2634_102] at bound)

#print axioms refund2634

private def prefix2646 (i : ℕ) : ℕ := #[213, 209, 205, 201, 197, 193, 189, 185, 181, 177, 173, 169, 165, 161, 157, 153, 149, 145, 141, 137, 133, 129, 125, 121, 117, 113, 109, 105, 101, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2646 (i : ℕ) : ℕ := rowCredit 2646 2647 1288 (min 766 (prefix2646 i)) i

private theorem chunk2646_0 : ((List.range' 0 4).map selected2646).sum=17291158525 := by
  decide +kernel

private theorem paid2646_4 : (∑ i∈Ico 0 4,selected2646 i)=17291158525 :=
  @append_credit selected2646 0 0 4 0 17291158525 (by decide) (by simp only [Ico_self,sum_empty]) chunk2646_0

private theorem chunk2646_4 : ((List.range' 4 4).map selected2646).sum=14561010332 := by
  decide +kernel

private theorem paid2646_8 : (∑ i∈Ico 0 8,selected2646 i)=31852168857 :=
  @append_credit selected2646 0 4 4 17291158525 14561010332 (by decide) paid2646_4 chunk2646_4

private theorem chunk2646_8 : ((List.range' 8 4).map selected2646).sum=12095215422 := by
  decide +kernel

private theorem paid2646_12 : (∑ i∈Ico 0 12,selected2646 i)=43947384279 :=
  @append_credit selected2646 0 8 4 31852168857 12095215422 (by decide) paid2646_8 chunk2646_8

private theorem chunk2646_12 : ((List.range' 12 4).map selected2646).sum=9882821805 := by
  decide +kernel

private theorem paid2646_16 : (∑ i∈Ico 0 16,selected2646 i)=53830206084 :=
  @append_credit selected2646 0 12 4 43947384279 9882821805 (by decide) paid2646_12 chunk2646_12

private theorem chunk2646_16 : ((List.range' 16 4).map selected2646).sum=7914820709 := by
  decide +kernel

private theorem paid2646_20 : (∑ i∈Ico 0 20,selected2646 i)=61745026793 :=
  @append_credit selected2646 0 16 4 53830206084 7914820709 (by decide) paid2646_16 chunk2646_16

private theorem chunk2646_20 : ((List.range' 20 4).map selected2646).sum=6182595962 := by
  decide +kernel

private theorem paid2646_24 : (∑ i∈Ico 0 24,selected2646 i)=67927622755 :=
  @append_credit selected2646 0 20 4 61745026793 6182595962 (by decide) paid2646_20 chunk2646_20

private theorem chunk2646_24 : ((List.range' 24 4).map selected2646).sum=4677881161 := by
  decide +kernel

private theorem paid2646_28 : (∑ i∈Ico 0 28,selected2646 i)=72605503916 :=
  @append_credit selected2646 0 24 4 67927622755 4677881161 (by decide) paid2646_24 chunk2646_24

private theorem chunk2646_28 : ((List.range' 28 4).map selected2646).sum=3393763836 := by
  decide +kernel

private theorem paid2646_32 : (∑ i∈Ico 0 32,selected2646 i)=75999267752 :=
  @append_credit selected2646 0 28 4 72605503916 3393763836 (by decide) paid2646_28 chunk2646_28

private theorem chunk2646_32 : ((List.range' 32 4).map selected2646).sum=2323831779 := by
  decide +kernel

private theorem paid2646_36 : (∑ i∈Ico 0 36,selected2646 i)=78323099531 :=
  @append_credit selected2646 0 32 4 75999267752 2323831779 (by decide) paid2646_32 chunk2646_32

private theorem chunk2646_36 : ((List.range' 36 4).map selected2646).sum=1462255285 := by
  decide +kernel

private theorem paid2646_40 : (∑ i∈Ico 0 40,selected2646 i)=79785354816 :=
  @append_credit selected2646 0 36 4 78323099531 1462255285 (by decide) paid2646_36 chunk2646_36

private theorem chunk2646_40 : ((List.range' 40 4).map selected2646).sum=804029097 := by
  decide +kernel

private theorem paid2646_44 : (∑ i∈Ico 0 44,selected2646 i)=80589383913 :=
  @append_credit selected2646 0 40 4 79785354816 804029097 (by decide) paid2646_40 chunk2646_40

private theorem chunk2646_44 : ((List.range' 44 4).map selected2646).sum=344781887 := by
  decide +kernel

private theorem paid2646_48 : (∑ i∈Ico 0 48,selected2646 i)=80934165800 :=
  @append_credit selected2646 0 44 4 80589383913 344781887 (by decide) paid2646_44 chunk2646_44

private theorem chunk2646_48 : ((List.range' 48 4).map selected2646).sum=80756368 := by
  decide +kernel

private theorem paid2646_52 : (∑ i∈Ico 0 52,selected2646 i)=81014922168 :=
  @append_credit selected2646 0 48 4 80934165800 80756368 (by decide) paid2646_48 chunk2646_48

private theorem chunk2646_52 : ((List.range' 52 4).map selected2646).sum=1511382 := by
  decide +kernel

private theorem paid2646_56 : (∑ i∈Ico 0 56,selected2646 i)=81016433550 :=
  @append_credit selected2646 0 52 4 81014922168 1511382 (by decide) paid2646_52 chunk2646_52

private theorem chunk2646_56 : ((List.range' 56 4).map selected2646).sum=0 := by
  decide +kernel

private theorem paid2646_60 : (∑ i∈Ico 0 60,selected2646 i)=81016433550 :=
  @append_credit selected2646 0 56 4 81016433550 0 (by decide) paid2646_56 chunk2646_56

private theorem chunk2646_60 : ((List.range' 60 4).map selected2646).sum=0 := by
  decide +kernel

private theorem paid2646_64 : (∑ i∈Ico 0 64,selected2646 i)=81016433550 :=
  @append_credit selected2646 0 60 4 81016433550 0 (by decide) paid2646_60 chunk2646_60

private theorem chunk2646_64 : ((List.range' 64 4).map selected2646).sum=0 := by
  decide +kernel

private theorem paid2646_68 : (∑ i∈Ico 0 68,selected2646 i)=81016433550 :=
  @append_credit selected2646 0 64 4 81016433550 0 (by decide) paid2646_64 chunk2646_64

private theorem chunk2646_68 : ((List.range' 68 4).map selected2646).sum=0 := by
  decide +kernel

private theorem paid2646_72 : (∑ i∈Ico 0 72,selected2646 i)=81016433550 :=
  @append_credit selected2646 0 68 4 81016433550 0 (by decide) paid2646_68 chunk2646_68

private theorem chunk2646_72 : ((List.range' 72 4).map selected2646).sum=0 := by
  decide +kernel

private theorem paid2646_76 : (∑ i∈Ico 0 76,selected2646 i)=81016433550 :=
  @append_credit selected2646 0 72 4 81016433550 0 (by decide) paid2646_72 chunk2646_72

private theorem chunk2646_76 : ((List.range' 76 4).map selected2646).sum=0 := by
  decide +kernel

private theorem paid2646_80 : (∑ i∈Ico 0 80,selected2646 i)=81016433550 :=
  @append_credit selected2646 0 76 4 81016433550 0 (by decide) paid2646_76 chunk2646_76

private theorem chunk2646_80 : ((List.range' 80 4).map selected2646).sum=0 := by
  decide +kernel

private theorem paid2646_84 : (∑ i∈Ico 0 84,selected2646 i)=81016433550 :=
  @append_credit selected2646 0 80 4 81016433550 0 (by decide) paid2646_80 chunk2646_80

private theorem chunk2646_84 : ((List.range' 84 4).map selected2646).sum=0 := by
  decide +kernel

private theorem paid2646_88 : (∑ i∈Ico 0 88,selected2646 i)=81016433550 :=
  @append_credit selected2646 0 84 4 81016433550 0 (by decide) paid2646_84 chunk2646_84

private theorem chunk2646_88 : ((List.range' 88 4).map selected2646).sum=0 := by
  decide +kernel

private theorem paid2646_92 : (∑ i∈Ico 0 92,selected2646 i)=81016433550 :=
  @append_credit selected2646 0 88 4 81016433550 0 (by decide) paid2646_88 chunk2646_88

private theorem chunk2646_92 : ((List.range' 92 4).map selected2646).sum=0 := by
  decide +kernel

private theorem paid2646_96 : (∑ i∈Ico 0 96,selected2646 i)=81016433550 :=
  @append_credit selected2646 0 92 4 81016433550 0 (by decide) paid2646_92 chunk2646_92

private theorem chunk2646_96 : ((List.range' 96 4).map selected2646).sum=0 := by
  decide +kernel

private theorem paid2646_100 : (∑ i∈Ico 0 100,selected2646 i)=81016433550 :=
  @append_credit selected2646 0 96 4 81016433550 0 (by decide) paid2646_96 chunk2646_96

private theorem chunk2646_100 : ((List.range' 100 2).map selected2646).sum=0 := by
  decide +kernel

private theorem paid2646_102 : (∑ i∈Ico 0 102,selected2646 i)=81016433550 :=
  @append_credit selected2646 0 100 2 81016433550 0 (by decide) paid2646_100 chunk2646_100

theorem refund2646 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2646≤((n+1)^2-1)^4) (higher : 2647≤J) :
    (81016433550:ℝ)*1288*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1288 m :=
  @refund_from_read n A 2646 2647 J 1288 766 81016433550 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2646 2647 1288 766 prefix2646
      change (∑ i∈Ico 0 102,selected2646 i) ≤ _ at bound
      rwa [paid2646_102] at bound)

#print axioms refund2646

end OppermannP2.D9Terminal.H658
