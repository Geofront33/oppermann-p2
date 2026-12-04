import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H680

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2720 (i : ℕ) : ℕ := #[250, 246, 242, 238, 234, 230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 21, 17, 13, 9, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2720 (i : ℕ) : ℕ := rowCredit 2720 2721 1330 (min 803 (prefix2720 i)) i

private theorem chunk2720_0 : ((List.range' 0 4).map selected2720).sum=21760513136 := by
  decide +kernel

private theorem paid2720_4 : (∑ i∈Ico 0 4,selected2720 i)=21760513136 :=
  @append_credit selected2720 0 0 4 0 21760513136 (by decide) (by simp only [Ico_self,sum_empty]) chunk2720_0

private theorem chunk2720_4 : ((List.range' 4 4).map selected2720).sum=18782980016 := by
  decide +kernel

private theorem paid2720_8 : (∑ i∈Ico 0 8,selected2720 i)=40543493152 :=
  @append_credit selected2720 0 4 4 21760513136 18782980016 (by decide) paid2720_4 chunk2720_4

private theorem chunk2720_8 : ((List.range' 8 4).map selected2720).sum=16060206152 := by
  decide +kernel

private theorem paid2720_12 : (∑ i∈Ico 0 12,selected2720 i)=56603699304 :=
  @append_credit selected2720 0 8 4 40543493152 16060206152 (by decide) paid2720_8 chunk2720_8

private theorem chunk2720_12 : ((List.range' 12 4).map selected2720).sum=13580840377 := by
  decide +kernel

private theorem paid2720_16 : (∑ i∈Ico 0 16,selected2720 i)=70184539681 :=
  @append_credit selected2720 0 12 4 56603699304 13580840377 (by decide) paid2720_12 chunk2720_12

private theorem chunk2720_16 : ((List.range' 16 4).map selected2720).sum=11335763273 := by
  decide +kernel

private theorem paid2720_20 : (∑ i∈Ico 0 20,selected2720 i)=81520302954 :=
  @append_credit selected2720 0 16 4 70184539681 11335763273 (by decide) paid2720_16 chunk2720_16

private theorem chunk2720_20 : ((List.range' 20 4).map selected2720).sum=9316115891 := by
  decide +kernel

private theorem paid2720_24 : (∑ i∈Ico 0 24,selected2720 i)=90836418845 :=
  @append_credit selected2720 0 20 4 81520302954 9316115891 (by decide) paid2720_20 chunk2720_20

private theorem chunk2720_24 : ((List.range' 24 4).map selected2720).sum=7513102280 := by
  decide +kernel

private theorem paid2720_28 : (∑ i∈Ico 0 28,selected2720 i)=98349521125 :=
  @append_credit selected2720 0 24 4 90836418845 7513102280 (by decide) paid2720_24 chunk2720_24

private theorem chunk2720_28 : ((List.range' 28 4).map selected2720).sum=5919502008 := by
  decide +kernel

private theorem paid2720_32 : (∑ i∈Ico 0 32,selected2720 i)=104269023133 :=
  @append_credit selected2720 0 28 4 98349521125 5919502008 (by decide) paid2720_28 chunk2720_28

private theorem chunk2720_32 : ((List.range' 32 4).map selected2720).sum=4528474101 := by
  decide +kernel

private theorem paid2720_36 : (∑ i∈Ico 0 36,selected2720 i)=108797497234 :=
  @append_credit selected2720 0 32 4 104269023133 4528474101 (by decide) paid2720_32 chunk2720_32

private theorem chunk2720_36 : ((List.range' 36 4).map selected2720).sum=3333580802 := by
  decide +kernel

private theorem paid2720_40 : (∑ i∈Ico 0 40,selected2720 i)=112131078036 :=
  @append_credit selected2720 0 36 4 108797497234 3333580802 (by decide) paid2720_36 chunk2720_36

private theorem chunk2720_40 : ((List.range' 40 4).map selected2720).sum=2329247716 := by
  decide +kernel

private theorem paid2720_44 : (∑ i∈Ico 0 44,selected2720 i)=114460325752 :=
  @append_credit selected2720 0 40 4 112131078036 2329247716 (by decide) paid2720_40 chunk2720_40

private theorem chunk2720_44 : ((List.range' 44 4).map selected2720).sum=1510477027 := by
  decide +kernel

private theorem paid2720_48 : (∑ i∈Ico 0 48,selected2720 i)=115970802779 :=
  @append_credit selected2720 0 44 4 114460325752 1510477027 (by decide) paid2720_44 chunk2720_44

private theorem chunk2720_48 : ((List.range' 48 4).map selected2720).sum=872754791 := by
  decide +kernel

private theorem paid2720_52 : (∑ i∈Ico 0 52,selected2720 i)=116843557570 :=
  @append_credit selected2720 0 48 4 115970802779 872754791 (by decide) paid2720_48 chunk2720_48

private theorem chunk2720_52 : ((List.range' 52 4).map selected2720).sum=412167168 := by
  decide +kernel

private theorem paid2720_56 : (∑ i∈Ico 0 56,selected2720 i)=117255724738 :=
  @append_credit selected2720 0 52 4 116843557570 412167168 (by decide) paid2720_52 chunk2720_52

private theorem chunk2720_56 : ((List.range' 56 4).map selected2720).sum=125351856 := by
  decide +kernel

private theorem paid2720_60 : (∑ i∈Ico 0 60,selected2720 i)=117381076594 :=
  @append_credit selected2720 0 56 4 117255724738 125351856 (by decide) paid2720_56 chunk2720_56

private theorem chunk2720_60 : ((List.range' 60 4).map selected2720).sum=8714185 := by
  decide +kernel

private theorem paid2720_64 : (∑ i∈Ico 0 64,selected2720 i)=117389790779 :=
  @append_credit selected2720 0 60 4 117381076594 8714185 (by decide) paid2720_60 chunk2720_60

private theorem chunk2720_64 : ((List.range' 64 4).map selected2720).sum=0 := by
  decide +kernel

private theorem paid2720_68 : (∑ i∈Ico 0 68,selected2720 i)=117389790779 :=
  @append_credit selected2720 0 64 4 117389790779 0 (by decide) paid2720_64 chunk2720_64

private theorem chunk2720_68 : ((List.range' 68 4).map selected2720).sum=0 := by
  decide +kernel

private theorem paid2720_72 : (∑ i∈Ico 0 72,selected2720 i)=117389790779 :=
  @append_credit selected2720 0 68 4 117389790779 0 (by decide) paid2720_68 chunk2720_68

private theorem chunk2720_72 : ((List.range' 72 4).map selected2720).sum=0 := by
  decide +kernel

private theorem paid2720_76 : (∑ i∈Ico 0 76,selected2720 i)=117389790779 :=
  @append_credit selected2720 0 72 4 117389790779 0 (by decide) paid2720_72 chunk2720_72

private theorem chunk2720_76 : ((List.range' 76 4).map selected2720).sum=0 := by
  decide +kernel

private theorem paid2720_80 : (∑ i∈Ico 0 80,selected2720 i)=117389790779 :=
  @append_credit selected2720 0 76 4 117389790779 0 (by decide) paid2720_76 chunk2720_76

private theorem chunk2720_80 : ((List.range' 80 4).map selected2720).sum=0 := by
  decide +kernel

private theorem paid2720_84 : (∑ i∈Ico 0 84,selected2720 i)=117389790779 :=
  @append_credit selected2720 0 80 4 117389790779 0 (by decide) paid2720_80 chunk2720_80

private theorem chunk2720_84 : ((List.range' 84 4).map selected2720).sum=0 := by
  decide +kernel

private theorem paid2720_88 : (∑ i∈Ico 0 88,selected2720 i)=117389790779 :=
  @append_credit selected2720 0 84 4 117389790779 0 (by decide) paid2720_84 chunk2720_84

private theorem chunk2720_88 : ((List.range' 88 4).map selected2720).sum=0 := by
  decide +kernel

private theorem paid2720_92 : (∑ i∈Ico 0 92,selected2720 i)=117389790779 :=
  @append_credit selected2720 0 88 4 117389790779 0 (by decide) paid2720_88 chunk2720_88

private theorem chunk2720_92 : ((List.range' 92 4).map selected2720).sum=0 := by
  decide +kernel

private theorem paid2720_96 : (∑ i∈Ico 0 96,selected2720 i)=117389790779 :=
  @append_credit selected2720 0 92 4 117389790779 0 (by decide) paid2720_92 chunk2720_92

private theorem chunk2720_96 : ((List.range' 96 4).map selected2720).sum=0 := by
  decide +kernel

private theorem paid2720_100 : (∑ i∈Ico 0 100,selected2720 i)=117389790779 :=
  @append_credit selected2720 0 96 4 117389790779 0 (by decide) paid2720_96 chunk2720_96

private theorem chunk2720_100 : ((List.range' 100 2).map selected2720).sum=0 := by
  decide +kernel

private theorem paid2720_102 : (∑ i∈Ico 0 102,selected2720 i)=117389790779 :=
  @append_credit selected2720 0 100 2 117389790779 0 (by decide) paid2720_100 chunk2720_100

theorem refund2720 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2720≤((n+1)^2-1)^4) (higher : 2721≤J) :
    (117389790779:ℝ)*1330*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1330 m :=
  @refund_from_read n A 2720 2721 J 1330 803 117389790779 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2720 2721 1330 803 prefix2720
      change (∑ i∈Ico 0 102,selected2720 i) ≤ _ at bound
      rwa [paid2720_102] at bound)

#print axioms refund2720

private def prefix2738 (i : ℕ) : ℕ := #[259, 255, 251, 247, 243, 239, 235, 231, 227, 223, 219, 215, 211, 207, 203, 199, 195, 191, 187, 183, 179, 175, 171, 167, 163, 159, 155, 151, 147, 143, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 30, 26, 22, 18, 14, 10, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2738 (i : ℕ) : ℕ := rowCredit 2738 2739 1330 (min 812 (prefix2738 i)) i

private theorem chunk2738_0 : ((List.range' 0 4).map selected2738).sum=23343954663 := by
  decide +kernel

private theorem paid2738_4 : (∑ i∈Ico 0 4,selected2738 i)=23343954663 :=
  @append_credit selected2738 0 0 4 0 23343954663 (by decide) (by simp only [Ico_self,sum_empty]) chunk2738_0

private theorem chunk2738_4 : ((List.range' 4 4).map selected2738).sum=20248856886 := by
  decide +kernel

private theorem paid2738_8 : (∑ i∈Ico 0 8,selected2738 i)=43592811549 :=
  @append_credit selected2738 0 4 4 23343954663 20248856886 (by decide) paid2738_4 chunk2738_4

private theorem chunk2738_8 : ((List.range' 8 4).map selected2738).sum=17411614284 := by
  decide +kernel

private theorem paid2738_12 : (∑ i∈Ico 0 12,selected2738 i)=61004425833 :=
  @append_credit selected2738 0 8 4 43592811549 17411614284 (by decide) paid2738_8 chunk2738_8

private theorem chunk2738_12 : ((List.range' 12 4).map selected2738).sum=14820582017 := by
  decide +kernel

private theorem paid2738_16 : (∑ i∈Ico 0 16,selected2738 i)=75825007850 :=
  @append_credit selected2738 0 12 4 61004425833 14820582017 (by decide) paid2738_12 chunk2738_12

private theorem chunk2738_16 : ((List.range' 16 4).map selected2738).sum=12466468293 := by
  decide +kernel

private theorem paid2738_20 : (∑ i∈Ico 0 20,selected2738 i)=88291476143 :=
  @append_credit selected2738 0 16 4 75825007850 12466468293 (by decide) paid2738_16 chunk2738_16

private theorem chunk2738_20 : ((List.range' 20 4).map selected2738).sum=10340216080 := by
  decide +kernel

private theorem paid2738_24 : (∑ i∈Ico 0 24,selected2738 i)=98631692223 :=
  @append_credit selected2738 0 20 4 88291476143 10340216080 (by decide) paid2738_20 chunk2738_20

private theorem chunk2738_24 : ((List.range' 24 4).map selected2738).sum=8432759086 := by
  decide +kernel

private theorem paid2738_28 : (∑ i∈Ico 0 28,selected2738 i)=107064451309 :=
  @append_credit selected2738 0 24 4 98631692223 8432759086 (by decide) paid2738_24 chunk2738_24

private theorem chunk2738_28 : ((List.range' 28 4).map selected2738).sum=6736699843 := by
  decide +kernel

private theorem paid2738_32 : (∑ i∈Ico 0 32,selected2738 i)=113801151152 :=
  @append_credit selected2738 0 28 4 107064451309 6736699843 (by decide) paid2738_28 chunk2738_28

private theorem chunk2738_32 : ((List.range' 32 4).map selected2738).sum=5245000976 := by
  decide +kernel

private theorem paid2738_36 : (∑ i∈Ico 0 36,selected2738 i)=119046152128 :=
  @append_credit selected2738 0 32 4 113801151152 5245000976 (by decide) paid2738_32 chunk2738_32

private theorem chunk2738_36 : ((List.range' 36 4).map selected2738).sum=3950990829 := by
  decide +kernel

private theorem paid2738_40 : (∑ i∈Ico 0 40,selected2738 i)=122997142957 :=
  @append_credit selected2738 0 36 4 119046152128 3950990829 (by decide) paid2738_36 chunk2738_36

private theorem chunk2738_40 : ((List.range' 40 4).map selected2738).sum=2848894193 := by
  decide +kernel

private theorem paid2738_44 : (∑ i∈Ico 0 44,selected2738 i)=125846037150 :=
  @append_credit selected2738 0 40 4 122997142957 2848894193 (by decide) paid2738_40 chunk2738_40

private theorem chunk2738_44 : ((List.range' 44 4).map selected2738).sum=1933515434 := by
  decide +kernel

private theorem paid2738_48 : (∑ i∈Ico 0 48,selected2738 i)=127779552584 :=
  @append_credit selected2738 0 44 4 125846037150 1933515434 (by decide) paid2738_44 chunk2738_44

private theorem chunk2738_48 : ((List.range' 48 4).map selected2738).sum=1200122461 := by
  decide +kernel

private theorem paid2738_52 : (∑ i∈Ico 0 52,selected2738 i)=128979675045 :=
  @append_credit selected2738 0 48 4 127779552584 1200122461 (by decide) paid2738_48 chunk2738_48

private theorem chunk2738_52 : ((List.range' 52 4).map selected2738).sum=644585519 := by
  decide +kernel

private theorem paid2738_56 : (∑ i∈Ico 0 56,selected2738 i)=129624260564 :=
  @append_credit selected2738 0 52 4 128979675045 644585519 (by decide) paid2738_52 chunk2738_52

private theorem chunk2738_56 : ((List.range' 56 4).map selected2738).sum=263325085 := by
  decide +kernel

private theorem paid2738_60 : (∑ i∈Ico 0 60,selected2738 i)=129887585649 :=
  @append_credit selected2738 0 56 4 129624260564 263325085 (by decide) paid2738_56 chunk2738_56

private theorem chunk2738_60 : ((List.range' 60 4).map selected2738).sum=53275640 := by
  decide +kernel

private theorem paid2738_64 : (∑ i∈Ico 0 64,selected2738 i)=129940861289 :=
  @append_credit selected2738 0 60 4 129887585649 53275640 (by decide) paid2738_60 chunk2738_60

private theorem chunk2738_64 : ((List.range' 64 4).map selected2738).sum=312343 := by
  decide +kernel

private theorem paid2738_68 : (∑ i∈Ico 0 68,selected2738 i)=129941173632 :=
  @append_credit selected2738 0 64 4 129940861289 312343 (by decide) paid2738_64 chunk2738_64

private theorem chunk2738_68 : ((List.range' 68 4).map selected2738).sum=0 := by
  decide +kernel

private theorem paid2738_72 : (∑ i∈Ico 0 72,selected2738 i)=129941173632 :=
  @append_credit selected2738 0 68 4 129941173632 0 (by decide) paid2738_68 chunk2738_68

private theorem chunk2738_72 : ((List.range' 72 4).map selected2738).sum=0 := by
  decide +kernel

private theorem paid2738_76 : (∑ i∈Ico 0 76,selected2738 i)=129941173632 :=
  @append_credit selected2738 0 72 4 129941173632 0 (by decide) paid2738_72 chunk2738_72

private theorem chunk2738_76 : ((List.range' 76 4).map selected2738).sum=0 := by
  decide +kernel

private theorem paid2738_80 : (∑ i∈Ico 0 80,selected2738 i)=129941173632 :=
  @append_credit selected2738 0 76 4 129941173632 0 (by decide) paid2738_76 chunk2738_76

private theorem chunk2738_80 : ((List.range' 80 4).map selected2738).sum=0 := by
  decide +kernel

private theorem paid2738_84 : (∑ i∈Ico 0 84,selected2738 i)=129941173632 :=
  @append_credit selected2738 0 80 4 129941173632 0 (by decide) paid2738_80 chunk2738_80

private theorem chunk2738_84 : ((List.range' 84 4).map selected2738).sum=0 := by
  decide +kernel

private theorem paid2738_88 : (∑ i∈Ico 0 88,selected2738 i)=129941173632 :=
  @append_credit selected2738 0 84 4 129941173632 0 (by decide) paid2738_84 chunk2738_84

private theorem chunk2738_88 : ((List.range' 88 4).map selected2738).sum=0 := by
  decide +kernel

private theorem paid2738_92 : (∑ i∈Ico 0 92,selected2738 i)=129941173632 :=
  @append_credit selected2738 0 88 4 129941173632 0 (by decide) paid2738_88 chunk2738_88

private theorem chunk2738_92 : ((List.range' 92 4).map selected2738).sum=0 := by
  decide +kernel

private theorem paid2738_96 : (∑ i∈Ico 0 96,selected2738 i)=129941173632 :=
  @append_credit selected2738 0 92 4 129941173632 0 (by decide) paid2738_92 chunk2738_92

private theorem chunk2738_96 : ((List.range' 96 4).map selected2738).sum=0 := by
  decide +kernel

private theorem paid2738_100 : (∑ i∈Ico 0 100,selected2738 i)=129941173632 :=
  @append_credit selected2738 0 96 4 129941173632 0 (by decide) paid2738_96 chunk2738_96

private theorem chunk2738_100 : ((List.range' 100 2).map selected2738).sum=0 := by
  decide +kernel

private theorem paid2738_102 : (∑ i∈Ico 0 102,selected2738 i)=129941173632 :=
  @append_credit selected2738 0 100 2 129941173632 0 (by decide) paid2738_100 chunk2738_100

theorem refund2738 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2738≤((n+1)^2-1)^4) (higher : 2739≤J) :
    (129941173632:ℝ)*1330*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1330 m :=
  @refund_from_read n A 2738 2739 J 1330 812 129941173632 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2738 2739 1330 812 prefix2738
      change (∑ i∈Ico 0 102,selected2738 i) ≤ _ at bound
      rwa [paid2738_102] at bound)

#print axioms refund2738

end OppermannP2.D9Terminal.H680
