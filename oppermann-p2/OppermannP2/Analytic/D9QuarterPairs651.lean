import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H651

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2604 (i : ℕ) : ℕ := #[192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2604 (i : ℕ) : ℕ := rowCredit 2604 2605 1270 (min 745 (prefix2604 i)) i

private theorem chunk2604_0 : ((List.range' 0 4).map selected2604).sum=14606771090 := by
  decide +kernel

private theorem paid2604_4 : (∑ i∈Ico 0 4,selected2604 i)=14606771090 :=
  @append_credit selected2604 0 0 4 0 14606771090 (by decide) (by simp only [Ico_self,sum_empty]) chunk2604_0

private theorem chunk2604_4 : ((List.range' 4 4).map selected2604).sum=12072283308 := by
  decide +kernel

private theorem paid2604_8 : (∑ i∈Ico 0 8,selected2604 i)=26679054398 :=
  @append_credit selected2604 0 4 4 14606771090 12072283308 (by decide) paid2604_4 chunk2604_4

private theorem chunk2604_8 : ((List.range' 8 4).map selected2604).sum=9805224076 := by
  decide +kernel

private theorem paid2604_12 : (∑ i∈Ico 0 12,selected2604 i)=36484278474 :=
  @append_credit selected2604 0 8 4 26679054398 9805224076 (by decide) paid2604_8 chunk2604_8

private theorem chunk2604_12 : ((List.range' 12 4).map selected2604).sum=7795040702 := by
  decide +kernel

private theorem paid2604_16 : (∑ i∈Ico 0 16,selected2604 i)=44279319176 :=
  @append_credit selected2604 0 12 4 36484278474 7795040702 (by decide) paid2604_12 chunk2604_12

private theorem chunk2604_16 : ((List.range' 16 4).map selected2604).sum=6032950847 := by
  decide +kernel

private theorem paid2604_20 : (∑ i∈Ico 0 20,selected2604 i)=50312270023 :=
  @append_credit selected2604 0 16 4 44279319176 6032950847 (by decide) paid2604_16 chunk2604_16

private theorem chunk2604_20 : ((List.range' 20 4).map selected2604).sum=4510644071 := by
  decide +kernel

private theorem paid2604_24 : (∑ i∈Ico 0 24,selected2604 i)=54822914094 :=
  @append_credit selected2604 0 20 4 50312270023 4510644071 (by decide) paid2604_20 chunk2604_20

private theorem chunk2604_24 : ((List.range' 24 4).map selected2604).sum=3220312015 := by
  decide +kernel

private theorem paid2604_28 : (∑ i∈Ico 0 28,selected2604 i)=58043226109 :=
  @append_credit selected2604 0 24 4 54822914094 3220312015 (by decide) paid2604_24 chunk2604_24

private theorem chunk2604_28 : ((List.range' 28 4).map selected2604).sum=2155379799 := by
  decide +kernel

private theorem paid2604_32 : (∑ i∈Ico 0 32,selected2604 i)=60198605908 :=
  @append_credit selected2604 0 28 4 58043226109 2155379799 (by decide) paid2604_28 chunk2604_28

private theorem chunk2604_32 : ((List.range' 32 4).map selected2604).sum=1309846134 := by
  decide +kernel

private theorem paid2604_36 : (∑ i∈Ico 0 36,selected2604 i)=61508452042 :=
  @append_credit selected2604 0 32 4 60198605908 1309846134 (by decide) paid2604_32 chunk2604_32

private theorem chunk2604_36 : ((List.range' 36 4).map selected2604).sum=678384009 := by
  decide +kernel

private theorem paid2604_40 : (∑ i∈Ico 0 40,selected2604 i)=62186836051 :=
  @append_credit selected2604 0 36 4 61508452042 678384009 (by decide) paid2604_36 chunk2604_36

private theorem chunk2604_40 : ((List.range' 40 4).map selected2604).sum=256478083 := by
  decide +kernel

private theorem paid2604_44 : (∑ i∈Ico 0 44,selected2604 i)=62443314134 :=
  @append_credit selected2604 0 40 4 62186836051 256478083 (by decide) paid2604_40 chunk2604_40

private theorem chunk2604_44 : ((List.range' 44 4).map selected2604).sum=40291608 := by
  decide +kernel

private theorem paid2604_48 : (∑ i∈Ico 0 48,selected2604 i)=62483605742 :=
  @append_credit selected2604 0 44 4 62443314134 40291608 (by decide) paid2604_44 chunk2604_44

private theorem chunk2604_48 : ((List.range' 48 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_52 : (∑ i∈Ico 0 52,selected2604 i)=62483605742 :=
  @append_credit selected2604 0 48 4 62483605742 0 (by decide) paid2604_48 chunk2604_48

private theorem chunk2604_52 : ((List.range' 52 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_56 : (∑ i∈Ico 0 56,selected2604 i)=62483605742 :=
  @append_credit selected2604 0 52 4 62483605742 0 (by decide) paid2604_52 chunk2604_52

private theorem chunk2604_56 : ((List.range' 56 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_60 : (∑ i∈Ico 0 60,selected2604 i)=62483605742 :=
  @append_credit selected2604 0 56 4 62483605742 0 (by decide) paid2604_56 chunk2604_56

private theorem chunk2604_60 : ((List.range' 60 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_64 : (∑ i∈Ico 0 64,selected2604 i)=62483605742 :=
  @append_credit selected2604 0 60 4 62483605742 0 (by decide) paid2604_60 chunk2604_60

private theorem chunk2604_64 : ((List.range' 64 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_68 : (∑ i∈Ico 0 68,selected2604 i)=62483605742 :=
  @append_credit selected2604 0 64 4 62483605742 0 (by decide) paid2604_64 chunk2604_64

private theorem chunk2604_68 : ((List.range' 68 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_72 : (∑ i∈Ico 0 72,selected2604 i)=62483605742 :=
  @append_credit selected2604 0 68 4 62483605742 0 (by decide) paid2604_68 chunk2604_68

private theorem chunk2604_72 : ((List.range' 72 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_76 : (∑ i∈Ico 0 76,selected2604 i)=62483605742 :=
  @append_credit selected2604 0 72 4 62483605742 0 (by decide) paid2604_72 chunk2604_72

private theorem chunk2604_76 : ((List.range' 76 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_80 : (∑ i∈Ico 0 80,selected2604 i)=62483605742 :=
  @append_credit selected2604 0 76 4 62483605742 0 (by decide) paid2604_76 chunk2604_76

private theorem chunk2604_80 : ((List.range' 80 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_84 : (∑ i∈Ico 0 84,selected2604 i)=62483605742 :=
  @append_credit selected2604 0 80 4 62483605742 0 (by decide) paid2604_80 chunk2604_80

private theorem chunk2604_84 : ((List.range' 84 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_88 : (∑ i∈Ico 0 88,selected2604 i)=62483605742 :=
  @append_credit selected2604 0 84 4 62483605742 0 (by decide) paid2604_84 chunk2604_84

private theorem chunk2604_88 : ((List.range' 88 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_92 : (∑ i∈Ico 0 92,selected2604 i)=62483605742 :=
  @append_credit selected2604 0 88 4 62483605742 0 (by decide) paid2604_88 chunk2604_88

private theorem chunk2604_92 : ((List.range' 92 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_96 : (∑ i∈Ico 0 96,selected2604 i)=62483605742 :=
  @append_credit selected2604 0 92 4 62483605742 0 (by decide) paid2604_92 chunk2604_92

private theorem chunk2604_96 : ((List.range' 96 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_100 : (∑ i∈Ico 0 100,selected2604 i)=62483605742 :=
  @append_credit selected2604 0 96 4 62483605742 0 (by decide) paid2604_96 chunk2604_96

private theorem chunk2604_100 : ((List.range' 100 2).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_102 : (∑ i∈Ico 0 102,selected2604 i)=62483605742 :=
  @append_credit selected2604 0 100 2 62483605742 0 (by decide) paid2604_100 chunk2604_100

theorem refund2604 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2604≤((n+1)^2-1)^4) (higher : 2605≤J) :
    (62483605742:ℝ)*1270*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1270 m :=
  @refund_from_read n A 2604 2605 J 1270 745 62483605742 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2604 2605 1270 745 prefix2604
      change (∑ i∈Ico 0 102,selected2604 i) ≤ _ at bound
      rwa [paid2604_102] at bound)

#print axioms refund2604

private def prefix2612 (i : ℕ) : ℕ := #[196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2612 (i : ℕ) : ℕ := rowCredit 2612 2613 1270 (min 749 (prefix2612 i)) i

private theorem chunk2612_0 : ((List.range' 0 4).map selected2612).sum=15224119198 := by
  decide +kernel

private theorem paid2612_4 : (∑ i∈Ico 0 4,selected2612 i)=15224119198 :=
  @append_credit selected2612 0 0 4 0 15224119198 (by decide) (by simp only [Ico_self,sum_empty]) chunk2612_0

private theorem chunk2612_4 : ((List.range' 4 4).map selected2612).sum=12631985085 := by
  decide +kernel

private theorem paid2612_8 : (∑ i∈Ico 0 8,selected2612 i)=27856104283 :=
  @append_credit selected2612 0 4 4 15224119198 12631985085 (by decide) paid2612_4 chunk2612_4

private theorem chunk2612_8 : ((List.range' 8 4).map selected2612).sum=10308586513 := by
  decide +kernel

private theorem paid2612_12 : (∑ i∈Ico 0 12,selected2612 i)=38164690796 :=
  @append_credit selected2612 0 8 4 27856104283 10308586513 (by decide) paid2612_8 chunk2612_8

private theorem chunk2612_12 : ((List.range' 12 4).map selected2612).sum=8243224222 := by
  decide +kernel

private theorem paid2612_16 : (∑ i∈Ico 0 16,selected2612 i)=46407915018 :=
  @append_credit selected2612 0 12 4 38164690796 8243224222 (by decide) paid2612_12 chunk2612_12

private theorem chunk2612_16 : ((List.range' 16 4).map selected2612).sum=6427014191 := by
  decide +kernel

private theorem paid2612_20 : (∑ i∈Ico 0 20,selected2612 i)=52834929209 :=
  @append_credit selected2612 0 16 4 46407915018 6427014191 (by decide) paid2612_16 chunk2612_16

private theorem chunk2612_20 : ((List.range' 20 4).map selected2612).sum=4851531823 := by
  decide +kernel

private theorem paid2612_24 : (∑ i∈Ico 0 24,selected2612 i)=57686461032 :=
  @append_credit selected2612 0 20 4 52834929209 4851531823 (by decide) paid2612_20 chunk2612_20

private theorem chunk2612_24 : ((List.range' 24 4).map selected2612).sum=3508829375 := by
  decide +kernel

private theorem paid2612_28 : (∑ i∈Ico 0 28,selected2612 i)=61195290407 :=
  @append_credit selected2612 0 24 4 57686461032 3508829375 (by decide) paid2612_24 chunk2612_24

private theorem chunk2612_28 : ((List.range' 28 4).map selected2612).sum=2392223199 := by
  decide +kernel

private theorem paid2612_32 : (∑ i∈Ico 0 32,selected2612 i)=63587513606 :=
  @append_credit selected2612 0 28 4 61195290407 2392223199 (by decide) paid2612_28 chunk2612_28

private theorem chunk2612_32 : ((List.range' 32 4).map selected2612).sum=1495592588 := by
  decide +kernel

private theorem paid2612_36 : (∑ i∈Ico 0 36,selected2612 i)=65083106194 :=
  @append_credit selected2612 0 32 4 63587513606 1495592588 (by decide) paid2612_32 chunk2612_32

private theorem chunk2612_36 : ((List.range' 36 4).map selected2612).sum=813478859 := by
  decide +kernel

private theorem paid2612_40 : (∑ i∈Ico 0 40,selected2612 i)=65896585053 :=
  @append_credit selected2612 0 36 4 65083106194 813478859 (by decide) paid2612_36 chunk2612_36

private theorem chunk2612_40 : ((List.range' 40 4).map selected2612).sum=341241990 := by
  decide +kernel

private theorem paid2612_44 : (∑ i∈Ico 0 44,selected2612 i)=66237827043 :=
  @append_credit selected2612 0 40 4 65896585053 341241990 (by decide) paid2612_40 chunk2612_40

private theorem chunk2612_44 : ((List.range' 44 4).map selected2612).sum=74916029 := by
  decide +kernel

private theorem paid2612_48 : (∑ i∈Ico 0 48,selected2612 i)=66312743072 :=
  @append_credit selected2612 0 44 4 66237827043 74916029 (by decide) paid2612_44 chunk2612_44

private theorem chunk2612_48 : ((List.range' 48 4).map selected2612).sum=922464 := by
  decide +kernel

private theorem paid2612_52 : (∑ i∈Ico 0 52,selected2612 i)=66313665536 :=
  @append_credit selected2612 0 48 4 66312743072 922464 (by decide) paid2612_48 chunk2612_48

private theorem chunk2612_52 : ((List.range' 52 4).map selected2612).sum=0 := by
  decide +kernel

private theorem paid2612_56 : (∑ i∈Ico 0 56,selected2612 i)=66313665536 :=
  @append_credit selected2612 0 52 4 66313665536 0 (by decide) paid2612_52 chunk2612_52

private theorem chunk2612_56 : ((List.range' 56 4).map selected2612).sum=0 := by
  decide +kernel

private theorem paid2612_60 : (∑ i∈Ico 0 60,selected2612 i)=66313665536 :=
  @append_credit selected2612 0 56 4 66313665536 0 (by decide) paid2612_56 chunk2612_56

private theorem chunk2612_60 : ((List.range' 60 4).map selected2612).sum=0 := by
  decide +kernel

private theorem paid2612_64 : (∑ i∈Ico 0 64,selected2612 i)=66313665536 :=
  @append_credit selected2612 0 60 4 66313665536 0 (by decide) paid2612_60 chunk2612_60

private theorem chunk2612_64 : ((List.range' 64 4).map selected2612).sum=0 := by
  decide +kernel

private theorem paid2612_68 : (∑ i∈Ico 0 68,selected2612 i)=66313665536 :=
  @append_credit selected2612 0 64 4 66313665536 0 (by decide) paid2612_64 chunk2612_64

private theorem chunk2612_68 : ((List.range' 68 4).map selected2612).sum=0 := by
  decide +kernel

private theorem paid2612_72 : (∑ i∈Ico 0 72,selected2612 i)=66313665536 :=
  @append_credit selected2612 0 68 4 66313665536 0 (by decide) paid2612_68 chunk2612_68

private theorem chunk2612_72 : ((List.range' 72 4).map selected2612).sum=0 := by
  decide +kernel

private theorem paid2612_76 : (∑ i∈Ico 0 76,selected2612 i)=66313665536 :=
  @append_credit selected2612 0 72 4 66313665536 0 (by decide) paid2612_72 chunk2612_72

private theorem chunk2612_76 : ((List.range' 76 4).map selected2612).sum=0 := by
  decide +kernel

private theorem paid2612_80 : (∑ i∈Ico 0 80,selected2612 i)=66313665536 :=
  @append_credit selected2612 0 76 4 66313665536 0 (by decide) paid2612_76 chunk2612_76

private theorem chunk2612_80 : ((List.range' 80 4).map selected2612).sum=0 := by
  decide +kernel

private theorem paid2612_84 : (∑ i∈Ico 0 84,selected2612 i)=66313665536 :=
  @append_credit selected2612 0 80 4 66313665536 0 (by decide) paid2612_80 chunk2612_80

private theorem chunk2612_84 : ((List.range' 84 4).map selected2612).sum=0 := by
  decide +kernel

private theorem paid2612_88 : (∑ i∈Ico 0 88,selected2612 i)=66313665536 :=
  @append_credit selected2612 0 84 4 66313665536 0 (by decide) paid2612_84 chunk2612_84

private theorem chunk2612_88 : ((List.range' 88 4).map selected2612).sum=0 := by
  decide +kernel

private theorem paid2612_92 : (∑ i∈Ico 0 92,selected2612 i)=66313665536 :=
  @append_credit selected2612 0 88 4 66313665536 0 (by decide) paid2612_88 chunk2612_88

private theorem chunk2612_92 : ((List.range' 92 4).map selected2612).sum=0 := by
  decide +kernel

private theorem paid2612_96 : (∑ i∈Ico 0 96,selected2612 i)=66313665536 :=
  @append_credit selected2612 0 92 4 66313665536 0 (by decide) paid2612_92 chunk2612_92

private theorem chunk2612_96 : ((List.range' 96 4).map selected2612).sum=0 := by
  decide +kernel

private theorem paid2612_100 : (∑ i∈Ico 0 100,selected2612 i)=66313665536 :=
  @append_credit selected2612 0 96 4 66313665536 0 (by decide) paid2612_96 chunk2612_96

private theorem chunk2612_100 : ((List.range' 100 2).map selected2612).sum=0 := by
  decide +kernel

private theorem paid2612_102 : (∑ i∈Ico 0 102,selected2612 i)=66313665536 :=
  @append_credit selected2612 0 100 2 66313665536 0 (by decide) paid2612_100 chunk2612_100

theorem refund2612 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2612≤((n+1)^2-1)^4) (higher : 2613≤J) :
    (66313665536:ℝ)*1270*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1270 m :=
  @refund_from_read n A 2612 2613 J 1270 749 66313665536 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2612 2613 1270 749 prefix2612
      change (∑ i∈Ico 0 102,selected2612 i) ≤ _ at bound
      rwa [paid2612_102] at bound)

#print axioms refund2612

end OppermannP2.D9Terminal.H651
