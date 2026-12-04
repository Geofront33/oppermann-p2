import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H673

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2692 (i : ℕ) : ℕ := #[236, 232, 228, 224, 220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2692 (i : ℕ) : ℕ := rowCredit 2692 2693 1320 (min 789 (prefix2692 i)) i

private theorem chunk2692_0 : ((List.range' 0 4).map selected2692).sum=19813210614 := by
  decide +kernel

private theorem paid2692_4 : (∑ i∈Ico 0 4,selected2692 i)=19813210614 :=
  @append_credit selected2692 0 0 4 0 19813210614 (by decide) (by simp only [Ico_self,sum_empty]) chunk2692_0

private theorem chunk2692_4 : ((List.range' 4 4).map selected2692).sum=16959287069 := by
  decide +kernel

private theorem paid2692_8 : (∑ i∈Ico 0 8,selected2692 i)=36772497683 :=
  @append_credit selected2692 0 4 4 19813210614 16959287069 (by decide) paid2692_4 chunk2692_4

private theorem chunk2692_8 : ((List.range' 8 4).map selected2692).sum=14360464169 := by
  decide +kernel

private theorem paid2692_12 : (∑ i∈Ico 0 12,selected2692 i)=51132961852 :=
  @append_credit selected2692 0 8 4 36772497683 14360464169 (by decide) paid2692_8 chunk2692_8

private theorem chunk2692_12 : ((List.range' 12 4).map selected2692).sum=12005648045 := by
  decide +kernel

private theorem paid2692_16 : (∑ i∈Ico 0 16,selected2692 i)=63138609897 :=
  @append_credit selected2692 0 12 4 51132961852 12005648045 (by decide) paid2692_12 chunk2692_12

private theorem chunk2692_16 : ((List.range' 16 4).map selected2692).sum=9885839192 := by
  decide +kernel

private theorem paid2692_20 : (∑ i∈Ico 0 20,selected2692 i)=73024449089 :=
  @append_credit selected2692 0 16 4 63138609897 9885839192 (by decide) paid2692_16 chunk2692_16

private theorem chunk2692_20 : ((List.range' 20 4).map selected2692).sum=7992343157 := by
  decide +kernel

private theorem paid2692_24 : (∑ i∈Ico 0 24,selected2692 i)=81016792246 :=
  @append_credit selected2692 0 20 4 73024449089 7992343157 (by decide) paid2692_20 chunk2692_20

private theorem chunk2692_24 : ((List.range' 24 4).map selected2692).sum=6316636459 := by
  decide +kernel

private theorem paid2692_28 : (∑ i∈Ico 0 28,selected2692 i)=87333428705 :=
  @append_credit selected2692 0 24 4 81016792246 6316636459 (by decide) paid2692_24 chunk2692_24

private theorem chunk2692_28 : ((List.range' 28 4).map selected2692).sum=4851664869 := by
  decide +kernel

private theorem paid2692_32 : (∑ i∈Ico 0 32,selected2692 i)=92185093574 :=
  @append_credit selected2692 0 28 4 87333428705 4851664869 (by decide) paid2692_28 chunk2692_28

private theorem chunk2692_32 : ((List.range' 32 4).map selected2692).sum=3590791775 := by
  decide +kernel

private theorem paid2692_36 : (∑ i∈Ico 0 36,selected2692 i)=95775885349 :=
  @append_credit selected2692 0 32 4 92185093574 3590791775 (by decide) paid2692_32 chunk2692_32

private theorem chunk2692_36 : ((List.range' 36 4).map selected2692).sum=2527846668 := by
  decide +kernel

private theorem paid2692_40 : (∑ i∈Ico 0 40,selected2692 i)=98303732017 :=
  @append_credit selected2692 0 36 4 95775885349 2527846668 (by decide) paid2692_36 chunk2692_36

private theorem chunk2692_40 : ((List.range' 40 4).map selected2692).sum=1657493154 := by
  decide +kernel

private theorem paid2692_44 : (∑ i∈Ico 0 44,selected2692 i)=99961225171 :=
  @append_credit selected2692 0 40 4 98303732017 1657493154 (by decide) paid2692_40 chunk2692_40

private theorem chunk2692_44 : ((List.range' 44 4).map selected2692).sum=974981175 := by
  decide +kernel

private theorem paid2692_48 : (∑ i∈Ico 0 48,selected2692 i)=100936206346 :=
  @append_credit selected2692 0 44 4 99961225171 974981175 (by decide) paid2692_44 chunk2692_44

private theorem chunk2692_48 : ((List.range' 48 4).map selected2692).sum=476085864 := by
  decide +kernel

private theorem paid2692_52 : (∑ i∈Ico 0 52,selected2692 i)=101412292210 :=
  @append_credit selected2692 0 48 4 100936206346 476085864 (by decide) paid2692_48 chunk2692_48

private theorem chunk2692_52 : ((List.range' 52 4).map selected2692).sum=157193676 := by
  decide +kernel

private theorem paid2692_56 : (∑ i∈Ico 0 56,selected2692 i)=101569485886 :=
  @append_credit selected2692 0 52 4 101412292210 157193676 (by decide) paid2692_52 chunk2692_52

private theorem chunk2692_56 : ((List.range' 56 4).map selected2692).sum=15172585 := by
  decide +kernel

private theorem paid2692_60 : (∑ i∈Ico 0 60,selected2692 i)=101584658471 :=
  @append_credit selected2692 0 56 4 101569485886 15172585 (by decide) paid2692_56 chunk2692_56

private theorem chunk2692_60 : ((List.range' 60 4).map selected2692).sum=0 := by
  decide +kernel

private theorem paid2692_64 : (∑ i∈Ico 0 64,selected2692 i)=101584658471 :=
  @append_credit selected2692 0 60 4 101584658471 0 (by decide) paid2692_60 chunk2692_60

private theorem chunk2692_64 : ((List.range' 64 4).map selected2692).sum=0 := by
  decide +kernel

private theorem paid2692_68 : (∑ i∈Ico 0 68,selected2692 i)=101584658471 :=
  @append_credit selected2692 0 64 4 101584658471 0 (by decide) paid2692_64 chunk2692_64

private theorem chunk2692_68 : ((List.range' 68 4).map selected2692).sum=0 := by
  decide +kernel

private theorem paid2692_72 : (∑ i∈Ico 0 72,selected2692 i)=101584658471 :=
  @append_credit selected2692 0 68 4 101584658471 0 (by decide) paid2692_68 chunk2692_68

private theorem chunk2692_72 : ((List.range' 72 4).map selected2692).sum=0 := by
  decide +kernel

private theorem paid2692_76 : (∑ i∈Ico 0 76,selected2692 i)=101584658471 :=
  @append_credit selected2692 0 72 4 101584658471 0 (by decide) paid2692_72 chunk2692_72

private theorem chunk2692_76 : ((List.range' 76 4).map selected2692).sum=0 := by
  decide +kernel

private theorem paid2692_80 : (∑ i∈Ico 0 80,selected2692 i)=101584658471 :=
  @append_credit selected2692 0 76 4 101584658471 0 (by decide) paid2692_76 chunk2692_76

private theorem chunk2692_80 : ((List.range' 80 4).map selected2692).sum=0 := by
  decide +kernel

private theorem paid2692_84 : (∑ i∈Ico 0 84,selected2692 i)=101584658471 :=
  @append_credit selected2692 0 80 4 101584658471 0 (by decide) paid2692_80 chunk2692_80

private theorem chunk2692_84 : ((List.range' 84 4).map selected2692).sum=0 := by
  decide +kernel

private theorem paid2692_88 : (∑ i∈Ico 0 88,selected2692 i)=101584658471 :=
  @append_credit selected2692 0 84 4 101584658471 0 (by decide) paid2692_84 chunk2692_84

private theorem chunk2692_88 : ((List.range' 88 4).map selected2692).sum=0 := by
  decide +kernel

private theorem paid2692_92 : (∑ i∈Ico 0 92,selected2692 i)=101584658471 :=
  @append_credit selected2692 0 88 4 101584658471 0 (by decide) paid2692_88 chunk2692_88

private theorem chunk2692_92 : ((List.range' 92 4).map selected2692).sum=0 := by
  decide +kernel

private theorem paid2692_96 : (∑ i∈Ico 0 96,selected2692 i)=101584658471 :=
  @append_credit selected2692 0 92 4 101584658471 0 (by decide) paid2692_92 chunk2692_92

private theorem chunk2692_96 : ((List.range' 96 4).map selected2692).sum=0 := by
  decide +kernel

private theorem paid2692_100 : (∑ i∈Ico 0 100,selected2692 i)=101584658471 :=
  @append_credit selected2692 0 96 4 101584658471 0 (by decide) paid2692_96 chunk2692_96

private theorem chunk2692_100 : ((List.range' 100 2).map selected2692).sum=0 := by
  decide +kernel

private theorem paid2692_102 : (∑ i∈Ico 0 102,selected2692 i)=101584658471 :=
  @append_credit selected2692 0 100 2 101584658471 0 (by decide) paid2692_100 chunk2692_100

theorem refund2692 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2692≤((n+1)^2-1)^4) (higher : 2693≤J) :
    (101584658471:ℝ)*1320*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1320 m :=
  @refund_from_read n A 2692 2693 J 1320 789 101584658471 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2692 2693 1320 789 prefix2692
      change (∑ i∈Ico 0 102,selected2692 i) ≤ _ at bound
      rwa [paid2692_102] at bound)

#print axioms refund2692

private def prefix2708 (i : ℕ) : ℕ := #[244, 240, 236, 232, 228, 224, 220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 15, 11, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2708 (i : ℕ) : ℕ := rowCredit 2708 2709 1320 (min 797 (prefix2708 i)) i

private theorem chunk2708_0 : ((List.range' 0 4).map selected2708).sum=21174572359 := by
  decide +kernel

private theorem paid2708_4 : (∑ i∈Ico 0 4,selected2708 i)=21174572359 :=
  @append_credit selected2708 0 0 4 0 21174572359 (by decide) (by simp only [Ico_self,sum_empty]) chunk2708_0

private theorem chunk2708_4 : ((List.range' 4 4).map selected2708).sum=18214464981 := by
  decide +kernel

private theorem paid2708_8 : (∑ i∈Ico 0 8,selected2708 i)=39389037340 :=
  @append_credit selected2708 0 4 4 21174572359 18214464981 (by decide) paid2708_4 chunk2708_4

private theorem chunk2708_8 : ((List.range' 8 4).map selected2708).sum=15512194074 := by
  decide +kernel

private theorem paid2708_12 : (∑ i∈Ico 0 12,selected2708 i)=54901231414 :=
  @append_credit selected2708 0 8 4 39389037340 15512194074 (by decide) paid2708_8 chunk2708_8

private theorem chunk2708_12 : ((List.range' 12 4).map selected2708).sum=13056400113 := by
  decide +kernel

private theorem paid2708_16 : (∑ i∈Ico 0 16,selected2708 i)=67957631527 :=
  @append_credit selected2708 0 12 4 54901231414 13056400113 (by decide) paid2708_12 chunk2708_12

private theorem chunk2708_16 : ((List.range' 16 4).map selected2708).sum=10837921499 := by
  decide +kernel

private theorem paid2708_20 : (∑ i∈Ico 0 20,selected2708 i)=78795553026 :=
  @append_credit selected2708 0 16 4 67957631527 10837921499 (by decide) paid2708_16 chunk2708_16

private theorem chunk2708_20 : ((List.range' 20 4).map selected2708).sum=8847878581 := by
  decide +kernel

private theorem paid2708_24 : (∑ i∈Ico 0 24,selected2708 i)=87643431607 :=
  @append_credit selected2708 0 20 4 78795553026 8847878581 (by decide) paid2708_20 chunk2708_20

private theorem chunk2708_24 : ((List.range' 24 4).map selected2708).sum=7077502204 := by
  decide +kernel

private theorem paid2708_28 : (∑ i∈Ico 0 28,selected2708 i)=94720933811 :=
  @append_credit selected2708 0 24 4 87643431607 7077502204 (by decide) paid2708_24 chunk2708_24

private theorem chunk2708_28 : ((List.range' 28 4).map selected2708).sum=5519570285 := by
  decide +kernel

private theorem paid2708_32 : (∑ i∈Ico 0 32,selected2708 i)=100240504096 :=
  @append_credit selected2708 0 28 4 94720933811 5519570285 (by decide) paid2708_28 chunk2708_28

private theorem chunk2708_32 : ((List.range' 32 4).map selected2708).sum=4167260843 := by
  decide +kernel

private theorem paid2708_36 : (∑ i∈Ico 0 36,selected2708 i)=104407764939 :=
  @append_credit selected2708 0 32 4 100240504096 4167260843 (by decide) paid2708_32 chunk2708_32

private theorem chunk2708_36 : ((List.range' 36 4).map selected2708).sum=3014187065 := by
  decide +kernel

private theorem paid2708_40 : (∑ i∈Ico 0 40,selected2708 i)=107421952004 :=
  @append_credit selected2708 0 36 4 104407764939 3014187065 (by decide) paid2708_36 chunk2708_36

private theorem chunk2708_40 : ((List.range' 40 4).map selected2708).sum=2054822401 := by
  decide +kernel

private theorem paid2708_44 : (∑ i∈Ico 0 44,selected2708 i)=109476774405 :=
  @append_credit selected2708 0 40 4 107421952004 2054822401 (by decide) paid2708_40 chunk2708_40

private theorem chunk2708_44 : ((List.range' 44 4).map selected2708).sum=1284227408 := by
  decide +kernel

private theorem paid2708_48 : (∑ i∈Ico 0 48,selected2708 i)=110761001813 :=
  @append_credit selected2708 0 44 4 109476774405 1284227408 (by decide) paid2708_44 chunk2708_44

private theorem chunk2708_48 : ((List.range' 48 4).map selected2708).sum=697970076 := by
  decide +kernel

private theorem paid2708_52 : (∑ i∈Ico 0 52,selected2708 i)=111458971889 :=
  @append_credit selected2708 0 48 4 110761001813 697970076 (by decide) paid2708_48 chunk2708_48

private theorem chunk2708_52 : ((List.range' 52 4).map selected2708).sum=292230192 := by
  decide +kernel

private theorem paid2708_56 : (∑ i∈Ico 0 56,selected2708 i)=111751202081 :=
  @append_credit selected2708 0 52 4 111458971889 292230192 (by decide) paid2708_52 chunk2708_52

private theorem chunk2708_56 : ((List.range' 56 4).map selected2708).sum=63752969 := by
  decide +kernel

private theorem paid2708_60 : (∑ i∈Ico 0 60,selected2708 i)=111814955050 :=
  @append_credit selected2708 0 56 4 111751202081 63752969 (by decide) paid2708_56 chunk2708_56

private theorem chunk2708_60 : ((List.range' 60 4).map selected2708).sum=746811 := by
  decide +kernel

private theorem paid2708_64 : (∑ i∈Ico 0 64,selected2708 i)=111815701861 :=
  @append_credit selected2708 0 60 4 111814955050 746811 (by decide) paid2708_60 chunk2708_60

private theorem chunk2708_64 : ((List.range' 64 4).map selected2708).sum=0 := by
  decide +kernel

private theorem paid2708_68 : (∑ i∈Ico 0 68,selected2708 i)=111815701861 :=
  @append_credit selected2708 0 64 4 111815701861 0 (by decide) paid2708_64 chunk2708_64

private theorem chunk2708_68 : ((List.range' 68 4).map selected2708).sum=0 := by
  decide +kernel

private theorem paid2708_72 : (∑ i∈Ico 0 72,selected2708 i)=111815701861 :=
  @append_credit selected2708 0 68 4 111815701861 0 (by decide) paid2708_68 chunk2708_68

private theorem chunk2708_72 : ((List.range' 72 4).map selected2708).sum=0 := by
  decide +kernel

private theorem paid2708_76 : (∑ i∈Ico 0 76,selected2708 i)=111815701861 :=
  @append_credit selected2708 0 72 4 111815701861 0 (by decide) paid2708_72 chunk2708_72

private theorem chunk2708_76 : ((List.range' 76 4).map selected2708).sum=0 := by
  decide +kernel

private theorem paid2708_80 : (∑ i∈Ico 0 80,selected2708 i)=111815701861 :=
  @append_credit selected2708 0 76 4 111815701861 0 (by decide) paid2708_76 chunk2708_76

private theorem chunk2708_80 : ((List.range' 80 4).map selected2708).sum=0 := by
  decide +kernel

private theorem paid2708_84 : (∑ i∈Ico 0 84,selected2708 i)=111815701861 :=
  @append_credit selected2708 0 80 4 111815701861 0 (by decide) paid2708_80 chunk2708_80

private theorem chunk2708_84 : ((List.range' 84 4).map selected2708).sum=0 := by
  decide +kernel

private theorem paid2708_88 : (∑ i∈Ico 0 88,selected2708 i)=111815701861 :=
  @append_credit selected2708 0 84 4 111815701861 0 (by decide) paid2708_84 chunk2708_84

private theorem chunk2708_88 : ((List.range' 88 4).map selected2708).sum=0 := by
  decide +kernel

private theorem paid2708_92 : (∑ i∈Ico 0 92,selected2708 i)=111815701861 :=
  @append_credit selected2708 0 88 4 111815701861 0 (by decide) paid2708_88 chunk2708_88

private theorem chunk2708_92 : ((List.range' 92 4).map selected2708).sum=0 := by
  decide +kernel

private theorem paid2708_96 : (∑ i∈Ico 0 96,selected2708 i)=111815701861 :=
  @append_credit selected2708 0 92 4 111815701861 0 (by decide) paid2708_92 chunk2708_92

private theorem chunk2708_96 : ((List.range' 96 4).map selected2708).sum=0 := by
  decide +kernel

private theorem paid2708_100 : (∑ i∈Ico 0 100,selected2708 i)=111815701861 :=
  @append_credit selected2708 0 96 4 111815701861 0 (by decide) paid2708_96 chunk2708_96

private theorem chunk2708_100 : ((List.range' 100 2).map selected2708).sum=0 := by
  decide +kernel

private theorem paid2708_102 : (∑ i∈Ico 0 102,selected2708 i)=111815701861 :=
  @append_credit selected2708 0 100 2 111815701861 0 (by decide) paid2708_100 chunk2708_100

theorem refund2708 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2708≤((n+1)^2-1)^4) (higher : 2709≤J) :
    (111815701861:ℝ)*1320*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1320 m :=
  @refund_from_read n A 2708 2709 J 1320 797 111815701861 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2708 2709 1320 797 prefix2708
      change (∑ i∈Ico 0 102,selected2708 i) ≤ _ at bound
      rwa [paid2708_102] at bound)

#print axioms refund2708

end OppermannP2.D9Terminal.H673
