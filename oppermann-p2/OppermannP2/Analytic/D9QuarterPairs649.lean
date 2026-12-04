import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H649

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2596 (i : ℕ) : ℕ := #[188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2596 (i : ℕ) : ℕ := rowCredit 2596 2597 1266 (min 741 (prefix2596 i)) i

private theorem chunk2596_0 : ((List.range' 0 4).map selected2596).sum=14125700227 := by
  decide +kernel

private theorem paid2596_4 : (∑ i∈Ico 0 4,selected2596 i)=14125700227 :=
  @append_credit selected2596 0 0 4 0 14125700227 (by decide) (by simp only [Ico_self,sum_empty]) chunk2596_0

private theorem chunk2596_4 : ((List.range' 4 4).map selected2596).sum=11627083614 := by
  decide +kernel

private theorem paid2596_8 : (∑ i∈Ico 0 8,selected2596 i)=25752783841 :=
  @append_credit selected2596 0 4 4 14125700227 11627083614 (by decide) paid2596_4 chunk2596_4

private theorem chunk2596_8 : ((List.range' 8 4).map selected2596).sum=9396868931 := by
  decide +kernel

private theorem paid2596_12 : (∑ i∈Ico 0 12,selected2596 i)=35149652772 :=
  @append_credit selected2596 0 8 4 25752783841 9396868931 (by decide) paid2596_8 chunk2596_8

private theorem chunk2596_12 : ((List.range' 12 4).map selected2596).sum=7424573829 := by
  decide +kernel

private theorem paid2596_16 : (∑ i∈Ico 0 16,selected2596 i)=42574226601 :=
  @append_credit selected2596 0 12 4 35149652772 7424573829 (by decide) paid2596_12 chunk2596_12

private theorem chunk2596_16 : ((List.range' 16 4).map selected2596).sum=5701457038 := by
  decide +kernel

private theorem paid2596_20 : (∑ i∈Ico 0 20,selected2596 i)=48275683639 :=
  @append_credit selected2596 0 16 4 42574226601 5701457038 (by decide) paid2596_16 chunk2596_16

private theorem chunk2596_20 : ((List.range' 20 4).map selected2596).sum=4219265647 := by
  decide +kernel

private theorem paid2596_24 : (∑ i∈Ico 0 24,selected2596 i)=52494949286 :=
  @append_credit selected2596 0 20 4 48275683639 4219265647 (by decide) paid2596_20 chunk2596_20

private theorem chunk2596_24 : ((List.range' 24 4).map selected2596).sum=2970277498 := by
  decide +kernel

private theorem paid2596_28 : (∑ i∈Ico 0 28,selected2596 i)=55465226784 :=
  @append_credit selected2596 0 24 4 52494949286 2970277498 (by decide) paid2596_24 chunk2596_24

private theorem chunk2596_28 : ((List.range' 28 4).map selected2596).sum=1947984778 := by
  decide +kernel

private theorem paid2596_32 : (∑ i∈Ico 0 32,selected2596 i)=57413211562 :=
  @append_credit selected2596 0 28 4 55465226784 1947984778 (by decide) paid2596_28 chunk2596_28

private theorem chunk2596_32 : ((List.range' 32 4).map selected2596).sum=1146469046 := by
  decide +kernel

private theorem paid2596_36 : (∑ i∈Ico 0 36,selected2596 i)=58559680608 :=
  @append_credit selected2596 0 32 4 57413211562 1146469046 (by decide) paid2596_32 chunk2596_32

private theorem chunk2596_36 : ((List.range' 36 4).map selected2596).sum=560503861 := by
  decide +kernel

private theorem paid2596_40 : (∑ i∈Ico 0 40,selected2596 i)=59120184469 :=
  @append_credit selected2596 0 36 4 58559680608 560503861 (by decide) paid2596_36 chunk2596_36

private theorem chunk2596_40 : ((List.range' 40 4).map selected2596).sum=185675178 := by
  decide +kernel

private theorem paid2596_44 : (∑ i∈Ico 0 44,selected2596 i)=59305859647 :=
  @append_credit selected2596 0 40 4 59120184469 185675178 (by decide) paid2596_40 chunk2596_40

private theorem chunk2596_44 : ((List.range' 44 4).map selected2596).sum=18166894 := by
  decide +kernel

private theorem paid2596_48 : (∑ i∈Ico 0 48,selected2596 i)=59324026541 :=
  @append_credit selected2596 0 44 4 59305859647 18166894 (by decide) paid2596_44 chunk2596_44

private theorem chunk2596_48 : ((List.range' 48 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_52 : (∑ i∈Ico 0 52,selected2596 i)=59324026541 :=
  @append_credit selected2596 0 48 4 59324026541 0 (by decide) paid2596_48 chunk2596_48

private theorem chunk2596_52 : ((List.range' 52 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_56 : (∑ i∈Ico 0 56,selected2596 i)=59324026541 :=
  @append_credit selected2596 0 52 4 59324026541 0 (by decide) paid2596_52 chunk2596_52

private theorem chunk2596_56 : ((List.range' 56 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_60 : (∑ i∈Ico 0 60,selected2596 i)=59324026541 :=
  @append_credit selected2596 0 56 4 59324026541 0 (by decide) paid2596_56 chunk2596_56

private theorem chunk2596_60 : ((List.range' 60 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_64 : (∑ i∈Ico 0 64,selected2596 i)=59324026541 :=
  @append_credit selected2596 0 60 4 59324026541 0 (by decide) paid2596_60 chunk2596_60

private theorem chunk2596_64 : ((List.range' 64 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_68 : (∑ i∈Ico 0 68,selected2596 i)=59324026541 :=
  @append_credit selected2596 0 64 4 59324026541 0 (by decide) paid2596_64 chunk2596_64

private theorem chunk2596_68 : ((List.range' 68 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_72 : (∑ i∈Ico 0 72,selected2596 i)=59324026541 :=
  @append_credit selected2596 0 68 4 59324026541 0 (by decide) paid2596_68 chunk2596_68

private theorem chunk2596_72 : ((List.range' 72 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_76 : (∑ i∈Ico 0 76,selected2596 i)=59324026541 :=
  @append_credit selected2596 0 72 4 59324026541 0 (by decide) paid2596_72 chunk2596_72

private theorem chunk2596_76 : ((List.range' 76 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_80 : (∑ i∈Ico 0 80,selected2596 i)=59324026541 :=
  @append_credit selected2596 0 76 4 59324026541 0 (by decide) paid2596_76 chunk2596_76

private theorem chunk2596_80 : ((List.range' 80 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_84 : (∑ i∈Ico 0 84,selected2596 i)=59324026541 :=
  @append_credit selected2596 0 80 4 59324026541 0 (by decide) paid2596_80 chunk2596_80

private theorem chunk2596_84 : ((List.range' 84 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_88 : (∑ i∈Ico 0 88,selected2596 i)=59324026541 :=
  @append_credit selected2596 0 84 4 59324026541 0 (by decide) paid2596_84 chunk2596_84

private theorem chunk2596_88 : ((List.range' 88 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_92 : (∑ i∈Ico 0 92,selected2596 i)=59324026541 :=
  @append_credit selected2596 0 88 4 59324026541 0 (by decide) paid2596_88 chunk2596_88

private theorem chunk2596_92 : ((List.range' 92 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_96 : (∑ i∈Ico 0 96,selected2596 i)=59324026541 :=
  @append_credit selected2596 0 92 4 59324026541 0 (by decide) paid2596_92 chunk2596_92

private theorem chunk2596_96 : ((List.range' 96 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_100 : (∑ i∈Ico 0 100,selected2596 i)=59324026541 :=
  @append_credit selected2596 0 96 4 59324026541 0 (by decide) paid2596_96 chunk2596_96

private theorem chunk2596_100 : ((List.range' 100 2).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_102 : (∑ i∈Ico 0 102,selected2596 i)=59324026541 :=
  @append_credit selected2596 0 100 2 59324026541 0 (by decide) paid2596_100 chunk2596_100

theorem refund2596 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2596≤((n+1)^2-1)^4) (higher : 2597≤J) :
    (59324026541:ℝ)*1266*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1266 m :=
  @refund_from_read n A 2596 2597 J 1266 741 59324026541 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2596 2597 1266 741 prefix2596
      change (∑ i∈Ico 0 102,selected2596 i) ≤ _ at bound
      rwa [paid2596_102] at bound)

#print axioms refund2596

private def prefix2604 (i : ℕ) : ℕ := #[192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2604 (i : ℕ) : ℕ := rowCredit 2604 2605 1266 (min 745 (prefix2604 i)) i

private theorem chunk2604_0 : ((List.range' 0 4).map selected2604).sum=14736148628 := by
  decide +kernel

private theorem paid2604_4 : (∑ i∈Ico 0 4,selected2604 i)=14736148628 :=
  @append_credit selected2604 0 0 4 0 14736148628 (by decide) (by simp only [Ico_self,sum_empty]) chunk2604_0

private theorem chunk2604_4 : ((List.range' 4 4).map selected2604).sum=12179472198 := by
  decide +kernel

private theorem paid2604_8 : (∑ i∈Ico 0 8,selected2604 i)=26915620826 :=
  @append_credit selected2604 0 4 4 14736148628 12179472198 (by decide) paid2604_4 chunk2604_4

private theorem chunk2604_8 : ((List.range' 8 4).map selected2604).sum=9892496808 := by
  decide +kernel

private theorem paid2604_12 : (∑ i∈Ico 0 12,selected2604 i)=36808117634 :=
  @append_credit selected2604 0 8 4 26915620826 9892496808 (by decide) paid2604_8 chunk2604_8

private theorem chunk2604_12 : ((List.range' 12 4).map selected2604).sum=7864592029 := by
  decide +kernel

private theorem paid2604_16 : (∑ i∈Ico 0 16,selected2604 i)=44672709663 :=
  @append_credit selected2604 0 12 4 36808117634 7864592029 (by decide) paid2604_12 chunk2604_12

private theorem chunk2604_16 : ((List.range' 16 4).map selected2604).sum=6086912778 := by
  decide +kernel

private theorem paid2604_20 : (∑ i∈Ico 0 20,selected2604 i)=50759622441 :=
  @append_credit selected2604 0 16 4 44672709663 6086912778 (by decide) paid2604_16 chunk2604_16

private theorem chunk2604_20 : ((List.range' 20 4).map selected2604).sum=4551089711 := by
  decide +kernel

private theorem paid2604_24 : (∑ i∈Ico 0 24,selected2604 i)=55310712152 :=
  @append_credit selected2604 0 20 4 50759622441 4551089711 (by decide) paid2604_20 chunk2604_20

private theorem chunk2604_24 : ((List.range' 24 4).map selected2604).sum=3249259505 := by
  decide +kernel

private theorem paid2604_28 : (∑ i∈Ico 0 28,selected2604 i)=58559971657 :=
  @append_credit selected2604 0 24 4 55310712152 3249259505 (by decide) paid2604_24 chunk2604_24

private theorem chunk2604_28 : ((List.range' 28 4).map selected2604).sum=2174802961 := by
  decide +kernel

private theorem paid2604_32 : (∑ i∈Ico 0 32,selected2604 i)=60734774618 :=
  @append_credit selected2604 0 28 4 58559971657 2174802961 (by decide) paid2604_28 chunk2604_28

private theorem chunk2604_32 : ((List.range' 32 4).map selected2604).sum=1321679326 := by
  decide +kernel

private theorem paid2604_36 : (∑ i∈Ico 0 36,selected2604 i)=62056453944 :=
  @append_credit selected2604 0 32 4 60734774618 1321679326 (by decide) paid2604_32 chunk2604_32

private theorem chunk2604_36 : ((List.range' 36 4).map selected2604).sum=684527845 := by
  decide +kernel

private theorem paid2604_40 : (∑ i∈Ico 0 40,selected2604 i)=62740981789 :=
  @append_credit selected2604 0 36 4 62056453944 684527845 (by decide) paid2604_36 chunk2604_36

private theorem chunk2604_40 : ((List.range' 40 4).map selected2604).sum=258806595 := by
  decide +kernel

private theorem paid2604_44 : (∑ i∈Ico 0 44,selected2604 i)=62999788384 :=
  @append_credit selected2604 0 40 4 62740981789 258806595 (by decide) paid2604_40 chunk2604_40

private theorem chunk2604_44 : ((List.range' 44 4).map selected2604).sum=40658225 := by
  decide +kernel

private theorem paid2604_48 : (∑ i∈Ico 0 48,selected2604 i)=63040446609 :=
  @append_credit selected2604 0 44 4 62999788384 40658225 (by decide) paid2604_44 chunk2604_44

private theorem chunk2604_48 : ((List.range' 48 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_52 : (∑ i∈Ico 0 52,selected2604 i)=63040446609 :=
  @append_credit selected2604 0 48 4 63040446609 0 (by decide) paid2604_48 chunk2604_48

private theorem chunk2604_52 : ((List.range' 52 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_56 : (∑ i∈Ico 0 56,selected2604 i)=63040446609 :=
  @append_credit selected2604 0 52 4 63040446609 0 (by decide) paid2604_52 chunk2604_52

private theorem chunk2604_56 : ((List.range' 56 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_60 : (∑ i∈Ico 0 60,selected2604 i)=63040446609 :=
  @append_credit selected2604 0 56 4 63040446609 0 (by decide) paid2604_56 chunk2604_56

private theorem chunk2604_60 : ((List.range' 60 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_64 : (∑ i∈Ico 0 64,selected2604 i)=63040446609 :=
  @append_credit selected2604 0 60 4 63040446609 0 (by decide) paid2604_60 chunk2604_60

private theorem chunk2604_64 : ((List.range' 64 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_68 : (∑ i∈Ico 0 68,selected2604 i)=63040446609 :=
  @append_credit selected2604 0 64 4 63040446609 0 (by decide) paid2604_64 chunk2604_64

private theorem chunk2604_68 : ((List.range' 68 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_72 : (∑ i∈Ico 0 72,selected2604 i)=63040446609 :=
  @append_credit selected2604 0 68 4 63040446609 0 (by decide) paid2604_68 chunk2604_68

private theorem chunk2604_72 : ((List.range' 72 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_76 : (∑ i∈Ico 0 76,selected2604 i)=63040446609 :=
  @append_credit selected2604 0 72 4 63040446609 0 (by decide) paid2604_72 chunk2604_72

private theorem chunk2604_76 : ((List.range' 76 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_80 : (∑ i∈Ico 0 80,selected2604 i)=63040446609 :=
  @append_credit selected2604 0 76 4 63040446609 0 (by decide) paid2604_76 chunk2604_76

private theorem chunk2604_80 : ((List.range' 80 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_84 : (∑ i∈Ico 0 84,selected2604 i)=63040446609 :=
  @append_credit selected2604 0 80 4 63040446609 0 (by decide) paid2604_80 chunk2604_80

private theorem chunk2604_84 : ((List.range' 84 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_88 : (∑ i∈Ico 0 88,selected2604 i)=63040446609 :=
  @append_credit selected2604 0 84 4 63040446609 0 (by decide) paid2604_84 chunk2604_84

private theorem chunk2604_88 : ((List.range' 88 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_92 : (∑ i∈Ico 0 92,selected2604 i)=63040446609 :=
  @append_credit selected2604 0 88 4 63040446609 0 (by decide) paid2604_88 chunk2604_88

private theorem chunk2604_92 : ((List.range' 92 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_96 : (∑ i∈Ico 0 96,selected2604 i)=63040446609 :=
  @append_credit selected2604 0 92 4 63040446609 0 (by decide) paid2604_92 chunk2604_92

private theorem chunk2604_96 : ((List.range' 96 4).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_100 : (∑ i∈Ico 0 100,selected2604 i)=63040446609 :=
  @append_credit selected2604 0 96 4 63040446609 0 (by decide) paid2604_96 chunk2604_96

private theorem chunk2604_100 : ((List.range' 100 2).map selected2604).sum=0 := by
  decide +kernel

private theorem paid2604_102 : (∑ i∈Ico 0 102,selected2604 i)=63040446609 :=
  @append_credit selected2604 0 100 2 63040446609 0 (by decide) paid2604_100 chunk2604_100

theorem refund2604 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2604≤((n+1)^2-1)^4) (higher : 2605≤J) :
    (63040446609:ℝ)*1266*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1266 m :=
  @refund_from_read n A 2604 2605 J 1266 745 63040446609 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2604 2605 1266 745 prefix2604
      change (∑ i∈Ico 0 102,selected2604 i) ≤ _ at bound
      rwa [paid2604_102] at bound)

#print axioms refund2604

end OppermannP2.D9Terminal.H649
