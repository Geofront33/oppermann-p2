import OppermannP2.Analytic.D9WeightedRefund590MixedAddresses

/-! Directed repricing on the shared physical address 2390. -/

namespace OppermannP2.D9Terminal.H599QuarterMixed

open Finset LegendreP2 SievePointwise
open HalfTable (scale halfTableVolume)
open DyadicPrimeMass (boundary)
open UnitPairs282 (append_credit)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def selected (i : ℕ) : ℕ :=
  UnitComplement.rowCredit 256 70 2390 2398 1171 (min 93 (H590Analytic.take2390 i)) i

private theorem chunk0 : ((List.range' 0 4).map selected).sum=448230611 := by
  decide +kernel

private theorem paid4 : (∑ i∈Ico 0 4,selected i)=448230611 :=
  @append_credit selected 0 0 4 0 448230611 (by decide) (by simp only [Ico_self,sum_empty]) chunk0

private theorem chunk4 : ((List.range' 4 4).map selected).sum=400021567 := by
  decide +kernel

private theorem paid8 : (∑ i∈Ico 0 8,selected i)=848252178 :=
  @append_credit selected 0 4 4 448230611 400021567 (by decide) paid4 chunk4

private theorem chunk8 : ((List.range' 8 4).map selected).sum=354020480 := by
  decide +kernel

private theorem paid12 : (∑ i∈Ico 0 12,selected i)=1202272658 :=
  @append_credit selected 0 8 4 848252178 354020480 (by decide) paid8 chunk8

private theorem chunk12 : ((List.range' 12 4).map selected).sum=310092772 := by
  decide +kernel

private theorem paid16 : (∑ i∈Ico 0 16,selected i)=1512365430 :=
  @append_credit selected 0 12 4 1202272658 310092772 (by decide) paid12 chunk12

private theorem chunk16 : ((List.range' 16 4).map selected).sum=268053282 := by
  decide +kernel

private theorem paid20 : (∑ i∈Ico 0 20,selected i)=1780418712 :=
  @append_credit selected 0 16 4 1512365430 268053282 (by decide) paid16 chunk16

private theorem chunk20 : ((List.range' 20 4).map selected).sum=227745217 := by
  decide +kernel

private theorem paid24 : (∑ i∈Ico 0 24,selected i)=2008163929 :=
  @append_credit selected 0 20 4 1780418712 227745217 (by decide) paid20 chunk20

private theorem chunk24 : ((List.range' 24 4).map selected).sum=3837061779 := by
  decide +kernel

private theorem paid28 : (∑ i∈Ico 0 28,selected i)=5845225708 :=
  @append_credit selected 0 24 4 2008163929 3837061779 (by decide) paid24 chunk24

private theorem chunk28 : ((List.range' 28 4).map selected).sum=2530361453 := by
  decide +kernel

private theorem paid32 : (∑ i∈Ico 0 32,selected i)=8375587161 :=
  @append_credit selected 0 28 4 5845225708 2530361453 (by decide) paid28 chunk28

private theorem chunk32 : ((List.range' 32 4).map selected).sum=1503149754 := by
  decide +kernel

private theorem paid36 : (∑ i∈Ico 0 36,selected i)=9878736915 :=
  @append_credit selected 0 32 4 8375587161 1503149754 (by decide) paid32 chunk32

private theorem chunk36 : ((List.range' 36 4).map selected).sum=748010196 := by
  decide +kernel

private theorem paid40 : (∑ i∈Ico 0 40,selected i)=10626747111 :=
  @append_credit selected 0 36 4 9878736915 748010196 (by decide) paid36 chunk36

private theorem chunk40 : ((List.range' 40 4).map selected).sum=258628753 := by
  decide +kernel

private theorem paid44 : (∑ i∈Ico 0 44,selected i)=10885375864 :=
  @append_credit selected 0 40 4 10626747111 258628753 (by decide) paid40 chunk40

private theorem chunk44 : ((List.range' 44 4).map selected).sum=29689074 := by
  decide +kernel

private theorem paid48 : (∑ i∈Ico 0 48,selected i)=10915064938 :=
  @append_credit selected 0 44 4 10885375864 29689074 (by decide) paid44 chunk44

theorem refund2397 {n A J : ℕ} (large : 2^48≤n) (one : 1≤A) (side : A=n^2 ∨ A=n*(n+1))
    (height : 2^2397≤((n+1)^2-1)^4) (higher : 2398≤J) :
    (88864047673:ℝ)*1171*halfTableVolume n 256 ≤
      (scale:ℝ)*∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund J 1171 m := by
  have low := (Nat.pow_le_pow_right (by decide) (by decide : 2360≤2397)).trans height
  have physical := (Nat.pow_le_pow_right (by decide) (by decide : 2390≤2397)).trans height
  have here := H590Analytic.mixed_refund_from_prefix (a:=2390) (J₀:=2398) (Y:=1171) (δ:=19)
    (rows:=48) (cols:=93) (G:=10915064938) large one side low physical (by decide)
    (by decide) (by decide) (by decide) (by decide) higher H590Analytic.take2390 paid48.ge
  simpa only [show 77062170577*1153*(696+19)/(1171*696)+10915064938 = (88864047673:ℕ) by decide,
    Nat.cast_ofNat] using here

#print axioms refund2397

end OppermannP2.D9Terminal.H599QuarterMixed
