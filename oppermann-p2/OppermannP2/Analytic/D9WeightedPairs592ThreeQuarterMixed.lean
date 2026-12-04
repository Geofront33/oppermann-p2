import OppermannP2.Analytic.D9WeightedRefund590MixedAddresses

/-! Directed repricing on the shared physical address 2371. -/

namespace OppermannP2.D9Terminal.H592ThreeQuarterMixed

open Finset LegendreP2 SievePointwise
open HalfTable (scale halfTableVolume)
open DyadicPrimeMass (boundary)
open UnitPairs282 (append_credit)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def selected (i : ℕ) : ℕ :=
  UnitComplement.rowCredit 256 70 2371 2372 1159 (min 83 (H590Analytic.take2371 i)) i

private theorem chunk0 : ((List.range' 0 4).map selected).sum=431206360 := by
  decide +kernel

private theorem paid4 : (∑ i∈Ico 0 4,selected i)=431206360 :=
  @append_credit selected 0 0 4 0 431206360 (by decide) (by simp only [Ico_self,sum_empty]) chunk0

private theorem chunk4 : ((List.range' 4 4).map selected).sum=382793765 := by
  decide +kernel

private theorem paid8 : (∑ i∈Ico 0 8,selected i)=814000125 :=
  @append_credit selected 0 4 4 431206360 382793765 (by decide) paid4 chunk4

private theorem chunk8 : ((List.range' 8 4).map selected).sum=336581482 := by
  decide +kernel

private theorem paid12 : (∑ i∈Ico 0 12,selected i)=1150581607 :=
  @append_credit selected 0 8 4 814000125 336581482 (by decide) paid8 chunk8

private theorem chunk12 : ((List.range' 12 4).map selected).sum=292431556 := by
  decide +kernel

private theorem paid16 : (∑ i∈Ico 0 16,selected i)=1443013163 :=
  @append_credit selected 0 12 4 1150581607 292431556 (by decide) paid12 chunk12

private theorem chunk16 : ((List.range' 16 4).map selected).sum=250158184 := by
  decide +kernel

private theorem paid20 : (∑ i∈Ico 0 20,selected i)=1693171347 :=
  @append_credit selected 0 16 4 1443013163 250158184 (by decide) paid16 chunk16

private theorem chunk20 : ((List.range' 20 4).map selected).sum=209603419 := by
  decide +kernel

private theorem paid24 : (∑ i∈Ico 0 24,selected i)=1902774766 :=
  @append_credit selected 0 20 4 1693171347 209603419 (by decide) paid20 chunk20

private theorem chunk24 : ((List.range' 24 4).map selected).sum=3076779008 := by
  decide +kernel

private theorem paid28 : (∑ i∈Ico 0 28,selected i)=4979553774 :=
  @append_credit selected 0 24 4 1902774766 3076779008 (by decide) paid24 chunk24

private theorem chunk28 : ((List.range' 28 4).map selected).sum=1911810913 := by
  decide +kernel

private theorem paid32 : (∑ i∈Ico 0 32,selected i)=6891364687 :=
  @append_credit selected 0 28 4 4979553774 1911810913 (by decide) paid28 chunk28

private theorem chunk32 : ((List.range' 32 4).map selected).sum=1029877385 := by
  decide +kernel

private theorem paid36 : (∑ i∈Ico 0 36,selected i)=7921242072 :=
  @append_credit selected 0 32 4 6891364687 1029877385 (by decide) paid32 chunk32

private theorem chunk36 : ((List.range' 36 4).map selected).sum=423931315 := by
  decide +kernel

private theorem paid40 : (∑ i∈Ico 0 40,selected i)=8345173387 :=
  @append_credit selected 0 36 4 7921242072 423931315 (by decide) paid36 chunk36

private theorem chunk40 : ((List.range' 40 4).map selected).sum=88045060 := by
  decide +kernel

private theorem paid44 : (∑ i∈Ico 0 44,selected i)=8433218447 :=
  @append_credit selected 0 40 4 8345173387 88045060 (by decide) paid40 chunk40

private theorem chunk44 : ((List.range' 44 1).map selected).sum=697298 := by
  decide +kernel

private theorem paid45 : (∑ i∈Ico 0 45,selected i)=8433915745 :=
  @append_credit selected 0 44 1 8433218447 697298 (by decide) paid44 chunk44

theorem refund2371 {n A J : ℕ} (large : 2^48≤n) (one : 1≤A) (side : A=n^2 ∨ A=n*(n+1))
    (height : 2^2371≤((n+1)^2-1)^4) (higher : 2372≤J) :
    (85647886562:ℝ)*1159*halfTableVolume n 256 ≤
      (scale:ℝ)*∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund J 1159 m := by
  have low := (Nat.pow_le_pow_right (by decide) (by decide : 2360≤2371)).trans height
  have physical := (Nat.pow_le_pow_right (by decide) (by decide : 2371≤2371)).trans height
  have here := H590Analytic.mixed_refund_from_prefix (a:=2371) (J₀:=2372) (Y:=1159) (δ:=5)
    (rows:=45) (cols:=83) (G:=8433915745) large one side low physical (by decide)
    (by decide) (by decide) (by decide) (by decide) higher H590Analytic.take2371 paid45.ge
  simpa only [show 77062170577*1153*(696+5)/(1159*696)+8433915745 = (85647886562:ℕ) by decide,
    Nat.cast_ofNat] using here

#print axioms refund2371

end OppermannP2.D9Terminal.H592ThreeQuarterMixed
