import OppermannP2.Analytic.D9WeightedRefund590MixedAddresses

/-! Directed repricing on the shared physical address 2371. -/

namespace OppermannP2.D9Terminal.H594HalfMixed

open Finset LegendreP2 SievePointwise
open HalfTable (scale halfTableVolume)
open DyadicPrimeMass (boundary)
open UnitPairs282 (append_credit)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def selected (i : ℕ) : ℕ :=
  UnitComplement.rowCredit 256 70 2371 2379 1162 (min 83 (H590Analytic.take2371 i)) i

private theorem chunk0 : ((List.range' 0 4).map selected).sum=432564775 := by
  decide +kernel

private theorem paid4 : (∑ i∈Ico 0 4,selected i)=432564775 :=
  @append_credit selected 0 0 4 0 432564775 (by decide) (by simp only [Ico_self,sum_empty]) chunk0

private theorem chunk4 : ((List.range' 4 4).map selected).sum=384025174 := by
  decide +kernel

private theorem paid8 : (∑ i∈Ico 0 8,selected i)=816589949 :=
  @append_credit selected 0 4 4 432564775 384025174 (by decide) paid4 chunk4

private theorem chunk8 : ((List.range' 8 4).map selected).sum=337687179 := by
  decide +kernel

private theorem paid12 : (∑ i∈Ico 0 12,selected i)=1154277128 :=
  @append_credit selected 0 8 4 816589949 337687179 (by decide) paid8 chunk8

private theorem chunk12 : ((List.range' 12 4).map selected).sum=293412631 := by
  decide +kernel

private theorem paid16 : (∑ i∈Ico 0 16,selected i)=1447689759 :=
  @append_credit selected 0 12 4 1154277128 293412631 (by decide) paid12 chunk12

private theorem chunk16 : ((List.range' 16 4).map selected).sum=251015314 := by
  decide +kernel

private theorem paid20 : (∑ i∈Ico 0 20,selected i)=1698705073 :=
  @append_credit selected 0 16 4 1447689759 251015314 (by decide) paid16 chunk16

private theorem chunk20 : ((List.range' 20 4).map selected).sum=210336936 := by
  decide +kernel

private theorem paid24 : (∑ i∈Ico 0 24,selected i)=1909042009 :=
  @append_credit selected 0 20 4 1698705073 210336936 (by decide) paid20 chunk20

private theorem chunk24 : ((List.range' 24 4).map selected).sum=3088551398 := by
  decide +kernel

private theorem paid28 : (∑ i∈Ico 0 28,selected i)=4997593407 :=
  @append_credit selected 0 24 4 1909042009 3088551398 (by decide) paid24 chunk24

private theorem chunk28 : ((List.range' 28 4).map selected).sum=1919177926 := by
  decide +kernel

private theorem paid32 : (∑ i∈Ico 0 32,selected i)=6916771333 :=
  @append_credit selected 0 28 4 4997593407 1919177926 (by decide) paid28 chunk28

private theorem chunk32 : ((List.range' 32 4).map selected).sum=1033874033 := by
  decide +kernel

private theorem paid36 : (∑ i∈Ico 0 36,selected i)=7950645366 :=
  @append_credit selected 0 32 4 6916771333 1033874033 (by decide) paid32 chunk32

private theorem chunk36 : ((List.range' 36 4).map selected).sum=425587934 := by
  decide +kernel

private theorem paid40 : (∑ i∈Ico 0 40,selected i)=8376233300 :=
  @append_credit selected 0 36 4 7950645366 425587934 (by decide) paid36 chunk36

private theorem chunk40 : ((List.range' 40 4).map selected).sum=88391364 := by
  decide +kernel

private theorem paid44 : (∑ i∈Ico 0 44,selected i)=8464624664 :=
  @append_credit selected 0 40 4 8376233300 88391364 (by decide) paid40 chunk40

private theorem chunk44 : ((List.range' 44 1).map selected).sum=700057 := by
  decide +kernel

private theorem paid45 : (∑ i∈Ico 0 45,selected i)=8465324721 :=
  @append_credit selected 0 44 1 8464624664 700057 (by decide) paid44 chunk44

theorem refund2378 {n A J : ℕ} (large : 2^48≤n) (one : 1≤A) (side : A=n^2 ∨ A=n*(n+1))
    (height : 2^2378≤((n+1)^2-1)^4) (higher : 2379≤J) :
    (85919403704:ℝ)*1162*halfTableVolume n 256 ≤
      (scale:ℝ)*∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund J 1162 m := by
  have low := (Nat.pow_le_pow_right (by decide) (by decide : 2360≤2378)).trans height
  have physical := (Nat.pow_le_pow_right (by decide) (by decide : 2371≤2378)).trans height
  have here := H590Analytic.mixed_refund_from_prefix (a:=2371) (J₀:=2379) (Y:=1162) (δ:=9)
    (rows:=45) (cols:=83) (G:=8465324721) large one side low physical (by decide)
    (by decide) (by decide) (by decide) (by decide) higher H590Analytic.take2371 paid45.ge
  simpa only [show 77062170577*1153*(696+9)/(1162*696)+8465324721 = (85919403704:ℕ) by decide,
    Nat.cast_ofNat] using here

#print axioms refund2378

end OppermannP2.D9Terminal.H594HalfMixed
