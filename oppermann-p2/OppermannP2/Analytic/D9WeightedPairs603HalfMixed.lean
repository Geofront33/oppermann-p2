import OppermannP2.Analytic.D9WeightedRefund590MixedAddresses

/-! Directed repricing on the shared physical address 2400. -/

namespace OppermannP2.D9Terminal.H603HalfMixed

open Finset LegendreP2 SievePointwise
open HalfTable (scale halfTableVolume)
open DyadicPrimeMass (boundary)
open UnitPairs282 (append_credit)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def selected (i : ℕ) : ℕ :=
  UnitComplement.rowCredit 256 70 2400 2415 1179 (min 98 (H590Analytic.take2400 i)) i

private theorem chunk0 : ((List.range' 0 4).map selected).sum=457000734 := by
  decide +kernel

private theorem paid4 : (∑ i∈Ico 0 4,selected i)=457000734 :=
  @append_credit selected 0 0 4 0 457000734 (by decide) (by simp only [Ico_self,sum_empty]) chunk0

private theorem chunk4 : ((List.range' 4 4).map selected).sum=408851208 := by
  decide +kernel

private theorem paid8 : (∑ i∈Ico 0 8,selected i)=865851942 :=
  @append_credit selected 0 4 4 457000734 408851208 (by decide) paid4 chunk4

private theorem chunk8 : ((List.range' 8 4).map selected).sum=362912825 := by
  decide +kernel

private theorem paid12 : (∑ i∈Ico 0 12,selected i)=1228764767 :=
  @append_credit selected 0 8 4 865851942 362912825 (by decide) paid8 chunk8

private theorem chunk12 : ((List.range' 12 4).map selected).sum=319052597 := by
  decide +kernel

private theorem paid16 : (∑ i∈Ico 0 16,selected i)=1547817364 :=
  @append_credit selected 0 12 4 1228764767 319052597 (by decide) paid12 chunk12

private theorem chunk16 : ((List.range' 16 4).map selected).sum=277085551 := by
  decide +kernel

private theorem paid20 : (∑ i∈Ico 0 20,selected i)=1824902915 :=
  @append_credit selected 0 16 4 1547817364 277085551 (by decide) paid16 chunk16

private theorem chunk20 : ((List.range' 20 4).map selected).sum=236855336 := by
  decide +kernel

private theorem paid24 : (∑ i∈Ico 0 24,selected i)=2061758251 :=
  @append_credit selected 0 20 4 1824902915 236855336 (by decide) paid20 chunk20

private theorem chunk24 : ((List.range' 24 4).map selected).sum=4247203530 := by
  decide +kernel

private theorem paid28 : (∑ i∈Ico 0 28,selected i)=6308961781 :=
  @append_credit selected 0 24 4 2061758251 4247203530 (by decide) paid24 chunk24

private theorem chunk28 : ((List.range' 28 4).map selected).sum=2869975222 := by
  decide +kernel

private theorem paid32 : (∑ i∈Ico 0 32,selected i)=9178937003 :=
  @append_credit selected 0 28 4 6308961781 2869975222 (by decide) paid28 chunk28

private theorem chunk32 : ((List.range' 32 4).map selected).sum=1770943178 := by
  decide +kernel

private theorem paid36 : (∑ i∈Ico 0 36,selected i)=10949880181 :=
  @append_credit selected 0 32 4 9178937003 1770943178 (by decide) paid32 chunk32

private theorem chunk36 : ((List.range' 36 4).map selected).sum=942517808 := by
  decide +kernel

private theorem paid40 : (∑ i∈Ico 0 40,selected i)=11892397989 :=
  @append_credit selected 0 36 4 10949880181 942517808 (by decide) paid36 chunk36

private theorem chunk40 : ((List.range' 40 4).map selected).sum=378207527 := by
  decide +kernel

private theorem paid44 : (∑ i∈Ico 0 44,selected i)=12270605516 :=
  @append_credit selected 0 40 4 11892397989 378207527 (by decide) paid40 chunk40

private theorem chunk44 : ((List.range' 44 4).map selected).sum=72486664 := by
  decide +kernel

private theorem paid48 : (∑ i∈Ico 0 48,selected i)=12343092180 :=
  @append_credit selected 0 44 4 12270605516 72486664 (by decide) paid44 chunk44

private theorem chunk48 : ((List.range' 48 1).map selected).sum=218532 := by
  decide +kernel

private theorem paid49 : (∑ i∈Ico 0 49,selected i)=12343310712 :=
  @append_credit selected 0 48 1 12343092180 218532 (by decide) paid48 chunk48

theorem refund2414 {n A J : ℕ} (large : 2^48≤n) (one : 1≤A) (side : A=n^2 ∨ A=n*(n+1))
    (height : 2^2414≤((n+1)^2-1)^4) (higher : 2415≤J) :
    (90737895857:ℝ)*1179*halfTableVolume n 256 ≤
      (scale:ℝ)*∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund J 1179 m := by
  have low := (Nat.pow_le_pow_right (by decide) (by decide : 2360≤2414)).trans height
  have physical := (Nat.pow_le_pow_right (by decide) (by decide : 2400≤2414)).trans height
  have here := H590Analytic.mixed_refund_from_prefix (a:=2400) (J₀:=2415) (Y:=1179) (δ:=28)
    (rows:=49) (cols:=98) (G:=12343310712) large one side low physical (by decide)
    (by decide) (by decide) (by decide) (by decide) higher H590Analytic.take2400 paid49.ge
  simpa only [show 77062170577*1153*(696+28)/(1179*696)+12343310712 = (90737895857:ℕ) by decide,
    Nat.cast_ofNat] using here

#print axioms refund2414

end OppermannP2.D9Terminal.H603HalfMixed
