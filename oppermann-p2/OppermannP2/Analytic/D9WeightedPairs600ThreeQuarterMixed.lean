import OppermannP2.Analytic.D9WeightedRefund590MixedAddresses

/-! Directed repricing on the shared physical address 2400. -/

namespace OppermannP2.D9Terminal.H600ThreeQuarterMixed

open Finset LegendreP2 SievePointwise
open HalfTable (scale halfTableVolume)
open DyadicPrimeMass (boundary)
open UnitPairs282 (append_credit)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def selected (i : ℕ) : ℕ :=
  UnitComplement.rowCredit 256 70 2400 2404 1174 (min 98 (H590Analytic.take2400 i)) i

private theorem chunk0 : ((List.range' 0 4).map selected).sum=455117360 := by
  decide +kernel

private theorem paid4 : (∑ i∈Ico 0 4,selected i)=455117360 :=
  @append_credit selected 0 0 4 0 455117360 (by decide) (by simp only [Ico_self,sum_empty]) chunk0

private theorem chunk4 : ((List.range' 4 4).map selected).sum=407127723 := by
  decide +kernel

private theorem paid8 : (∑ i∈Ico 0 8,selected i)=862245083 :=
  @append_credit selected 0 4 4 455117360 407127723 (by decide) paid4 chunk4

private theorem chunk8 : ((List.range' 8 4).map selected).sum=361348005 := by
  decide +kernel

private theorem paid12 : (∑ i∈Ico 0 12,selected i)=1223593088 :=
  @append_credit selected 0 8 4 862245083 361348005 (by decide) paid8 chunk8

private theorem chunk12 : ((List.range' 12 4).map selected).sum=317645436 := by
  decide +kernel

private theorem paid16 : (∑ i∈Ico 0 16,selected i)=1541238524 :=
  @append_credit selected 0 12 4 1223593088 317645436 (by decide) paid12 chunk12

private theorem chunk16 : ((List.range' 16 4).map selected).sum=275835525 := by
  decide +kernel

private theorem paid20 : (∑ i∈Ico 0 20,selected i)=1817074049 :=
  @append_credit selected 0 16 4 1541238524 275835525 (by decide) paid16 chunk16

private theorem chunk20 : ((List.range' 20 4).map selected).sum=235762346 := by
  decide +kernel

private theorem paid24 : (∑ i∈Ico 0 24,selected i)=2052836395 :=
  @append_credit selected 0 20 4 1817074049 235762346 (by decide) paid20 chunk20

private theorem chunk24 : ((List.range' 24 4).map selected).sum=4225342370 := by
  decide +kernel

private theorem paid28 : (∑ i∈Ico 0 28,selected i)=6278178765 :=
  @append_credit selected 0 24 4 2052836395 4225342370 (by decide) paid24 chunk24

private theorem chunk28 : ((List.range' 28 4).map selected).sum=2855091150 := by
  decide +kernel

private theorem paid32 : (∑ i∈Ico 0 32,selected i)=9133269915 :=
  @append_credit selected 0 28 4 6278178765 2855091150 (by decide) paid28 chunk28

private theorem chunk32 : ((List.range' 32 4).map selected).sum=1761689520 := by
  decide +kernel

private theorem paid36 : (∑ i∈Ico 0 36,selected i)=10894959435 :=
  @append_credit selected 0 32 4 9133269915 1761689520 (by decide) paid32 chunk32

private theorem chunk36 : ((List.range' 36 4).map selected).sum=937555957 := by
  decide +kernel

private theorem paid40 : (∑ i∈Ico 0 40,selected i)=11832515392 :=
  @append_credit selected 0 36 4 10894959435 937555957 (by decide) paid36 chunk36

private theorem chunk40 : ((List.range' 40 4).map selected).sum=376201779 := by
  decide +kernel

private theorem paid44 : (∑ i∈Ico 0 44,selected i)=12208717171 :=
  @append_credit selected 0 40 4 11832515392 376201779 (by decide) paid40 chunk40

private theorem chunk44 : ((List.range' 44 4).map selected).sum=72099619 := by
  decide +kernel

private theorem paid48 : (∑ i∈Ico 0 48,selected i)=12280816790 :=
  @append_credit selected 0 44 4 12208717171 72099619 (by decide) paid44 chunk44

private theorem chunk48 : ((List.range' 48 1).map selected).sum=217359 := by
  decide +kernel

private theorem paid49 : (∑ i∈Ico 0 49,selected i)=12281034149 :=
  @append_credit selected 0 48 1 12280816790 217359 (by decide) paid48 chunk48

theorem refund2403 {n A J : ℕ} (large : 2^48≤n) (one : 1≤A) (side : A=n^2 ∨ A=n*(n+1))
    (height : 2^2403≤((n+1)^2-1)^4) (higher : 2404≤J) :
    (90357051597:ℝ)*1174*halfTableVolume n 256 ≤
      (scale:ℝ)*∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund J 1174 m := by
  have low := (Nat.pow_le_pow_right (by decide) (by decide : 2360≤2403)).trans height
  have physical := (Nat.pow_le_pow_right (by decide) (by decide : 2400≤2403)).trans height
  have here := H590Analytic.mixed_refund_from_prefix (a:=2400) (J₀:=2404) (Y:=1174) (δ:=22)
    (rows:=49) (cols:=98) (G:=12281034149) large one side low physical (by decide)
    (by decide) (by decide) (by decide) (by decide) higher H590Analytic.take2400 paid49.ge
  simpa only [show 77062170577*1153*(696+22)/(1174*696)+12281034149 = (90357051597:ℕ) by decide,
    Nat.cast_ofNat] using here

#print axioms refund2403

end OppermannP2.D9Terminal.H600ThreeQuarterMixed
