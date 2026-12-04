import OppermannP2.Analytic.D9WeightedRefund590MixedAddresses

/-! Directed repricing on the shared physical address 2390. -/

namespace OppermannP2.D9Terminal.H597ThreeQuarterMixed

open Finset LegendreP2 SievePointwise
open HalfTable (scale halfTableVolume)
open DyadicPrimeMass (boundary)
open UnitPairs282 (append_credit)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def selected (i : ℕ) : ℕ :=
  UnitComplement.rowCredit 256 70 2390 2392 1168 (min 93 (H590Analytic.take2390 i)) i

private theorem chunk0 : ((List.range' 0 4).map selected).sum=447483174 := by
  decide +kernel

private theorem paid4 : (∑ i∈Ico 0 4,selected i)=447483174 :=
  @append_credit selected 0 0 4 0 447483174 (by decide) (by simp only [Ico_self,sum_empty]) chunk0

private theorem chunk4 : ((List.range' 4 4).map selected).sum=399335217 := by
  decide +kernel

private theorem paid8 : (∑ i∈Ico 0 8,selected i)=846818391 :=
  @append_credit selected 0 4 4 447483174 399335217 (by decide) paid4 chunk4

private theorem chunk8 : ((List.range' 8 4).map selected).sum=353395580 := by
  decide +kernel

private theorem paid12 : (∑ i∈Ico 0 12,selected i)=1200213971 :=
  @append_credit selected 0 8 4 846818391 353395580 (by decide) paid8 chunk8

private theorem chunk12 : ((List.range' 12 4).map selected).sum=309529747 := by
  decide +kernel

private theorem paid16 : (∑ i∈Ico 0 16,selected i)=1509743718 :=
  @append_credit selected 0 12 4 1200213971 309529747 (by decide) paid12 chunk12

private theorem chunk16 : ((List.range' 16 4).map selected).sum=267552728 := by
  decide +kernel

private theorem paid20 : (∑ i∈Ico 0 20,selected i)=1777296446 :=
  @append_credit selected 0 16 4 1509743718 267552728 (by decide) paid16 chunk16

private theorem chunk20 : ((List.range' 20 4).map selected).sum=227307881 := by
  decide +kernel

private theorem paid24 : (∑ i∈Ico 0 24,selected i)=2004604327 :=
  @append_credit selected 0 20 4 1777296446 227307881 (by decide) paid20 chunk20

private theorem chunk24 : ((List.range' 24 4).map selected).sum=3828693160 := by
  decide +kernel

private theorem paid28 : (∑ i∈Ico 0 28,selected i)=5833297487 :=
  @append_credit selected 0 24 4 2004604327 3828693160 (by decide) paid24 chunk24

private theorem chunk28 : ((List.range' 28 4).map selected).sum=2524792463 := by
  decide +kernel

private theorem paid32 : (∑ i∈Ico 0 32,selected i)=8358089950 :=
  @append_credit selected 0 28 4 5833297487 2524792463 (by decide) paid28 chunk28

private theorem chunk32 : ((List.range' 32 4).map selected).sum=1499811495 := by
  decide +kernel

private theorem paid36 : (∑ i∈Ico 0 36,selected i)=9857901445 :=
  @append_credit selected 0 32 4 8358089950 1499811495 (by decide) paid32 chunk32

private theorem chunk36 : ((List.range' 36 4).map selected).sum=746334066 := by
  decide +kernel

private theorem paid40 : (∑ i∈Ico 0 40,selected i)=10604235511 :=
  @append_credit selected 0 36 4 9857901445 746334066 (by decide) paid36 chunk36

private theorem chunk40 : ((List.range' 40 4).map selected).sum=258044144 := by
  decide +kernel

private theorem paid44 : (∑ i∈Ico 0 44,selected i)=10862279655 :=
  @append_credit selected 0 40 4 10604235511 258044144 (by decide) paid40 chunk40

private theorem chunk44 : ((List.range' 44 4).map selected).sum=29621446 := by
  decide +kernel

private theorem paid48 : (∑ i∈Ico 0 48,selected i)=10891901101 :=
  @append_credit selected 0 44 4 10862279655 29621446 (by decide) paid44 chunk44

theorem refund2391 {n A J : ℕ} (large : 2^48≤n) (one : 1≤A) (side : A=n^2 ∨ A=n*(n+1))
    (height : 2^2391≤((n+1)^2-1)^4) (higher : 2392≤J) :
    (88713196547:ℝ)*1168*halfTableVolume n 256 ≤
      (scale:ℝ)*∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund J 1168 m := by
  have low := (Nat.pow_le_pow_right (by decide) (by decide : 2360≤2391)).trans height
  have physical := (Nat.pow_le_pow_right (by decide) (by decide : 2390≤2391)).trans height
  have here := H590Analytic.mixed_refund_from_prefix (a:=2390) (J₀:=2392) (Y:=1168) (δ:=16)
    (rows:=48) (cols:=93) (G:=10891901101) large one side low physical (by decide)
    (by decide) (by decide) (by decide) (by decide) higher H590Analytic.take2390 paid48.ge
  simpa only [show 77062170577*1153*(696+16)/(1168*696)+10891901101 = (88713196547:ℕ) by decide,
    Nat.cast_ofNat] using here

#print axioms refund2391

end OppermannP2.D9Terminal.H597ThreeQuarterMixed
