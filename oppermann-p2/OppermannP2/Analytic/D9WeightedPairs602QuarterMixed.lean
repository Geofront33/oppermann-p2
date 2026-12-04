import OppermannP2.Analytic.D9WeightedRefund590MixedAddresses

/-! Directed repricing on the shared physical address 2400. -/

namespace OppermannP2.D9Terminal.H602QuarterMixed

open Finset LegendreP2 SievePointwise
open HalfTable (scale halfTableVolume)
open DyadicPrimeMass (boundary)
open UnitPairs282 (append_credit)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def selected (i : ℕ) : ℕ :=
  UnitComplement.rowCredit 256 70 2400 2410 1177 (min 98 (H590Analytic.take2400 i)) i

private theorem chunk0 : ((List.range' 0 4).map selected).sum=455867310 := by
  decide +kernel

private theorem paid4 : (∑ i∈Ico 0 4,selected i)=455867310 :=
  @append_credit selected 0 0 4 0 455867310 (by decide) (by simp only [Ico_self,sum_empty]) chunk0

private theorem chunk4 : ((List.range' 4 4).map selected).sum=407817977 := by
  decide +kernel

private theorem paid8 : (∑ i∈Ico 0 8,selected i)=863685287 :=
  @append_credit selected 0 4 4 455867310 407817977 (by decide) paid4 chunk4

private theorem chunk8 : ((List.range' 8 4).map selected).sum=361978241 := by
  decide +kernel

private theorem paid12 : (∑ i∈Ico 0 12,selected i)=1225663528 :=
  @append_credit selected 0 8 4 863685287 361978241 (by decide) paid8 chunk8

private theorem chunk12 : ((List.range' 12 4).map selected).sum=318215272 := by
  decide +kernel

private theorem paid16 : (∑ i∈Ico 0 16,selected i)=1543878800 :=
  @append_credit selected 0 12 4 1225663528 318215272 (by decide) paid12 chunk12

private theorem chunk16 : ((List.range' 16 4).map selected).sum=276344423 := by
  decide +kernel

private theorem paid20 : (∑ i∈Ico 0 20,selected i)=1820223223 :=
  @append_credit selected 0 16 4 1543878800 276344423 (by decide) paid16 chunk16

private theorem chunk20 : ((List.range' 20 4).map selected).sum=236209616 := by
  decide +kernel

private theorem paid24 : (∑ i∈Ico 0 24,selected i)=2056432839 :=
  @append_credit selected 0 20 4 1820223223 236209616 (by decide) paid20 chunk20

private theorem chunk24 : ((List.range' 24 4).map selected).sum=4234496564 := by
  decide +kernel

private theorem paid28 : (∑ i∈Ico 0 28,selected i)=6290929403 :=
  @append_credit selected 0 24 4 2056432839 4234496564 (by decide) paid24 chunk24

private theorem chunk28 : ((List.range' 28 4).map selected).sum=2861332959 := by
  decide +kernel

private theorem paid32 : (∑ i∈Ico 0 32,selected i)=9152262362 :=
  @append_credit selected 0 28 4 6290929403 2861332959 (by decide) paid28 chunk28

private theorem chunk32 : ((List.range' 32 4).map selected).sum=1765575835 := by
  decide +kernel

private theorem paid36 : (∑ i∈Ico 0 36,selected i)=10917838197 :=
  @append_credit selected 0 32 4 9152262362 1765575835 (by decide) paid32 chunk32

private theorem chunk36 : ((List.range' 36 4).map selected).sum=939642825 := by
  decide +kernel

private theorem paid40 : (∑ i∈Ico 0 40,selected i)=11857481022 :=
  @append_credit selected 0 36 4 10917838197 939642825 (by decide) paid36 chunk36

private theorem chunk40 : ((List.range' 40 4).map selected).sum=377046546 := by
  decide +kernel

private theorem paid44 : (∑ i∈Ico 0 44,selected i)=12234527568 :=
  @append_credit selected 0 40 4 11857481022 377046546 (by decide) paid40 chunk40

private theorem chunk44 : ((List.range' 44 4).map selected).sum=72262838 := by
  decide +kernel

private theorem paid48 : (∑ i∈Ico 0 48,selected i)=12306790406 :=
  @append_credit selected 0 44 4 12234527568 72262838 (by decide) paid44 chunk44

private theorem chunk48 : ((List.range' 48 1).map selected).sum=217854 := by
  decide +kernel

private theorem paid49 : (∑ i∈Ico 0 49,selected i)=12307008260 :=
  @append_credit selected 0 48 1 12306790406 217854 (by decide) paid48 chunk48

theorem refund2409 {n A J : ℕ} (large : 2^48≤n) (one : 1≤A) (side : A=n^2 ∨ A=n*(n+1))
    (height : 2^2409≤((n+1)^2-1)^4) (higher : 2410≤J) :
    (90509412835:ℝ)*1177*halfTableVolume n 256 ≤
      (scale:ℝ)*∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund J 1177 m := by
  have low := (Nat.pow_le_pow_right (by decide) (by decide : 2360≤2409)).trans height
  have physical := (Nat.pow_le_pow_right (by decide) (by decide : 2400≤2409)).trans height
  have here := H590Analytic.mixed_refund_from_prefix (a:=2400) (J₀:=2410) (Y:=1177) (δ:=25)
    (rows:=49) (cols:=98) (G:=12307008260) large one side low physical (by decide)
    (by decide) (by decide) (by decide) (by decide) higher H590Analytic.take2400 paid49.ge
  simpa only [show 77062170577*1153*(696+25)/(1177*696)+12307008260 = (90509412835:ℕ) by decide,
    Nat.cast_ofNat] using here

#print axioms refund2409

end OppermannP2.D9Terminal.H602QuarterMixed
