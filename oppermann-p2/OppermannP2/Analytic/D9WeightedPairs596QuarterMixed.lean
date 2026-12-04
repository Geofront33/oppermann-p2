import OppermannP2.Analytic.D9WeightedRefund590MixedAddresses

/-! Directed repricing on the shared physical address 2371. -/

namespace OppermannP2.D9Terminal.H596QuarterMixed

open Finset LegendreP2 SievePointwise
open HalfTable (scale halfTableVolume)
open DyadicPrimeMass (boundary)
open UnitPairs282 (append_credit)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def selected (i : ℕ) : ℕ :=
  UnitComplement.rowCredit 256 70 2371 2386 1165 (min 83 (H590Analytic.take2371 i)) i

private theorem chunk0 : ((List.range' 0 4).map selected).sum=433916194 := by
  decide +kernel

private theorem paid4 : (∑ i∈Ico 0 4,selected i)=433916194 :=
  @append_credit selected 0 0 4 0 433916194 (by decide) (by simp only [Ico_self,sum_empty]) chunk0

private theorem chunk4 : ((List.range' 4 4).map selected).sum=385250237 := by
  decide +kernel

private theorem paid8 : (∑ i∈Ico 0 8,selected i)=819166431 :=
  @append_credit selected 0 4 4 433916194 385250237 (by decide) paid4 chunk4

private theorem chunk8 : ((List.range' 8 4).map selected).sum=338787182 := by
  decide +kernel

private theorem paid12 : (∑ i∈Ico 0 12,selected i)=1157953613 :=
  @append_credit selected 0 8 4 819166431 338787182 (by decide) paid8 chunk8

private theorem chunk12 : ((List.range' 12 4).map selected).sum=294388652 := by
  decide +kernel

private theorem paid16 : (∑ i∈Ico 0 16,selected i)=1452342265 :=
  @append_credit selected 0 12 4 1157953613 294388652 (by decide) paid12 chunk12

private theorem chunk16 : ((List.range' 16 4).map selected).sum=251868031 := by
  decide +kernel

private theorem paid20 : (∑ i∈Ico 0 20,selected i)=1704210296 :=
  @append_credit selected 0 16 4 1452342265 251868031 (by decide) paid16 chunk16

private theorem chunk20 : ((List.range' 20 4).map selected).sum=211066675 := by
  decide +kernel

private theorem paid24 : (∑ i∈Ico 0 24,selected i)=1915276971 :=
  @append_credit selected 0 20 4 1704210296 211066675 (by decide) paid20 chunk20

private theorem chunk24 : ((List.range' 24 4).map selected).sum=3100263166 := by
  decide +kernel

private theorem paid28 : (∑ i∈Ico 0 28,selected i)=5015540137 :=
  @append_credit selected 0 24 4 1915276971 3100263166 (by decide) paid24 chunk24

private theorem chunk28 : ((List.range' 28 4).map selected).sum=1926507010 := by
  decide +kernel

private theorem paid32 : (∑ i∈Ico 0 32,selected i)=6942047147 :=
  @append_credit selected 0 28 4 5015540137 1926507010 (by decide) paid28 chunk28

private theorem chunk32 : ((List.range' 32 4).map selected).sum=1037850094 := by
  decide +kernel

private theorem paid36 : (∑ i∈Ico 0 36,selected i)=7979897241 :=
  @append_credit selected 0 32 4 6942047147 1037850094 (by decide) paid32 chunk32

private theorem chunk36 : ((List.range' 36 4).map selected).sum=427236017 := by
  decide +kernel

private theorem paid40 : (∑ i∈Ico 0 40,selected i)=8407133258 :=
  @append_credit selected 0 36 4 7979897241 427236017 (by decide) paid36 chunk36

private theorem chunk40 : ((List.range' 40 4).map selected).sum=88735881 := by
  decide +kernel

private theorem paid44 : (∑ i∈Ico 0 44,selected i)=8495869139 :=
  @append_credit selected 0 40 4 8407133258 88735881 (by decide) paid40 chunk40

private theorem chunk44 : ((List.range' 44 1).map selected).sum=702800 := by
  decide +kernel

private theorem paid45 : (∑ i∈Ico 0 45,selected i)=8496571939 :=
  @append_credit selected 0 44 1 8495869139 702800 (by decide) paid44 chunk44

theorem refund2385 {n A J : ℕ} (large : 2^48≤n) (one : 1≤A) (side : A=n^2 ∨ A=n*(n+1))
    (height : 2^2385≤((n+1)^2-1)^4) (higher : 2386≤J) :
    (86189522480:ℝ)*1165*halfTableVolume n 256 ≤
      (scale:ℝ)*∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund J 1165 m := by
  have low := (Nat.pow_le_pow_right (by decide) (by decide : 2360≤2385)).trans height
  have physical := (Nat.pow_le_pow_right (by decide) (by decide : 2371≤2385)).trans height
  have here := H590Analytic.mixed_refund_from_prefix (a:=2371) (J₀:=2386) (Y:=1165) (δ:=13)
    (rows:=45) (cols:=83) (G:=8496571939) large one side low physical (by decide)
    (by decide) (by decide) (by decide) (by decide) higher H590Analytic.take2371 paid45.ge
  simpa only [show 77062170577*1153*(696+13)/(1165*696)+8496571939 = (86189522480:ℕ) by decide,
    Nat.cast_ofNat] using here

#print axioms refund2385

end OppermannP2.D9Terminal.H596QuarterMixed
