import OppermannP2.Analytic.D9TerminalPairsBank374Deep

/-! The height-987 refund reads the leading rows of the common pair bank. -/

namespace OppermannP2.D9Terminal.H987Wide

open Finset FineD9 SievePointwise
open SharedZ374 (shortPairRow shortPair_refund_read)
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private theorem pair_quote_chunk0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 987 3952 1948 154 i)=64011217638 := by
  decide +kernel

private theorem pair_quote_prefix0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 987 3952 1948 154 i)=64011217638 :=
  pair_quote_chunk0

private theorem pair_quote_chunk1 :
    (∑ i∈Finset.Ico 2 4,shortPairRow 374 987 3952 1948 154 i)=77867683253 := by
  decide +kernel

private theorem pair_quote_prefix1 :
    (∑ i∈Finset.Ico 0 4,shortPairRow 374 987 3952 1948 154 i)=141878900891 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 987 3952 1948 154) (by decide : 0 ≤ 2)
      (by decide : 2 ≤ 4),pair_quote_prefix0,pair_quote_chunk1]

private theorem pair_quote_chunk2 :
    (∑ i∈Finset.Ico 4 6,shortPairRow 374 987 3952 1948 154 i)=53684115993 := by
  decide +kernel

private theorem pair_quote_prefix2 :
    (∑ i∈Finset.Ico 0 6,shortPairRow 374 987 3952 1948 154 i)=195563016884 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 987 3952 1948 154) (by decide : 0 ≤ 4)
      (by decide : 4 ≤ 6),pair_quote_prefix1,pair_quote_chunk2]

private theorem pair_quote_chunk3 :
    (∑ i∈Finset.Ico 6 8,shortPairRow 374 987 3952 1948 154 i)=34668349736 := by
  decide +kernel

private theorem pair_quote_prefix3 :
    (∑ i∈Finset.Ico 0 8,shortPairRow 374 987 3952 1948 154 i)=230231366620 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 987 3952 1948 154) (by decide : 0 ≤ 6)
      (by decide : 6 ≤ 8),pair_quote_prefix2,pair_quote_chunk3]

private theorem pair_quote_chunk4 :
    (∑ i∈Finset.Ico 8 10,shortPairRow 374 987 3952 1948 154 i)=20239049247 := by
  decide +kernel

private theorem pair_quote_prefix4 :
    (∑ i∈Finset.Ico 0 10,shortPairRow 374 987 3952 1948 154 i)=250470415867 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 987 3952 1948 154) (by decide : 0 ≤ 8)
      (by decide : 8 ≤ 10),pair_quote_prefix3,pair_quote_chunk4]

private theorem pair_quote_chunk5 :
    (∑ i∈Finset.Ico 10 12,shortPairRow 374 987 3952 1948 154 i)=9936393582 := by
  decide +kernel

private theorem pair_quote_prefix5 :
    (∑ i∈Finset.Ico 0 12,shortPairRow 374 987 3952 1948 154 i)=260406809449 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 987 3952 1948 154) (by decide : 0 ≤ 10)
      (by decide : 10 ≤ 12),pair_quote_prefix4,pair_quote_chunk5]

private theorem pair_quote_chunk6 :
    (∑ i∈Finset.Ico 12 14,shortPairRow 374 987 3952 1948 154 i)=3404434158 := by
  decide +kernel

private theorem pair_quote_prefix6 :
    (∑ i∈Finset.Ico 0 14,shortPairRow 374 987 3952 1948 154 i)=263811243607 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 987 3952 1948 154) (by decide : 0 ≤ 12)
      (by decide : 12 ≤ 14),pair_quote_prefix5,pair_quote_chunk6]

private theorem pair_quote_chunk7 :
    (∑ i∈Finset.Ico 14 16,shortPairRow 374 987 3952 1948 154 i)=378629201 := by
  decide +kernel

private theorem pair_quote_prefix7 :
    (∑ i∈Finset.Ico 0 16,shortPairRow 374 987 3952 1948 154 i)=264189872808 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 987 3952 1948 154) (by decide : 0 ≤ 14)
      (by decide : 14 ≤ 16),pair_quote_prefix6,pair_quote_chunk7]

private theorem pair_quote_chunk8 :
    (∑ i∈Finset.Ico 16 18,shortPairRow 374 987 3952 1948 154 i)=0 := by
  decide +kernel

private theorem pair_quote_prefix8 :
    (∑ i∈Finset.Ico 0 18,shortPairRow 374 987 3952 1948 154 i)=264189872808 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 987 3952 1948 154) (by decide : 0 ≤ 16)
      (by decide : 16 ≤ 18),pair_quote_prefix7,pair_quote_chunk8]

private theorem pair_quote_chunk9 :
    (∑ i∈Finset.Ico 18 20,shortPairRow 374 987 3952 1948 154 i)=0 := by
  decide +kernel

private theorem pair_quote_prefix9 :
    (∑ i∈Finset.Ico 0 20,shortPairRow 374 987 3952 1948 154 i)=264189872808 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 987 3952 1948 154) (by decide : 0 ≤ 18)
      (by decide : 18 ≤ 20),pair_quote_prefix8,pair_quote_chunk9]

private theorem pair_quote_chunk10 :
    (∑ i∈Finset.Ico 20 22,shortPairRow 374 987 3952 1948 154 i)=0 := by
  decide +kernel

private theorem pair_quote_prefix10 :
    (∑ i∈Finset.Ico 0 22,shortPairRow 374 987 3952 1948 154 i)=264189872808 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 987 3952 1948 154) (by decide : 0 ≤ 20)
      (by decide : 20 ≤ 22),pair_quote_prefix9,pair_quote_chunk10]

private theorem pair_quote :
    264189872808 ≤ ∑ i∈range 22,shortPairRow 374 987 3952 1948 154 i := by
  rw [←Nat.Ico_zero_eq_range]
  exact pair_quote_prefix10.ge

theorem refund_read {n A J : ℕ} (large : 2^48≤n) (left : 1≤A)
    (height : (2:ℕ)^3948≤((n+1)^2-1)^4) (score : 3952≤J) :
    (264189872808:ℝ)*1948*halfTableVolume n 374≤(scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 1948 m := by
  apply shortPair_refund_read (h:=987) (J₀:=3952) (rows:=22) (cols:=154)
    large left (by decide) (by decide) (by decide) score (by decide) height (by decide) (by decide) _ pair_quote
  intro i hi j hj _
  unfold QuarterRectangle.address gridBox endScore offset
  dsimp only
  omega

#print axioms refund_read

end OppermannP2.D9Terminal.H987Wide
