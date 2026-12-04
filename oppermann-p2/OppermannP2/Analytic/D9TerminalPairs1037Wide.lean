import OppermannP2.Analytic.D9TerminalPairsBank374Deep

/-! The height-1037 refund reads the leading rows of the common pair bank. -/

namespace OppermannP2.D9Terminal.H1037Wide

open Finset FineD9 SievePointwise
open SharedZ374 (shortPairRow shortPair_refund_read)
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private theorem pair_quote_chunk0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1037 4152 2042 167 i)=81887489053 := by
  decide +kernel

private theorem pair_quote_prefix0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1037 4152 2042 167 i)=81887489053 :=
  pair_quote_chunk0

private theorem pair_quote_chunk1 :
    (∑ i∈Finset.Ico 2 4,shortPairRow 374 1037 4152 2042 167 i)=104029074295 := by
  decide +kernel

private theorem pair_quote_prefix1 :
    (∑ i∈Finset.Ico 0 4,shortPairRow 374 1037 4152 2042 167 i)=185916563348 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1037 4152 2042 167) (by decide : 0 ≤ 2)
      (by decide : 2 ≤ 4),pair_quote_prefix0,pair_quote_chunk1]

private theorem pair_quote_chunk2 :
    (∑ i∈Finset.Ico 4 6,shortPairRow 374 1037 4152 2042 167 i)=76773948104 := by
  decide +kernel

private theorem pair_quote_prefix2 :
    (∑ i∈Finset.Ico 0 6,shortPairRow 374 1037 4152 2042 167 i)=262690511452 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1037 4152 2042 167) (by decide : 0 ≤ 4)
      (by decide : 4 ≤ 6),pair_quote_prefix1,pair_quote_chunk2]

private theorem pair_quote_chunk3 :
    (∑ i∈Finset.Ico 6 8,shortPairRow 374 1037 4152 2042 167 i)=54548433823 := by
  decide +kernel

private theorem pair_quote_prefix3 :
    (∑ i∈Finset.Ico 0 8,shortPairRow 374 1037 4152 2042 167 i)=317238945275 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1037 4152 2042 167) (by decide : 0 ≤ 6)
      (by decide : 6 ≤ 8),pair_quote_prefix2,pair_quote_chunk3]

private theorem pair_quote_chunk4 :
    (∑ i∈Finset.Ico 8 10,shortPairRow 374 1037 4152 2042 167 i)=36747571843 := by
  decide +kernel

private theorem pair_quote_prefix4 :
    (∑ i∈Finset.Ico 0 10,shortPairRow 374 1037 4152 2042 167 i)=353986517118 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1037 4152 2042 167) (by decide : 0 ≤ 8)
      (by decide : 8 ≤ 10),pair_quote_prefix3,pair_quote_chunk4]

private theorem pair_quote_chunk5 :
    (∑ i∈Finset.Ico 10 12,shortPairRow 374 1037 4152 2042 167 i)=22881896399 := by
  decide +kernel

private theorem pair_quote_prefix5 :
    (∑ i∈Finset.Ico 0 12,shortPairRow 374 1037 4152 2042 167 i)=376868413517 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1037 4152 2042 167) (by decide : 0 ≤ 10)
      (by decide : 10 ≤ 12),pair_quote_prefix4,pair_quote_chunk5]

private theorem pair_quote_chunk6 :
    (∑ i∈Finset.Ico 12 14,shortPairRow 374 1037 4152 2042 167 i)=12558617353 := by
  decide +kernel

private theorem pair_quote_prefix6 :
    (∑ i∈Finset.Ico 0 14,shortPairRow 374 1037 4152 2042 167 i)=389427030870 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1037 4152 2042 167) (by decide : 0 ≤ 12)
      (by decide : 12 ≤ 14),pair_quote_prefix5,pair_quote_chunk6]

private theorem pair_quote_chunk7 :
    (∑ i∈Finset.Ico 14 16,shortPairRow 374 1037 4152 2042 167 i)=5467149441 := by
  decide +kernel

private theorem pair_quote_prefix7 :
    (∑ i∈Finset.Ico 0 16,shortPairRow 374 1037 4152 2042 167 i)=394894180311 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1037 4152 2042 167) (by decide : 0 ≤ 14)
      (by decide : 14 ≤ 16),pair_quote_prefix6,pair_quote_chunk7]

private theorem pair_quote_chunk8 :
    (∑ i∈Finset.Ico 16 18,shortPairRow 374 1037 4152 2042 167 i)=1368838344 := by
  decide +kernel

private theorem pair_quote_prefix8 :
    (∑ i∈Finset.Ico 0 18,shortPairRow 374 1037 4152 2042 167 i)=396263018655 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1037 4152 2042 167) (by decide : 0 ≤ 16)
      (by decide : 16 ≤ 18),pair_quote_prefix7,pair_quote_chunk8]

private theorem pair_quote_chunk9 :
    (∑ i∈Finset.Ico 18 20,shortPairRow 374 1037 4152 2042 167 i)=33758062 := by
  decide +kernel

private theorem pair_quote_prefix9 :
    (∑ i∈Finset.Ico 0 20,shortPairRow 374 1037 4152 2042 167 i)=396296776717 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1037 4152 2042 167) (by decide : 0 ≤ 18)
      (by decide : 18 ≤ 20),pair_quote_prefix8,pair_quote_chunk9]

private theorem pair_quote_chunk10 :
    (∑ i∈Finset.Ico 20 22,shortPairRow 374 1037 4152 2042 167 i)=0 := by
  decide +kernel

private theorem pair_quote_prefix10 :
    (∑ i∈Finset.Ico 0 22,shortPairRow 374 1037 4152 2042 167 i)=396296776717 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1037 4152 2042 167) (by decide : 0 ≤ 20)
      (by decide : 20 ≤ 22),pair_quote_prefix9,pair_quote_chunk10]

private theorem pair_quote :
    396296776717 ≤ ∑ i∈range 22,shortPairRow 374 1037 4152 2042 167 i := by
  rw [←Nat.Ico_zero_eq_range]
  exact pair_quote_prefix10.ge

theorem refund_read {n A J : ℕ} (large : 2^48≤n) (left : 1≤A)
    (height : (2:ℕ)^4148≤((n+1)^2-1)^4) (score : 4152≤J) :
    (396296776717:ℝ)*2042*halfTableVolume n 374≤(scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 2042 m := by
  apply shortPair_refund_read (h:=1037) (J₀:=4152) (rows:=22) (cols:=167)
    large left (by decide) (by decide) (by decide) score (by decide) height (by decide) (by decide) _ pair_quote
  intro i hi j hj _
  unfold QuarterRectangle.address gridBox endScore offset
  dsimp only
  omega

#print axioms refund_read

end OppermannP2.D9Terminal.H1037Wide
