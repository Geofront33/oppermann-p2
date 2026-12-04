import OppermannP2.Analytic.D9TerminalPairsBank374Deep

/-! The height-1026 refund reads the leading rows of the common pair bank. -/

namespace OppermannP2.D9Terminal.H1026Wide

open Finset FineD9 SievePointwise
open SharedZ374 (shortPairRow shortPair_refund_read)
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private theorem pair_quote_chunk0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1026 4108 2026 164 i)=77493813276 := by
  decide +kernel

private theorem pair_quote_prefix0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1026 4108 2026 164 i)=77493813276 :=
  pair_quote_chunk0

private theorem pair_quote_chunk1 :
    (∑ i∈Finset.Ico 2 4,shortPairRow 374 1026 4108 2026 164 i)=97653081252 := by
  decide +kernel

private theorem pair_quote_prefix1 :
    (∑ i∈Finset.Ico 0 4,shortPairRow 374 1026 4108 2026 164 i)=175146894528 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1026 4108 2026 164) (by decide : 0 ≤ 2)
      (by decide : 2 ≤ 4),pair_quote_prefix0,pair_quote_chunk1]

private theorem pair_quote_chunk2 :
    (∑ i∈Finset.Ico 4 6,shortPairRow 374 1026 4108 2026 164 i)=71179460750 := by
  decide +kernel

private theorem pair_quote_prefix2 :
    (∑ i∈Finset.Ico 0 6,shortPairRow 374 1026 4108 2026 164 i)=246326355278 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1026 4108 2026 164) (by decide : 0 ≤ 4)
      (by decide : 4 ≤ 6),pair_quote_prefix1,pair_quote_chunk2]

private theorem pair_quote_chunk3 :
    (∑ i∈Finset.Ico 6 8,shortPairRow 374 1026 4108 2026 164 i)=49730340512 := by
  decide +kernel

private theorem pair_quote_prefix3 :
    (∑ i∈Finset.Ico 0 8,shortPairRow 374 1026 4108 2026 164 i)=296056695790 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1026 4108 2026 164) (by decide : 0 ≤ 6)
      (by decide : 6 ≤ 8),pair_quote_prefix2,pair_quote_chunk3]

private theorem pair_quote_chunk4 :
    (∑ i∈Finset.Ico 8 10,shortPairRow 374 1026 4108 2026 164 i)=32708210943 := by
  decide +kernel

private theorem pair_quote_prefix4 :
    (∑ i∈Finset.Ico 0 10,shortPairRow 374 1026 4108 2026 164 i)=328764906733 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1026 4108 2026 164) (by decide : 0 ≤ 8)
      (by decide : 8 ≤ 10),pair_quote_prefix3,pair_quote_chunk4]

private theorem pair_quote_chunk5 :
    (∑ i∈Finset.Ico 10 12,shortPairRow 374 1026 4108 2026 164 i)=19631423568 := by
  decide +kernel

private theorem pair_quote_prefix5 :
    (∑ i∈Finset.Ico 0 12,shortPairRow 374 1026 4108 2026 164 i)=348396330301 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1026 4108 2026 164) (by decide : 0 ≤ 10)
      (by decide : 10 ≤ 12),pair_quote_prefix4,pair_quote_chunk5]

private theorem pair_quote_chunk6 :
    (∑ i∈Finset.Ico 12 14,shortPairRow 374 1026 4108 2026 164 i)=10115645161 := by
  decide +kernel

private theorem pair_quote_prefix6 :
    (∑ i∈Finset.Ico 0 14,shortPairRow 374 1026 4108 2026 164 i)=358511975462 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1026 4108 2026 164) (by decide : 0 ≤ 12)
      (by decide : 12 ≤ 14),pair_quote_prefix5,pair_quote_chunk6]

private theorem pair_quote_chunk7 :
    (∑ i∈Finset.Ico 14 16,shortPairRow 374 1026 4108 2026 164 i)=3859822687 := by
  decide +kernel

private theorem pair_quote_prefix7 :
    (∑ i∈Finset.Ico 0 16,shortPairRow 374 1026 4108 2026 164 i)=362371798149 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1026 4108 2026 164) (by decide : 0 ≤ 14)
      (by decide : 14 ≤ 16),pair_quote_prefix6,pair_quote_chunk7]

private theorem pair_quote_chunk8 :
    (∑ i∈Finset.Ico 16 18,shortPairRow 374 1026 4108 2026 164 i)=636531158 := by
  decide +kernel

private theorem pair_quote_prefix8 :
    (∑ i∈Finset.Ico 0 18,shortPairRow 374 1026 4108 2026 164 i)=363008329307 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1026 4108 2026 164) (by decide : 0 ≤ 16)
      (by decide : 16 ≤ 18),pair_quote_prefix7,pair_quote_chunk8]

private theorem pair_quote_chunk9 :
    (∑ i∈Finset.Ico 18 20,shortPairRow 374 1026 4108 2026 164 i)=0 := by
  decide +kernel

private theorem pair_quote_prefix9 :
    (∑ i∈Finset.Ico 0 20,shortPairRow 374 1026 4108 2026 164 i)=363008329307 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1026 4108 2026 164) (by decide : 0 ≤ 18)
      (by decide : 18 ≤ 20),pair_quote_prefix8,pair_quote_chunk9]

private theorem pair_quote_chunk10 :
    (∑ i∈Finset.Ico 20 22,shortPairRow 374 1026 4108 2026 164 i)=0 := by
  decide +kernel

private theorem pair_quote_prefix10 :
    (∑ i∈Finset.Ico 0 22,shortPairRow 374 1026 4108 2026 164 i)=363008329307 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1026 4108 2026 164) (by decide : 0 ≤ 20)
      (by decide : 20 ≤ 22),pair_quote_prefix9,pair_quote_chunk10]

private theorem pair_quote :
    363008329307 ≤ ∑ i∈range 22,shortPairRow 374 1026 4108 2026 164 i := by
  rw [←Nat.Ico_zero_eq_range]
  exact pair_quote_prefix10.ge

theorem refund_read {n A J : ℕ} (large : 2^48≤n) (left : 1≤A)
    (height : (2:ℕ)^4104≤((n+1)^2-1)^4) (score : 4108≤J) :
    (363008329307:ℝ)*2026*halfTableVolume n 374≤(scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 2026 m := by
  apply shortPair_refund_read (h:=1026) (J₀:=4108) (rows:=22) (cols:=164)
    large left (by decide) (by decide) (by decide) score (by decide) height (by decide) (by decide) _ pair_quote
  intro i hi j hj _
  unfold QuarterRectangle.address gridBox endScore offset
  dsimp only
  omega

#print axioms refund_read

end OppermannP2.D9Terminal.H1026Wide
