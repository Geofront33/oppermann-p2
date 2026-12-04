import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H653

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2615 (i : ℕ) : ℕ := #[197, 193, 189, 185, 181, 177, 173, 169, 165, 161, 157, 153, 149, 145, 141, 137, 133, 129, 125, 121, 117, 113, 109, 105, 101, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2615 (i : ℕ) : ℕ := rowCredit 2615 2616 1278 (min 750 (prefix2615 i)) i

private theorem chunk2615_0 : ((List.range' 0 4).map selected2615).sum=15133822706 := by
  decide +kernel

private theorem paid2615_4 : (∑ i∈Ico 0 4,selected2615 i)=15133822706 :=
  @append_credit selected2615 0 0 4 0 15133822706 (by decide) (by simp only [Ico_self,sum_empty]) chunk2615_0

private theorem chunk2615_4 : ((List.range' 4 4).map selected2615).sum=12568579419 := by
  decide +kernel

private theorem paid2615_8 : (∑ i∈Ico 0 8,selected2615 i)=27702402125 :=
  @append_credit selected2615 0 4 4 15133822706 12568579419 (by decide) paid2615_4 chunk2615_4

private theorem chunk2615_8 : ((List.range' 8 4).map selected2615).sum=10268256126 := by
  decide +kernel

private theorem paid2615_12 : (∑ i∈Ico 0 12,selected2615 i)=37970658251 :=
  @append_credit selected2615 0 8 4 27702402125 10268256126 (by decide) paid2615_8 chunk2615_8

private theorem chunk2615_12 : ((List.range' 12 4).map selected2615).sum=8222262362 := by
  decide +kernel

private theorem paid2615_16 : (∑ i∈Ico 0 16,selected2615 i)=46192920613 :=
  @append_credit selected2615 0 12 4 37970658251 8222262362 (by decide) paid2615_12 chunk2615_12

private theorem chunk2615_16 : ((List.range' 16 4).map selected2615).sum=6421805903 := by
  decide +kernel

private theorem paid2615_20 : (∑ i∈Ico 0 20,selected2615 i)=52614726516 :=
  @append_credit selected2615 0 16 4 46192920613 6421805903 (by decide) paid2615_16 chunk2615_16

private theorem chunk2615_20 : ((List.range' 20 4).map selected2615).sum=4858544417 := by
  decide +kernel

private theorem paid2615_24 : (∑ i∈Ico 0 24,selected2615 i)=57473270933 :=
  @append_credit selected2615 0 20 4 52614726516 4858544417 (by decide) paid2615_20 chunk2615_20

private theorem chunk2615_24 : ((List.range' 24 4).map selected2615).sum=3524599165 := by
  decide +kernel

private theorem paid2615_28 : (∑ i∈Ico 0 28,selected2615 i)=60997870098 :=
  @append_credit selected2615 0 24 4 57473270933 3524599165 (by decide) paid2615_24 chunk2615_24

private theorem chunk2615_28 : ((List.range' 28 4).map selected2615).sum=2413343548 := by
  decide +kernel

private theorem paid2615_32 : (∑ i∈Ico 0 32,selected2615 i)=63411213646 :=
  @append_credit selected2615 0 28 4 60997870098 2413343548 (by decide) paid2615_28 chunk2615_28

private theorem chunk2615_32 : ((List.range' 32 4).map selected2615).sum=1518702682 := by
  decide +kernel

private theorem paid2615_36 : (∑ i∈Ico 0 36,selected2615 i)=64929916328 :=
  @append_credit selected2615 0 32 4 63411213646 1518702682 (by decide) paid2615_32 chunk2615_32

private theorem chunk2615_36 : ((List.range' 36 4).map selected2615).sum=835250332 := by
  decide +kernel

private theorem paid2615_40 : (∑ i∈Ico 0 40,selected2615 i)=65765166660 :=
  @append_credit selected2615 0 36 4 64929916328 835250332 (by decide) paid2615_36 chunk2615_36

private theorem chunk2615_40 : ((List.range' 40 4).map selected2615).sum=358367887 := by
  decide +kernel

private theorem paid2615_44 : (∑ i∈Ico 0 44,selected2615 i)=66123534547 :=
  @append_credit selected2615 0 40 4 65765166660 358367887 (by decide) paid2615_40 chunk2615_40

private theorem chunk2615_44 : ((List.range' 44 4).map selected2615).sum=84098947 := by
  decide +kernel

private theorem paid2615_48 : (∑ i∈Ico 0 48,selected2615 i)=66207633494 :=
  @append_credit selected2615 0 44 4 66123534547 84098947 (by decide) paid2615_44 chunk2615_44

private theorem chunk2615_48 : ((List.range' 48 4).map selected2615).sum=1596032 := by
  decide +kernel

private theorem paid2615_52 : (∑ i∈Ico 0 52,selected2615 i)=66209229526 :=
  @append_credit selected2615 0 48 4 66207633494 1596032 (by decide) paid2615_48 chunk2615_48

private theorem chunk2615_52 : ((List.range' 52 4).map selected2615).sum=0 := by
  decide +kernel

private theorem paid2615_56 : (∑ i∈Ico 0 56,selected2615 i)=66209229526 :=
  @append_credit selected2615 0 52 4 66209229526 0 (by decide) paid2615_52 chunk2615_52

private theorem chunk2615_56 : ((List.range' 56 4).map selected2615).sum=0 := by
  decide +kernel

private theorem paid2615_60 : (∑ i∈Ico 0 60,selected2615 i)=66209229526 :=
  @append_credit selected2615 0 56 4 66209229526 0 (by decide) paid2615_56 chunk2615_56

private theorem chunk2615_60 : ((List.range' 60 4).map selected2615).sum=0 := by
  decide +kernel

private theorem paid2615_64 : (∑ i∈Ico 0 64,selected2615 i)=66209229526 :=
  @append_credit selected2615 0 60 4 66209229526 0 (by decide) paid2615_60 chunk2615_60

private theorem chunk2615_64 : ((List.range' 64 4).map selected2615).sum=0 := by
  decide +kernel

private theorem paid2615_68 : (∑ i∈Ico 0 68,selected2615 i)=66209229526 :=
  @append_credit selected2615 0 64 4 66209229526 0 (by decide) paid2615_64 chunk2615_64

private theorem chunk2615_68 : ((List.range' 68 4).map selected2615).sum=0 := by
  decide +kernel

private theorem paid2615_72 : (∑ i∈Ico 0 72,selected2615 i)=66209229526 :=
  @append_credit selected2615 0 68 4 66209229526 0 (by decide) paid2615_68 chunk2615_68

private theorem chunk2615_72 : ((List.range' 72 4).map selected2615).sum=0 := by
  decide +kernel

private theorem paid2615_76 : (∑ i∈Ico 0 76,selected2615 i)=66209229526 :=
  @append_credit selected2615 0 72 4 66209229526 0 (by decide) paid2615_72 chunk2615_72

private theorem chunk2615_76 : ((List.range' 76 4).map selected2615).sum=0 := by
  decide +kernel

private theorem paid2615_80 : (∑ i∈Ico 0 80,selected2615 i)=66209229526 :=
  @append_credit selected2615 0 76 4 66209229526 0 (by decide) paid2615_76 chunk2615_76

private theorem chunk2615_80 : ((List.range' 80 4).map selected2615).sum=0 := by
  decide +kernel

private theorem paid2615_84 : (∑ i∈Ico 0 84,selected2615 i)=66209229526 :=
  @append_credit selected2615 0 80 4 66209229526 0 (by decide) paid2615_80 chunk2615_80

private theorem chunk2615_84 : ((List.range' 84 4).map selected2615).sum=0 := by
  decide +kernel

private theorem paid2615_88 : (∑ i∈Ico 0 88,selected2615 i)=66209229526 :=
  @append_credit selected2615 0 84 4 66209229526 0 (by decide) paid2615_84 chunk2615_84

private theorem chunk2615_88 : ((List.range' 88 4).map selected2615).sum=0 := by
  decide +kernel

private theorem paid2615_92 : (∑ i∈Ico 0 92,selected2615 i)=66209229526 :=
  @append_credit selected2615 0 88 4 66209229526 0 (by decide) paid2615_88 chunk2615_88

private theorem chunk2615_92 : ((List.range' 92 4).map selected2615).sum=0 := by
  decide +kernel

private theorem paid2615_96 : (∑ i∈Ico 0 96,selected2615 i)=66209229526 :=
  @append_credit selected2615 0 92 4 66209229526 0 (by decide) paid2615_92 chunk2615_92

private theorem chunk2615_96 : ((List.range' 96 4).map selected2615).sum=0 := by
  decide +kernel

private theorem paid2615_100 : (∑ i∈Ico 0 100,selected2615 i)=66209229526 :=
  @append_credit selected2615 0 96 4 66209229526 0 (by decide) paid2615_96 chunk2615_96

private theorem chunk2615_100 : ((List.range' 100 2).map selected2615).sum=0 := by
  decide +kernel

private theorem paid2615_102 : (∑ i∈Ico 0 102,selected2615 i)=66209229526 :=
  @append_credit selected2615 0 100 2 66209229526 0 (by decide) paid2615_100 chunk2615_100

theorem refund2615 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2615≤((n+1)^2-1)^4) (higher : 2616≤J) :
    (66209229526:ℝ)*1278*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1278 m :=
  @refund_from_read n A 2615 2616 J 1278 750 66209229526 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2615 2616 1278 750 prefix2615
      change (∑ i∈Ico 0 102,selected2615 i) ≤ _ at bound
      rwa [paid2615_102] at bound)

#print axioms refund2615

private def prefix2623 (i : ℕ) : ℕ := #[201, 197, 193, 189, 185, 181, 177, 173, 169, 165, 161, 157, 153, 149, 145, 141, 137, 133, 129, 125, 121, 117, 113, 109, 105, 101, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2623 (i : ℕ) : ℕ := rowCredit 2623 2624 1278 (min 754 (prefix2623 i)) i

private theorem chunk2623_0 : ((List.range' 0 4).map selected2623).sum=15756740625 := by
  decide +kernel

private theorem paid2623_4 : (∑ i∈Ico 0 4,selected2623 i)=15756740625 :=
  @append_credit selected2623 0 0 4 0 15756740625 (by decide) (by simp only [Ico_self,sum_empty]) chunk2623_0

private theorem chunk2623_4 : ((List.range' 4 4).map selected2623).sum=13134579403 := by
  decide +kernel

private theorem paid2623_8 : (∑ i∈Ico 0 8,selected2623 i)=28891320028 :=
  @append_credit selected2623 0 4 4 15756740625 13134579403 (by decide) paid2623_4 chunk2623_4

private theorem chunk2623_8 : ((List.range' 8 4).map selected2623).sum=10778654875 := by
  decide +kernel

private theorem paid2623_12 : (∑ i∈Ico 0 12,selected2623 i)=39669974903 :=
  @append_credit selected2623 0 8 4 28891320028 10778654875 (by decide) paid2623_8 chunk2623_8

private theorem chunk2623_12 : ((List.range' 12 4).map selected2623).sum=8678232248 := by
  decide +kernel

private theorem paid2623_16 : (∑ i∈Ico 0 16,selected2623 i)=48348207151 :=
  @append_credit selected2623 0 12 4 39669974903 8678232248 (by decide) paid2623_12 chunk2623_12

private theorem chunk2623_16 : ((List.range' 16 4).map selected2623).sum=6824420621 := by
  decide +kernel

private theorem paid2623_20 : (∑ i∈Ico 0 20,selected2623 i)=55172627772 :=
  @append_credit selected2623 0 16 4 48348207151 6824420621 (by decide) paid2623_16 chunk2623_16

private theorem chunk2623_20 : ((List.range' 20 4).map selected2623).sum=5208766676 := by
  decide +kernel

private theorem paid2623_24 : (∑ i∈Ico 0 24,selected2623 i)=60381394448 :=
  @append_credit selected2623 0 20 4 55172627772 5208766676 (by decide) paid2623_20 chunk2623_20

private theorem chunk2623_24 : ((List.range' 24 4).map selected2623).sum=3823255016 := by
  decide +kernel

private theorem paid2623_28 : (∑ i∈Ico 0 28,selected2623 i)=64204649464 :=
  @append_credit selected2623 0 24 4 60381394448 3823255016 (by decide) paid2623_24 chunk2623_24

private theorem chunk2623_28 : ((List.range' 28 4).map selected2623).sum=2661153953 := by
  decide +kernel

private theorem paid2623_32 : (∑ i∈Ico 0 32,selected2623 i)=66865803417 :=
  @append_credit selected2623 0 28 4 64204649464 2661153953 (by decide) paid2623_28 chunk2623_28

private theorem chunk2623_32 : ((List.range' 32 4).map selected2623).sum=1716273199 := by
  decide +kernel

private theorem paid2623_36 : (∑ i∈Ico 0 36,selected2623 i)=68582076616 :=
  @append_credit selected2623 0 32 4 66865803417 1716273199 (by decide) paid2623_32 chunk2623_32

private theorem chunk2623_36 : ((List.range' 36 4).map selected2623).sum=983058526 := by
  decide +kernel

private theorem paid2623_40 : (∑ i∈Ico 0 40,selected2623 i)=69565135142 :=
  @append_credit selected2623 0 36 4 68582076616 983058526 (by decide) paid2623_36 chunk2623_36

private theorem chunk2623_40 : ((List.range' 40 4).map selected2623).sum=456771228 := by
  decide +kernel

private theorem paid2623_44 : (∑ i∈Ico 0 44,selected2623 i)=70021906370 :=
  @append_credit selected2623 0 40 4 69565135142 456771228 (by decide) paid2623_40 chunk2623_40

private theorem chunk2623_44 : ((List.range' 44 4).map selected2623).sum=133330788 := by
  decide +kernel

private theorem paid2623_48 : (∑ i∈Ico 0 48,selected2623 i)=70155237158 :=
  @append_credit selected2623 0 44 4 70021906370 133330788 (by decide) paid2623_44 chunk2623_44

private theorem chunk2623_48 : ((List.range' 48 4).map selected2623).sum=7814051 := by
  decide +kernel

private theorem paid2623_52 : (∑ i∈Ico 0 52,selected2623 i)=70163051209 :=
  @append_credit selected2623 0 48 4 70155237158 7814051 (by decide) paid2623_48 chunk2623_48

private theorem chunk2623_52 : ((List.range' 52 4).map selected2623).sum=0 := by
  decide +kernel

private theorem paid2623_56 : (∑ i∈Ico 0 56,selected2623 i)=70163051209 :=
  @append_credit selected2623 0 52 4 70163051209 0 (by decide) paid2623_52 chunk2623_52

private theorem chunk2623_56 : ((List.range' 56 4).map selected2623).sum=0 := by
  decide +kernel

private theorem paid2623_60 : (∑ i∈Ico 0 60,selected2623 i)=70163051209 :=
  @append_credit selected2623 0 56 4 70163051209 0 (by decide) paid2623_56 chunk2623_56

private theorem chunk2623_60 : ((List.range' 60 4).map selected2623).sum=0 := by
  decide +kernel

private theorem paid2623_64 : (∑ i∈Ico 0 64,selected2623 i)=70163051209 :=
  @append_credit selected2623 0 60 4 70163051209 0 (by decide) paid2623_60 chunk2623_60

private theorem chunk2623_64 : ((List.range' 64 4).map selected2623).sum=0 := by
  decide +kernel

private theorem paid2623_68 : (∑ i∈Ico 0 68,selected2623 i)=70163051209 :=
  @append_credit selected2623 0 64 4 70163051209 0 (by decide) paid2623_64 chunk2623_64

private theorem chunk2623_68 : ((List.range' 68 4).map selected2623).sum=0 := by
  decide +kernel

private theorem paid2623_72 : (∑ i∈Ico 0 72,selected2623 i)=70163051209 :=
  @append_credit selected2623 0 68 4 70163051209 0 (by decide) paid2623_68 chunk2623_68

private theorem chunk2623_72 : ((List.range' 72 4).map selected2623).sum=0 := by
  decide +kernel

private theorem paid2623_76 : (∑ i∈Ico 0 76,selected2623 i)=70163051209 :=
  @append_credit selected2623 0 72 4 70163051209 0 (by decide) paid2623_72 chunk2623_72

private theorem chunk2623_76 : ((List.range' 76 4).map selected2623).sum=0 := by
  decide +kernel

private theorem paid2623_80 : (∑ i∈Ico 0 80,selected2623 i)=70163051209 :=
  @append_credit selected2623 0 76 4 70163051209 0 (by decide) paid2623_76 chunk2623_76

private theorem chunk2623_80 : ((List.range' 80 4).map selected2623).sum=0 := by
  decide +kernel

private theorem paid2623_84 : (∑ i∈Ico 0 84,selected2623 i)=70163051209 :=
  @append_credit selected2623 0 80 4 70163051209 0 (by decide) paid2623_80 chunk2623_80

private theorem chunk2623_84 : ((List.range' 84 4).map selected2623).sum=0 := by
  decide +kernel

private theorem paid2623_88 : (∑ i∈Ico 0 88,selected2623 i)=70163051209 :=
  @append_credit selected2623 0 84 4 70163051209 0 (by decide) paid2623_84 chunk2623_84

private theorem chunk2623_88 : ((List.range' 88 4).map selected2623).sum=0 := by
  decide +kernel

private theorem paid2623_92 : (∑ i∈Ico 0 92,selected2623 i)=70163051209 :=
  @append_credit selected2623 0 88 4 70163051209 0 (by decide) paid2623_88 chunk2623_88

private theorem chunk2623_92 : ((List.range' 92 4).map selected2623).sum=0 := by
  decide +kernel

private theorem paid2623_96 : (∑ i∈Ico 0 96,selected2623 i)=70163051209 :=
  @append_credit selected2623 0 92 4 70163051209 0 (by decide) paid2623_92 chunk2623_92

private theorem chunk2623_96 : ((List.range' 96 4).map selected2623).sum=0 := by
  decide +kernel

private theorem paid2623_100 : (∑ i∈Ico 0 100,selected2623 i)=70163051209 :=
  @append_credit selected2623 0 96 4 70163051209 0 (by decide) paid2623_96 chunk2623_96

private theorem chunk2623_100 : ((List.range' 100 2).map selected2623).sum=0 := by
  decide +kernel

private theorem paid2623_102 : (∑ i∈Ico 0 102,selected2623 i)=70163051209 :=
  @append_credit selected2623 0 100 2 70163051209 0 (by decide) paid2623_100 chunk2623_100

theorem refund2623 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2623≤((n+1)^2-1)^4) (higher : 2624≤J) :
    (70163051209:ℝ)*1278*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1278 m :=
  @refund_from_read n A 2623 2624 J 1278 754 70163051209 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2623 2624 1278 754 prefix2623
      change (∑ i∈Ico 0 102,selected2623 i) ≤ _ at bound
      rwa [paid2623_102] at bound)

#print axioms refund2623

end OppermannP2.D9Terminal.H653
