import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H646

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2584 (i : ℕ) : ℕ := #[182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 14, 10, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2584 (i : ℕ) : ℕ := rowCredit 2584 2585 1260 (min 735 (prefix2584 i)) i

private theorem chunk2584_0 : ((List.range' 0 4).map selected2584).sum=13410264164 := by
  decide +kernel

private theorem paid2584_4 : (∑ i∈Ico 0 4,selected2584 i)=13410264164 :=
  @append_credit selected2584 0 0 4 0 13410264164 (by decide) (by simp only [Ico_self,sum_empty]) chunk2584_0

private theorem chunk2584_4 : ((List.range' 4 4).map selected2584).sum=10966682090 := by
  decide +kernel

private theorem paid2584_8 : (∑ i∈Ico 0 8,selected2584 i)=24376946254 :=
  @append_credit selected2584 0 4 4 13410264164 10966682090 (by decide) paid2584_4 chunk2584_4

private theorem chunk2584_8 : ((List.range' 8 4).map selected2584).sum=8793011970 := by
  decide +kernel

private theorem paid2584_12 : (∑ i∈Ico 0 12,selected2584 i)=33169958224 :=
  @append_credit selected2584 0 8 4 24376946254 8793011970 (by decide) paid2584_8 chunk2584_8

private theorem chunk2584_12 : ((List.range' 12 4).map selected2584).sum=6878880553 := by
  decide +kernel

private theorem paid2584_16 : (∑ i∈Ico 0 16,selected2584 i)=40048838777 :=
  @append_credit selected2584 0 12 4 33169958224 6878880553 (by decide) paid2584_12 chunk2584_12

private theorem chunk2584_16 : ((List.range' 16 4).map selected2584).sum=5215612946 := by
  decide +kernel

private theorem paid2584_20 : (∑ i∈Ico 0 20,selected2584 i)=45264451723 :=
  @append_credit selected2584 0 16 4 40048838777 5215612946 (by decide) paid2584_16 chunk2584_16

private theorem chunk2584_20 : ((List.range' 20 4).map selected2584).sum=3795047897 := by
  decide +kernel

private theorem paid2584_24 : (∑ i∈Ico 0 24,selected2584 i)=49059499620 :=
  @append_credit selected2584 0 20 4 45264451723 3795047897 (by decide) paid2584_20 chunk2584_20

private theorem chunk2584_24 : ((List.range' 24 4).map selected2584).sum=2609597321 := by
  decide +kernel

private theorem paid2584_28 : (∑ i∈Ico 0 28,selected2584 i)=51669096941 :=
  @append_credit selected2584 0 24 4 49059499620 2609597321 (by decide) paid2584_24 chunk2584_24

private theorem chunk2584_28 : ((List.range' 28 4).map selected2584).sum=1652860590 := by
  decide +kernel

private theorem paid2584_32 : (∑ i∈Ico 0 32,selected2584 i)=53321957531 :=
  @append_credit selected2584 0 28 4 51669096941 1652860590 (by decide) paid2584_28 chunk2584_28

private theorem chunk2584_32 : ((List.range' 32 4).map selected2584).sum=919050464 := by
  decide +kernel

private theorem paid2584_36 : (∑ i∈Ico 0 36,selected2584 i)=54241007995 :=
  @append_credit selected2584 0 32 4 53321957531 919050464 (by decide) paid2584_32 chunk2584_32

private theorem chunk2584_36 : ((List.range' 36 4).map selected2584).sum=403098502 := by
  decide +kernel

private theorem paid2584_40 : (∑ i∈Ico 0 40,selected2584 i)=54644106497 :=
  @append_credit selected2584 0 36 4 54241007995 403098502 (by decide) paid2584_36 chunk2584_36

private theorem chunk2584_40 : ((List.range' 40 4).map selected2584).sum=100750810 := by
  decide +kernel

private theorem paid2584_44 : (∑ i∈Ico 0 44,selected2584 i)=54744857307 :=
  @append_credit selected2584 0 40 4 54644106497 100750810 (by decide) paid2584_40 chunk2584_40

private theorem chunk2584_44 : ((List.range' 44 4).map selected2584).sum=2757109 := by
  decide +kernel

private theorem paid2584_48 : (∑ i∈Ico 0 48,selected2584 i)=54747614416 :=
  @append_credit selected2584 0 44 4 54744857307 2757109 (by decide) paid2584_44 chunk2584_44

private theorem chunk2584_48 : ((List.range' 48 4).map selected2584).sum=0 := by
  decide +kernel

private theorem paid2584_52 : (∑ i∈Ico 0 52,selected2584 i)=54747614416 :=
  @append_credit selected2584 0 48 4 54747614416 0 (by decide) paid2584_48 chunk2584_48

private theorem chunk2584_52 : ((List.range' 52 4).map selected2584).sum=0 := by
  decide +kernel

private theorem paid2584_56 : (∑ i∈Ico 0 56,selected2584 i)=54747614416 :=
  @append_credit selected2584 0 52 4 54747614416 0 (by decide) paid2584_52 chunk2584_52

private theorem chunk2584_56 : ((List.range' 56 4).map selected2584).sum=0 := by
  decide +kernel

private theorem paid2584_60 : (∑ i∈Ico 0 60,selected2584 i)=54747614416 :=
  @append_credit selected2584 0 56 4 54747614416 0 (by decide) paid2584_56 chunk2584_56

private theorem chunk2584_60 : ((List.range' 60 4).map selected2584).sum=0 := by
  decide +kernel

private theorem paid2584_64 : (∑ i∈Ico 0 64,selected2584 i)=54747614416 :=
  @append_credit selected2584 0 60 4 54747614416 0 (by decide) paid2584_60 chunk2584_60

private theorem chunk2584_64 : ((List.range' 64 4).map selected2584).sum=0 := by
  decide +kernel

private theorem paid2584_68 : (∑ i∈Ico 0 68,selected2584 i)=54747614416 :=
  @append_credit selected2584 0 64 4 54747614416 0 (by decide) paid2584_64 chunk2584_64

private theorem chunk2584_68 : ((List.range' 68 4).map selected2584).sum=0 := by
  decide +kernel

private theorem paid2584_72 : (∑ i∈Ico 0 72,selected2584 i)=54747614416 :=
  @append_credit selected2584 0 68 4 54747614416 0 (by decide) paid2584_68 chunk2584_68

private theorem chunk2584_72 : ((List.range' 72 4).map selected2584).sum=0 := by
  decide +kernel

private theorem paid2584_76 : (∑ i∈Ico 0 76,selected2584 i)=54747614416 :=
  @append_credit selected2584 0 72 4 54747614416 0 (by decide) paid2584_72 chunk2584_72

private theorem chunk2584_76 : ((List.range' 76 4).map selected2584).sum=0 := by
  decide +kernel

private theorem paid2584_80 : (∑ i∈Ico 0 80,selected2584 i)=54747614416 :=
  @append_credit selected2584 0 76 4 54747614416 0 (by decide) paid2584_76 chunk2584_76

private theorem chunk2584_80 : ((List.range' 80 4).map selected2584).sum=0 := by
  decide +kernel

private theorem paid2584_84 : (∑ i∈Ico 0 84,selected2584 i)=54747614416 :=
  @append_credit selected2584 0 80 4 54747614416 0 (by decide) paid2584_80 chunk2584_80

private theorem chunk2584_84 : ((List.range' 84 4).map selected2584).sum=0 := by
  decide +kernel

private theorem paid2584_88 : (∑ i∈Ico 0 88,selected2584 i)=54747614416 :=
  @append_credit selected2584 0 84 4 54747614416 0 (by decide) paid2584_84 chunk2584_84

private theorem chunk2584_88 : ((List.range' 88 4).map selected2584).sum=0 := by
  decide +kernel

private theorem paid2584_92 : (∑ i∈Ico 0 92,selected2584 i)=54747614416 :=
  @append_credit selected2584 0 88 4 54747614416 0 (by decide) paid2584_88 chunk2584_88

private theorem chunk2584_92 : ((List.range' 92 4).map selected2584).sum=0 := by
  decide +kernel

private theorem paid2584_96 : (∑ i∈Ico 0 96,selected2584 i)=54747614416 :=
  @append_credit selected2584 0 92 4 54747614416 0 (by decide) paid2584_92 chunk2584_92

private theorem chunk2584_96 : ((List.range' 96 4).map selected2584).sum=0 := by
  decide +kernel

private theorem paid2584_100 : (∑ i∈Ico 0 100,selected2584 i)=54747614416 :=
  @append_credit selected2584 0 96 4 54747614416 0 (by decide) paid2584_96 chunk2584_96

private theorem chunk2584_100 : ((List.range' 100 2).map selected2584).sum=0 := by
  decide +kernel

private theorem paid2584_102 : (∑ i∈Ico 0 102,selected2584 i)=54747614416 :=
  @append_credit selected2584 0 100 2 54747614416 0 (by decide) paid2584_100 chunk2584_100

theorem refund2584 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2584≤((n+1)^2-1)^4) (higher : 2585≤J) :
    (54747614416:ℝ)*1260*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1260 m :=
  @refund_from_read n A 2584 2585 J 1260 735 54747614416 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2584 2585 1260 735 prefix2584
      change (∑ i∈Ico 0 102,selected2584 i) ≤ _ at bound
      rwa [paid2584_102] at bound)

#print axioms refund2584

private def prefix2586 (i : ℕ) : ℕ := #[183, 179, 175, 171, 167, 163, 159, 155, 151, 147, 143, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2586 (i : ℕ) : ℕ := rowCredit 2586 2587 1260 (min 736 (prefix2586 i)) i

private theorem chunk2586_0 : ((List.range' 0 4).map selected2586).sum=13559096631 := by
  decide +kernel

private theorem paid2586_4 : (∑ i∈Ico 0 4,selected2586 i)=13559096631 :=
  @append_credit selected2586 0 0 4 0 13559096631 (by decide) (by simp only [Ico_self,sum_empty]) chunk2586_0

private theorem chunk2586_4 : ((List.range' 4 4).map selected2586).sum=11100836127 := by
  decide +kernel

private theorem paid2586_8 : (∑ i∈Ico 0 8,selected2586 i)=24659932758 :=
  @append_credit selected2586 0 4 4 13559096631 11100836127 (by decide) paid2586_4 chunk2586_4

private theorem chunk2586_8 : ((List.range' 8 4).map selected2586).sum=8912808645 := by
  decide +kernel

private theorem paid2586_12 : (∑ i∈Ico 0 12,selected2586 i)=33572741403 :=
  @append_credit selected2586 0 8 4 24659932758 8912808645 (by decide) paid2586_8 chunk2586_8

private theorem chunk2586_12 : ((List.range' 12 4).map selected2586).sum=6984603290 := by
  decide +kernel

private theorem paid2586_16 : (∑ i∈Ico 0 16,selected2586 i)=40557344693 :=
  @append_credit selected2586 0 12 4 33572741403 6984603290 (by decide) paid2586_12 chunk2586_12

private theorem chunk2586_16 : ((List.range' 16 4).map selected2586).sum=5307518245 := by
  decide +kernel

private theorem paid2586_20 : (∑ i∈Ico 0 20,selected2586 i)=45864862938 :=
  @append_credit selected2586 0 16 4 40557344693 5307518245 (by decide) paid2586_16 chunk2586_16

private theorem chunk2586_20 : ((List.range' 20 4).map selected2586).sum=3873362087 := by
  decide +kernel

private theorem paid2586_24 : (∑ i∈Ico 0 24,selected2586 i)=49738225025 :=
  @append_credit selected2586 0 20 4 45864862938 3873362087 (by decide) paid2586_20 chunk2586_20

private theorem chunk2586_24 : ((List.range' 24 4).map selected2586).sum=2674510677 := by
  decide +kernel

private theorem paid2586_28 : (∑ i∈Ico 0 28,selected2586 i)=52412735702 :=
  @append_credit selected2586 0 24 4 49738225025 2674510677 (by decide) paid2586_24 chunk2586_24

private theorem chunk2586_28 : ((List.range' 28 4).map selected2586).sum=1704534288 := by
  decide +kernel

private theorem paid2586_32 : (∑ i∈Ico 0 32,selected2586 i)=54117269990 :=
  @append_credit selected2586 0 28 4 52412735702 1704534288 (by decide) paid2586_28 chunk2586_28

private theorem chunk2586_32 : ((List.range' 32 4).map selected2586).sum=957613813 := by
  decide +kernel

private theorem paid2586_36 : (∑ i∈Ico 0 36,selected2586 i)=55074883803 :=
  @append_credit selected2586 0 32 4 54117269990 957613813 (by decide) paid2586_32 chunk2586_32

private theorem chunk2586_36 : ((List.range' 36 4).map selected2586).sum=428645984 := by
  decide +kernel

private theorem paid2586_40 : (∑ i∈Ico 0 40,selected2586 i)=55503529787 :=
  @append_credit selected2586 0 36 4 55074883803 428645984 (by decide) paid2586_36 chunk2586_36

private theorem chunk2586_40 : ((List.range' 40 4).map selected2586).sum=113343493 := by
  decide +kernel

private theorem paid2586_44 : (∑ i∈Ico 0 44,selected2586 i)=55616873280 :=
  @append_credit selected2586 0 40 4 55503529787 113343493 (by decide) paid2586_40 chunk2586_40

private theorem chunk2586_44 : ((List.range' 44 4).map selected2586).sum=4204977 := by
  decide +kernel

private theorem paid2586_48 : (∑ i∈Ico 0 48,selected2586 i)=55621078257 :=
  @append_credit selected2586 0 44 4 55616873280 4204977 (by decide) paid2586_44 chunk2586_44

private theorem chunk2586_48 : ((List.range' 48 4).map selected2586).sum=0 := by
  decide +kernel

private theorem paid2586_52 : (∑ i∈Ico 0 52,selected2586 i)=55621078257 :=
  @append_credit selected2586 0 48 4 55621078257 0 (by decide) paid2586_48 chunk2586_48

private theorem chunk2586_52 : ((List.range' 52 4).map selected2586).sum=0 := by
  decide +kernel

private theorem paid2586_56 : (∑ i∈Ico 0 56,selected2586 i)=55621078257 :=
  @append_credit selected2586 0 52 4 55621078257 0 (by decide) paid2586_52 chunk2586_52

private theorem chunk2586_56 : ((List.range' 56 4).map selected2586).sum=0 := by
  decide +kernel

private theorem paid2586_60 : (∑ i∈Ico 0 60,selected2586 i)=55621078257 :=
  @append_credit selected2586 0 56 4 55621078257 0 (by decide) paid2586_56 chunk2586_56

private theorem chunk2586_60 : ((List.range' 60 4).map selected2586).sum=0 := by
  decide +kernel

private theorem paid2586_64 : (∑ i∈Ico 0 64,selected2586 i)=55621078257 :=
  @append_credit selected2586 0 60 4 55621078257 0 (by decide) paid2586_60 chunk2586_60

private theorem chunk2586_64 : ((List.range' 64 4).map selected2586).sum=0 := by
  decide +kernel

private theorem paid2586_68 : (∑ i∈Ico 0 68,selected2586 i)=55621078257 :=
  @append_credit selected2586 0 64 4 55621078257 0 (by decide) paid2586_64 chunk2586_64

private theorem chunk2586_68 : ((List.range' 68 4).map selected2586).sum=0 := by
  decide +kernel

private theorem paid2586_72 : (∑ i∈Ico 0 72,selected2586 i)=55621078257 :=
  @append_credit selected2586 0 68 4 55621078257 0 (by decide) paid2586_68 chunk2586_68

private theorem chunk2586_72 : ((List.range' 72 4).map selected2586).sum=0 := by
  decide +kernel

private theorem paid2586_76 : (∑ i∈Ico 0 76,selected2586 i)=55621078257 :=
  @append_credit selected2586 0 72 4 55621078257 0 (by decide) paid2586_72 chunk2586_72

private theorem chunk2586_76 : ((List.range' 76 4).map selected2586).sum=0 := by
  decide +kernel

private theorem paid2586_80 : (∑ i∈Ico 0 80,selected2586 i)=55621078257 :=
  @append_credit selected2586 0 76 4 55621078257 0 (by decide) paid2586_76 chunk2586_76

private theorem chunk2586_80 : ((List.range' 80 4).map selected2586).sum=0 := by
  decide +kernel

private theorem paid2586_84 : (∑ i∈Ico 0 84,selected2586 i)=55621078257 :=
  @append_credit selected2586 0 80 4 55621078257 0 (by decide) paid2586_80 chunk2586_80

private theorem chunk2586_84 : ((List.range' 84 4).map selected2586).sum=0 := by
  decide +kernel

private theorem paid2586_88 : (∑ i∈Ico 0 88,selected2586 i)=55621078257 :=
  @append_credit selected2586 0 84 4 55621078257 0 (by decide) paid2586_84 chunk2586_84

private theorem chunk2586_88 : ((List.range' 88 4).map selected2586).sum=0 := by
  decide +kernel

private theorem paid2586_92 : (∑ i∈Ico 0 92,selected2586 i)=55621078257 :=
  @append_credit selected2586 0 88 4 55621078257 0 (by decide) paid2586_88 chunk2586_88

private theorem chunk2586_92 : ((List.range' 92 4).map selected2586).sum=0 := by
  decide +kernel

private theorem paid2586_96 : (∑ i∈Ico 0 96,selected2586 i)=55621078257 :=
  @append_credit selected2586 0 92 4 55621078257 0 (by decide) paid2586_92 chunk2586_92

private theorem chunk2586_96 : ((List.range' 96 4).map selected2586).sum=0 := by
  decide +kernel

private theorem paid2586_100 : (∑ i∈Ico 0 100,selected2586 i)=55621078257 :=
  @append_credit selected2586 0 96 4 55621078257 0 (by decide) paid2586_96 chunk2586_96

private theorem chunk2586_100 : ((List.range' 100 2).map selected2586).sum=0 := by
  decide +kernel

private theorem paid2586_102 : (∑ i∈Ico 0 102,selected2586 i)=55621078257 :=
  @append_credit selected2586 0 100 2 55621078257 0 (by decide) paid2586_100 chunk2586_100

theorem refund2586 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2586≤((n+1)^2-1)^4) (higher : 2587≤J) :
    (55621078257:ℝ)*1260*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1260 m :=
  @refund_from_read n A 2586 2587 J 1260 736 55621078257 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2586 2587 1260 736 prefix2586
      change (∑ i∈Ico 0 102,selected2586 i) ≤ _ at bound
      rwa [paid2586_102] at bound)

#print axioms refund2586

end OppermannP2.D9Terminal.H646
