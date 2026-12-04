import OppermannP2.Analytic.D9UnitPairsEarly

/-! Sparse unit cofactor refunds for a weighted opening. -/

namespace OppermannP2.D9Terminal.H614Sharp

open Finset SievePointwise FineD9 UnitPairsEarly
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2458 (i : ℕ) : ℕ := #[223, 219, 215, 211, 207, 203, 199, 195, 191, 187, 183, 179, 175, 171, 167, 163, 159, 155, 151, 147, 143, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3][i]?.getD 0
private def selected2458 (i : ℕ) : ℕ := rowCredit 256 2458 2459 1202 (min 223 (prefix2458 i)) i

private theorem chunk2458_0 : ((List.range' 0 4).map selected2458).sum=23186171245 := by
  decide +kernel

private theorem paid2458_4 : (∑ i∈Ico 0 4,selected2458 i)=23186171245 :=
  @UnitPairs282.append_credit selected2458 0 0 4 0 23186171245 (by decide) (by simp only [Ico_self,sum_empty]) chunk2458_0

private theorem chunk2458_4 : ((List.range' 4 4).map selected2458).sum=19647254290 := by
  decide +kernel

private theorem paid2458_8 : (∑ i∈Ico 0 8,selected2458 i)=42833425535 :=
  @UnitPairs282.append_credit selected2458 0 4 4 23186171245 19647254290 (by decide) paid2458_4 chunk2458_4

private theorem chunk2458_8 : ((List.range' 8 4).map selected2458).sum=16446012203 := by
  decide +kernel

private theorem paid2458_12 : (∑ i∈Ico 0 12,selected2458 i)=59279437738 :=
  @UnitPairs282.append_credit selected2458 0 8 4 42833425535 16446012203 (by decide) paid2458_8 chunk2458_8

private theorem chunk2458_12 : ((List.range' 12 4).map selected2458).sum=13568046803 := by
  decide +kernel

private theorem paid2458_16 : (∑ i∈Ico 0 16,selected2458 i)=72847484541 :=
  @UnitPairs282.append_credit selected2458 0 12 4 59279437738 13568046803 (by decide) paid2458_12 chunk2458_12

private theorem chunk2458_16 : ((List.range' 16 4).map selected2458).sum=10998793340 := by
  decide +kernel

private theorem paid2458_20 : (∑ i∈Ico 0 20,selected2458 i)=83846277881 :=
  @UnitPairs282.append_credit selected2458 0 16 4 72847484541 10998793340 (by decide) paid2458_16 chunk2458_16

private theorem chunk2458_20 : ((List.range' 20 4).map selected2458).sum=8725494170 := by
  decide +kernel

private theorem paid2458_24 : (∑ i∈Ico 0 24,selected2458 i)=92571772051 :=
  @UnitPairs282.append_credit selected2458 0 20 4 83846277881 8725494170 (by decide) paid2458_20 chunk2458_20

private theorem chunk2458_24 : ((List.range' 24 4).map selected2458).sum=6737016849 := by
  decide +kernel

private theorem paid2458_28 : (∑ i∈Ico 0 28,selected2458 i)=99308788900 :=
  @UnitPairs282.append_credit selected2458 0 24 4 92571772051 6737016849 (by decide) paid2458_24 chunk2458_24

private theorem chunk2458_28 : ((List.range' 28 4).map selected2458).sum=5022675012 := by
  decide +kernel

private theorem paid2458_32 : (∑ i∈Ico 0 32,selected2458 i)=104331463912 :=
  @UnitPairs282.append_credit selected2458 0 28 4 99308788900 5022675012 (by decide) paid2458_28 chunk2458_28

private theorem chunk2458_32 : ((List.range' 32 4).map selected2458).sum=3573164418 := by
  decide +kernel

private theorem paid2458_36 : (∑ i∈Ico 0 36,selected2458 i)=107904628330 :=
  @UnitPairs282.append_credit selected2458 0 32 4 104331463912 3573164418 (by decide) paid2458_32 chunk2458_32

private theorem chunk2458_36 : ((List.range' 36 4).map selected2458).sum=2380104535 := by
  decide +kernel

private theorem paid2458_40 : (∑ i∈Ico 0 40,selected2458 i)=110284732865 :=
  @UnitPairs282.append_credit selected2458 0 36 4 107904628330 2380104535 (by decide) paid2458_36 chunk2458_36

private theorem chunk2458_40 : ((List.range' 40 4).map selected2458).sum=1436197086 := by
  decide +kernel

private theorem paid2458_44 : (∑ i∈Ico 0 44,selected2458 i)=111720929951 :=
  @UnitPairs282.append_credit selected2458 0 40 4 110284732865 1436197086 (by decide) paid2458_40 chunk2458_40

private theorem chunk2458_44 : ((List.range' 44 4).map selected2458).sum=734880328 := by
  decide +kernel

private theorem paid2458_48 : (∑ i∈Ico 0 48,selected2458 i)=112455810279 :=
  @UnitPairs282.append_credit selected2458 0 44 4 111720929951 734880328 (by decide) paid2458_44 chunk2458_44

private theorem chunk2458_48 : ((List.range' 48 4).map selected2458).sum=270676127 := by
  decide +kernel

private theorem paid2458_52 : (∑ i∈Ico 0 52,selected2458 i)=112726486406 :=
  @UnitPairs282.append_credit selected2458 0 48 4 112455810279 270676127 (by decide) paid2458_48 chunk2458_48

private theorem chunk2458_52 : ((List.range' 52 4).map selected2458).sum=38902020 := by
  decide +kernel

private theorem paid2458_56 : (∑ i∈Ico 0 56,selected2458 i)=112765388426 :=
  @UnitPairs282.append_credit selected2458 0 52 4 112726486406 38902020 (by decide) paid2458_52 chunk2458_52

theorem refund2458 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2458≤((n+1)^2-1)^4) (higher : 2459≤J) :
    (112765388426:ℝ)*1202*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1202 m :=
  @refund_from_read n A 256 2458 2459 J 1202 56 223 112765388426 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2458 2459 1202 56 223 prefix2458
      change (∑ i∈Ico 0 56,selected2458 i) ≤ _ at bound
      rwa [paid2458_56] at bound)

#print axioms refund2458

private def prefix2462 (i : ℕ) : ℕ := #[225, 221, 217, 213, 209, 205, 201, 197, 193, 189, 185, 181, 177, 173, 169, 165, 161, 157, 153, 149, 145, 141, 137, 133, 129, 125, 121, 117, 113, 109, 105, 101, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1][i]?.getD 0
private def selected2462 (i : ℕ) : ℕ := rowCredit 256 2462 2463 1202 (min 225 (prefix2462 i)) i

private theorem chunk2462_0 : ((List.range' 0 4).map selected2462).sum=23603070594 := by
  decide +kernel

private theorem paid2462_4 : (∑ i∈Ico 0 4,selected2462 i)=23603070594 :=
  @UnitPairs282.append_credit selected2462 0 0 4 0 23603070594 (by decide) (by simp only [Ico_self,sum_empty]) chunk2462_0

private theorem chunk2462_4 : ((List.range' 4 4).map selected2462).sum=20029134541 := by
  decide +kernel

private theorem paid2462_8 : (∑ i∈Ico 0 8,selected2462 i)=43632205135 :=
  @UnitPairs282.append_credit selected2462 0 4 4 23603070594 20029134541 (by decide) paid2462_4 chunk2462_4

private theorem chunk2462_8 : ((List.range' 8 4).map selected2462).sum=16793858755 := by
  decide +kernel

private theorem paid2462_12 : (∑ i∈Ico 0 12,selected2462 i)=60426063890 :=
  @UnitPairs282.append_credit selected2462 0 8 4 43632205135 16793858755 (by decide) paid2462_8 chunk2462_8

private theorem chunk2462_12 : ((List.range' 12 4).map selected2462).sum=13882779264 := by
  decide +kernel

private theorem paid2462_16 : (∑ i∈Ico 0 16,selected2462 i)=74308843154 :=
  @UnitPairs282.append_credit selected2462 0 12 4 60426063890 13882779264 (by decide) paid2462_12 chunk2462_12

private theorem chunk2462_16 : ((List.range' 16 4).map selected2462).sum=11281237885 := by
  decide +kernel

private theorem paid2462_20 : (∑ i∈Ico 0 20,selected2462 i)=85590081039 :=
  @UnitPairs282.append_credit selected2462 0 16 4 74308843154 11281237885 (by decide) paid2462_16 chunk2462_16

private theorem chunk2462_20 : ((List.range' 20 4).map selected2462).sum=8976394415 := by
  decide +kernel

private theorem paid2462_24 : (∑ i∈Ico 0 24,selected2462 i)=94566475454 :=
  @UnitPairs282.append_credit selected2462 0 20 4 85590081039 8976394415 (by decide) paid2462_20 chunk2462_20

private theorem chunk2462_24 : ((List.range' 24 4).map selected2462).sum=6957049320 := by
  decide +kernel

private theorem paid2462_28 : (∑ i∈Ico 0 28,selected2462 i)=101523524774 :=
  @UnitPairs282.append_credit selected2462 0 24 4 94566475454 6957049320 (by decide) paid2462_24 chunk2462_24

private theorem chunk2462_28 : ((List.range' 28 4).map selected2462).sum=5212432437 := by
  decide +kernel

private theorem paid2462_32 : (∑ i∈Ico 0 32,selected2462 i)=106735957211 :=
  @UnitPairs282.append_credit selected2462 0 28 4 101523524774 5212432437 (by decide) paid2462_28 chunk2462_28

private theorem chunk2462_32 : ((List.range' 32 4).map selected2462).sum=3733164313 := by
  decide +kernel

private theorem paid2462_36 : (∑ i∈Ico 0 36,selected2462 i)=110469121524 :=
  @UnitPairs282.append_credit selected2462 0 32 4 106735957211 3733164313 (by decide) paid2462_32 chunk2462_32

private theorem chunk2462_36 : ((List.range' 36 4).map selected2462).sum=2510786441 := by
  decide +kernel

private theorem paid2462_40 : (∑ i∈Ico 0 40,selected2462 i)=112979907965 :=
  @UnitPairs282.append_credit selected2462 0 36 4 110469121524 2510786441 (by decide) paid2462_36 chunk2462_36

private theorem chunk2462_40 : ((List.range' 40 4).map selected2462).sum=1537928937 := by
  decide +kernel

private theorem paid2462_44 : (∑ i∈Ico 0 44,selected2462 i)=114517836902 :=
  @UnitPairs282.append_credit selected2462 0 40 4 112979907965 1537928937 (by decide) paid2462_40 chunk2462_40

private theorem chunk2462_44 : ((List.range' 44 4).map selected2462).sum=807945329 := by
  decide +kernel

private theorem paid2462_48 : (∑ i∈Ico 0 48,selected2462 i)=115325782231 :=
  @UnitPairs282.append_credit selected2462 0 44 4 114517836902 807945329 (by decide) paid2462_44 chunk2462_44

private theorem chunk2462_48 : ((List.range' 48 4).map selected2462).sum=315282016 := by
  decide +kernel

private theorem paid2462_52 : (∑ i∈Ico 0 52,selected2462 i)=115641064247 :=
  @UnitPairs282.append_credit selected2462 0 48 4 115325782231 315282016 (by decide) paid2462_48 chunk2462_48

private theorem chunk2462_52 : ((List.range' 52 4).map selected2462).sum=55173787 := by
  decide +kernel

private theorem paid2462_56 : (∑ i∈Ico 0 56,selected2462 i)=115696238034 :=
  @UnitPairs282.append_credit selected2462 0 52 4 115641064247 55173787 (by decide) paid2462_52 chunk2462_52

private theorem chunk2462_56 : ((List.range' 56 1).map selected2462).sum=22068 := by
  decide +kernel

private theorem paid2462_57 : (∑ i∈Ico 0 57,selected2462 i)=115696260102 :=
  @UnitPairs282.append_credit selected2462 0 56 1 115696238034 22068 (by decide) paid2462_56 chunk2462_56

theorem refund2462 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2462≤((n+1)^2-1)^4) (higher : 2463≤J) :
    (115696260102:ℝ)*1202*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1202 m :=
  @refund_from_read n A 256 2462 2463 J 1202 57 225 115696260102 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2462 2463 1202 57 225 prefix2462
      change (∑ i∈Ico 0 57,selected2462 i) ≤ _ at bound
      rwa [paid2462_57] at bound)

#print axioms refund2462

private def prefix2466 (i : ℕ) : ℕ := #[227, 223, 219, 215, 211, 207, 203, 199, 195, 191, 187, 183, 179, 175, 171, 167, 163, 159, 155, 151, 147, 143, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3][i]?.getD 0
private def selected2466 (i : ℕ) : ℕ := rowCredit 256 2466 2467 1202 (min 227 (prefix2466 i)) i

private theorem chunk2466_0 : ((List.range' 0 4).map selected2466).sum=24023190848 := by
  decide +kernel

private theorem paid2466_4 : (∑ i∈Ico 0 4,selected2466 i)=24023190848 :=
  @UnitPairs282.append_credit selected2466 0 0 4 0 24023190848 (by decide) (by simp only [Ico_self,sum_empty]) chunk2466_0

private theorem chunk2466_4 : ((List.range' 4 4).map selected2466).sum=20414246189 := by
  decide +kernel

private theorem paid2466_8 : (∑ i∈Ico 0 8,selected2466 i)=44437437037 :=
  @UnitPairs282.append_credit selected2466 0 4 4 24023190848 20414246189 (by decide) paid2466_4 chunk2466_4

private theorem chunk2466_8 : ((List.range' 8 4).map selected2466).sum=17144947693 := by
  decide +kernel

private theorem paid2466_12 : (∑ i∈Ico 0 12,selected2466 i)=61582384730 :=
  @UnitPairs282.append_credit selected2466 0 8 4 44437437037 17144947693 (by decide) paid2466_8 chunk2466_8

private theorem chunk2466_12 : ((List.range' 12 4).map selected2466).sum=14200766063 := by
  decide +kernel

private theorem paid2466_16 : (∑ i∈Ico 0 16,selected2466 i)=75783150793 :=
  @UnitPairs282.append_credit selected2466 0 12 4 61582384730 14200766063 (by decide) paid2466_12 chunk2466_12

private theorem chunk2466_16 : ((List.range' 16 4).map selected2466).sum=11566949863 := by
  decide +kernel

private theorem paid2466_20 : (∑ i∈Ico 0 20,selected2466 i)=87350100656 :=
  @UnitPairs282.append_credit selected2466 0 16 4 75783150793 11566949863 (by decide) paid2466_16 chunk2466_16

private theorem chunk2466_20 : ((List.range' 20 4).map selected2466).sum=9230576483 := by
  decide +kernel

private theorem paid2466_24 : (∑ i∈Ico 0 24,selected2466 i)=96580677139 :=
  @UnitPairs282.append_credit selected2466 0 20 4 87350100656 9230576483 (by decide) paid2466_20 chunk2466_20

private theorem chunk2466_24 : ((List.range' 24 4).map selected2466).sum=7180379874 := by
  decide +kernel

private theorem paid2466_28 : (∑ i∈Ico 0 28,selected2466 i)=103761057013 :=
  @UnitPairs282.append_credit selected2466 0 24 4 96580677139 7180379874 (by decide) paid2466_24 chunk2466_24

private theorem chunk2466_28 : ((List.range' 28 4).map selected2466).sum=5405506319 := by
  decide +kernel

private theorem paid2466_32 : (∑ i∈Ico 0 32,selected2466 i)=109166563332 :=
  @UnitPairs282.append_credit selected2466 0 28 4 103761057013 5405506319 (by decide) paid2466_28 chunk2466_28

private theorem chunk2466_32 : ((List.range' 32 4).map selected2466).sum=3896501582 := by
  decide +kernel

private theorem paid2466_36 : (∑ i∈Ico 0 36,selected2466 i)=113063064914 :=
  @UnitPairs282.append_credit selected2466 0 32 4 109166563332 3896501582 (by decide) paid2466_32 chunk2466_32

private theorem chunk2466_36 : ((List.range' 36 4).map selected2466).sum=2644829530 := by
  decide +kernel

private theorem paid2466_40 : (∑ i∈Ico 0 40,selected2466 i)=115707894444 :=
  @UnitPairs282.append_credit selected2466 0 36 4 113063064914 2644829530 (by decide) paid2466_36 chunk2466_36

private theorem chunk2466_40 : ((List.range' 40 4).map selected2466).sum=1643049368 := by
  decide +kernel

private theorem paid2466_44 : (∑ i∈Ico 0 44,selected2466 i)=117350943812 :=
  @UnitPairs282.append_credit selected2466 0 40 4 115707894444 1643049368 (by decide) paid2466_40 chunk2466_40

private theorem chunk2466_44 : ((List.range' 44 4).map selected2466).sum=884430211 := by
  decide +kernel

private theorem paid2466_48 : (∑ i∈Ico 0 48,selected2466 i)=118235374023 :=
  @UnitPairs282.append_credit selected2466 0 44 4 117350943812 884430211 (by decide) paid2466_44 chunk2466_44

private theorem chunk2466_48 : ((List.range' 48 4).map selected2466).sum=363343764 := by
  decide +kernel

private theorem paid2466_52 : (∑ i∈Ico 0 52,selected2466 i)=118598717787 :=
  @UnitPairs282.append_credit selected2466 0 48 4 118235374023 363343764 (by decide) paid2466_48 chunk2466_48

private theorem chunk2466_52 : ((List.range' 52 4).map selected2466).sum=74942818 := by
  decide +kernel

private theorem paid2466_56 : (∑ i∈Ico 0 56,selected2466 i)=118673660605 :=
  @UnitPairs282.append_credit selected2466 0 52 4 118598717787 74942818 (by decide) paid2466_52 chunk2466_52

private theorem chunk2466_56 : ((List.range' 56 1).map selected2466).sum=550629 := by
  decide +kernel

private theorem paid2466_57 : (∑ i∈Ico 0 57,selected2466 i)=118674211234 :=
  @UnitPairs282.append_credit selected2466 0 56 1 118673660605 550629 (by decide) paid2466_56 chunk2466_56

theorem refund2466 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2466≤((n+1)^2-1)^4) (higher : 2467≤J) :
    (118674211234:ℝ)*1202*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1202 m :=
  @refund_from_read n A 256 2466 2467 J 1202 57 227 118674211234 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2466 2467 1202 57 227 prefix2466
      change (∑ i∈Ico 0 57,selected2466 i) ≤ _ at bound
      rwa [paid2466_57] at bound)

#print axioms refund2466

end OppermannP2.D9Terminal.H614Sharp
