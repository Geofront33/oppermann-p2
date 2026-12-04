import OppermannP2.Analytic.D9UnitPairsEarly

/-! Sparse unit cofactor refunds for a weighted opening. -/

namespace OppermannP2.D9Terminal.H628Sharp

open Finset SievePointwise FineD9 UnitPairsEarly
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2515 (i : ℕ) : ℕ := #[219, 215, 211, 207, 203, 199, 195, 191, 187, 183, 179, 175, 171, 167, 163, 159, 155, 151, 147, 143, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3][i]?.getD 0
private def selected2515 (i : ℕ) : ℕ := rowCredit 264 2515 2516 1232 (min 219 (prefix2515 i)) i

private theorem chunk2515_0 : ((List.range' 0 4).map selected2515).sum=20849178567 := by
  decide +kernel

private theorem paid2515_4 : (∑ i∈Ico 0 4,selected2515 i)=20849178567 :=
  @UnitPairs282.append_credit selected2515 0 0 4 0 20849178567 (by decide) (by simp only [Ico_self,sum_empty]) chunk2515_0

private theorem chunk2515_4 : ((List.range' 4 4).map selected2515).sum=17622937671 := by
  decide +kernel

private theorem paid2515_8 : (∑ i∈Ico 0 8,selected2515 i)=38472116238 :=
  @UnitPairs282.append_credit selected2515 0 4 4 20849178567 17622937671 (by decide) paid2515_4 chunk2515_4

private theorem chunk2515_8 : ((List.range' 8 4).map selected2515).sum=14706775784 := by
  decide +kernel

private theorem paid2515_12 : (∑ i∈Ico 0 12,selected2515 i)=53178892022 :=
  @UnitPairs282.append_credit selected2515 0 8 4 38472116238 14706775784 (by decide) paid2515_8 chunk2515_8

private theorem chunk2515_12 : ((List.range' 12 4).map selected2515).sum=12087152934 := by
  decide +kernel

private theorem paid2515_16 : (∑ i∈Ico 0 16,selected2515 i)=65266044956 :=
  @UnitPairs282.append_credit selected2515 0 12 4 53178892022 12087152934 (by decide) paid2515_12 chunk2515_12

private theorem chunk2515_16 : ((List.range' 16 4).map selected2515).sum=9752333142 := by
  decide +kernel

private theorem paid2515_20 : (∑ i∈Ico 0 20,selected2515 i)=75018378098 :=
  @UnitPairs282.append_credit selected2515 0 16 4 65266044956 9752333142 (by decide) paid2515_16 chunk2515_16

private theorem chunk2515_20 : ((List.range' 20 4).map selected2515).sum=7690773220 := by
  decide +kernel

private theorem paid2515_24 : (∑ i∈Ico 0 24,selected2515 i)=82709151318 :=
  @UnitPairs282.append_credit selected2515 0 20 4 75018378098 7690773220 (by decide) paid2515_20 chunk2515_20

private theorem chunk2515_24 : ((List.range' 24 4).map selected2515).sum=5892395044 := by
  decide +kernel

private theorem paid2515_28 : (∑ i∈Ico 0 28,selected2515 i)=88601546362 :=
  @UnitPairs282.append_credit selected2515 0 24 4 82709151318 5892395044 (by decide) paid2515_24 chunk2515_24

private theorem chunk2515_28 : ((List.range' 28 4).map selected2515).sum=4347976683 := by
  decide +kernel

private theorem paid2515_32 : (∑ i∈Ico 0 32,selected2515 i)=92949523045 :=
  @UnitPairs282.append_credit selected2515 0 28 4 88601546362 4347976683 (by decide) paid2515_28 chunk2515_28

private theorem chunk2515_32 : ((List.range' 32 4).map selected2515).sum=3049451298 := by
  decide +kernel

private theorem paid2515_36 : (∑ i∈Ico 0 36,selected2515 i)=95998974343 :=
  @UnitPairs282.append_credit selected2515 0 32 4 92949523045 3049451298 (by decide) paid2515_32 chunk2515_32

private theorem chunk2515_36 : ((List.range' 36 4).map selected2515).sum=1989263213 := by
  decide +kernel

private theorem paid2515_40 : (∑ i∈Ico 0 40,selected2515 i)=97988237556 :=
  @UnitPairs282.append_credit selected2515 0 36 4 95998974343 1989263213 (by decide) paid2515_36 chunk2515_36

private theorem chunk2515_40 : ((List.range' 40 4).map selected2515).sum=1161060491 := by
  decide +kernel

private theorem paid2515_44 : (∑ i∈Ico 0 44,selected2515 i)=99149298047 :=
  @UnitPairs282.append_credit selected2515 0 40 4 97988237556 1161060491 (by decide) paid2515_40 chunk2515_40

private theorem chunk2515_44 : ((List.range' 44 4).map selected2515).sum=559165056 := by
  decide +kernel

private theorem paid2515_48 : (∑ i∈Ico 0 48,selected2515 i)=99708463103 :=
  @UnitPairs282.append_credit selected2515 0 44 4 99149298047 559165056 (by decide) paid2515_44 chunk2515_44

private theorem chunk2515_48 : ((List.range' 48 4).map selected2515).sum=178688387 := by
  decide +kernel

private theorem paid2515_52 : (∑ i∈Ico 0 52,selected2515 i)=99887151490 :=
  @UnitPairs282.append_credit selected2515 0 48 4 99708463103 178688387 (by decide) paid2515_48 chunk2515_48

private theorem chunk2515_52 : ((List.range' 52 3).map selected2515).sum=15232921 := by
  decide +kernel

private theorem paid2515_55 : (∑ i∈Ico 0 55,selected2515 i)=99902384411 :=
  @UnitPairs282.append_credit selected2515 0 52 3 99887151490 15232921 (by decide) paid2515_52 chunk2515_52

theorem refund2515 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2515≤((n+1)^2-1)^4) (higher : 2516≤J) :
    (99902384411:ℝ)*1232*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1232 m :=
  @refund_from_read n A 264 2515 2516 J 1232 55 219 99902384411 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2515 2516 1232 55 219 prefix2515
      change (∑ i∈Ico 0 55,selected2515 i) ≤ _ at bound
      rwa [paid2515_55] at bound)

#print axioms refund2515

private def prefix2522 (i : ℕ) : ℕ := #[223, 219, 215, 211, 207, 203, 199, 195, 191, 187, 183, 179, 175, 171, 167, 163, 159, 155, 151, 147, 143, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3][i]?.getD 0
private def selected2522 (i : ℕ) : ℕ := rowCredit 264 2522 2523 1232 (min 223 (prefix2522 i)) i

private theorem chunk2522_0 : ((List.range' 0 4).map selected2522).sum=21585527661 := by
  decide +kernel

private theorem paid2522_4 : (∑ i∈Ico 0 4,selected2522 i)=21585527661 :=
  @UnitPairs282.append_credit selected2522 0 0 4 0 21585527661 (by decide) (by simp only [Ico_self,sum_empty]) chunk2522_0

private theorem chunk2522_4 : ((List.range' 4 4).map selected2522).sum=18299103016 := by
  decide +kernel

private theorem paid2522_8 : (∑ i∈Ico 0 8,selected2522 i)=39884630677 :=
  @UnitPairs282.append_credit selected2522 0 4 4 21585527661 18299103016 (by decide) paid2522_4 chunk2522_4

private theorem chunk2522_8 : ((List.range' 8 4).map selected2522).sum=15324085758 := by
  decide +kernel

private theorem paid2522_12 : (∑ i∈Ico 0 12,selected2522 i)=55208716435 :=
  @UnitPairs282.append_credit selected2522 0 8 4 39884630677 15324085758 (by decide) paid2522_8 chunk2522_8

private theorem chunk2522_12 : ((List.range' 12 4).map selected2522).sum=12646794537 := by
  decide +kernel

private theorem paid2522_16 : (∑ i∈Ico 0 16,selected2522 i)=67855510972 :=
  @UnitPairs282.append_credit selected2522 0 12 4 55208716435 12646794537 (by decide) paid2522_12 chunk2522_12

private theorem chunk2522_16 : ((List.range' 16 4).map selected2522).sum=10255386252 := by
  decide +kernel

private theorem paid2522_20 : (∑ i∈Ico 0 20,selected2522 i)=78110897224 :=
  @UnitPairs282.append_credit selected2522 0 16 4 67855510972 10255386252 (by decide) paid2522_16 chunk2522_16

private theorem chunk2522_20 : ((List.range' 20 4).map selected2522).sum=8138173187 := by
  decide +kernel

private theorem paid2522_24 : (∑ i∈Ico 0 24,selected2522 i)=86249070411 :=
  @UnitPairs282.append_credit selected2522 0 20 4 78110897224 8138173187 (by decide) paid2522_20 chunk2522_20

private theorem chunk2522_24 : ((List.range' 24 4).map selected2522).sum=6284951256 := by
  decide +kernel

private theorem paid2522_28 : (∑ i∈Ico 0 28,selected2522 i)=92534021667 :=
  @UnitPairs282.append_credit selected2522 0 24 4 86249070411 6284951256 (by decide) paid2522_24 chunk2522_24

private theorem chunk2522_28 : ((List.range' 28 4).map selected2522).sum=4686365927 := by
  decide +kernel

private theorem paid2522_32 : (∑ i∈Ico 0 32,selected2522 i)=97220387594 :=
  @UnitPairs282.append_credit selected2522 0 28 4 92534021667 4686365927 (by decide) paid2522_28 chunk2522_28

private theorem chunk2522_32 : ((List.range' 32 4).map selected2522).sum=3334235810 := by
  decide +kernel

private theorem paid2522_36 : (∑ i∈Ico 0 36,selected2522 i)=100554623404 :=
  @UnitPairs282.append_credit selected2522 0 32 4 97220387594 3334235810 (by decide) paid2522_32 chunk2522_32

private theorem chunk2522_36 : ((List.range' 36 4).map selected2522).sum=2220857083 := by
  decide +kernel

private theorem paid2522_40 : (∑ i∈Ico 0 40,selected2522 i)=102775480487 :=
  @UnitPairs282.append_credit selected2522 0 36 4 100554623404 2220857083 (by decide) paid2522_36 chunk2522_36

private theorem chunk2522_40 : ((List.range' 40 4).map selected2522).sum=1339756330 := by
  decide +kernel

private theorem paid2522_44 : (∑ i∈Ico 0 44,selected2522 i)=104115236817 :=
  @UnitPairs282.append_credit selected2522 0 40 4 102775480487 1339756330 (by decide) paid2522_40 chunk2522_40

private theorem chunk2522_44 : ((List.range' 44 4).map selected2522).sum=685120265 := by
  decide +kernel

private theorem paid2522_48 : (∑ i∈Ico 0 48,selected2522 i)=104800357082 :=
  @UnitPairs282.append_credit selected2522 0 44 4 104115236817 685120265 (by decide) paid2522_44 chunk2522_44

private theorem chunk2522_48 : ((List.range' 48 4).map selected2522).sum=251911965 := by
  decide +kernel

private theorem paid2522_52 : (∑ i∈Ico 0 52,selected2522 i)=105052269047 :=
  @UnitPairs282.append_credit selected2522 0 48 4 104800357082 251911965 (by decide) paid2522_48 chunk2522_48

private theorem chunk2522_52 : ((List.range' 52 4).map selected2522).sum=35960590 := by
  decide +kernel

private theorem paid2522_56 : (∑ i∈Ico 0 56,selected2522 i)=105088229637 :=
  @UnitPairs282.append_credit selected2522 0 52 4 105052269047 35960590 (by decide) paid2522_52 chunk2522_52

theorem refund2522 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2522≤((n+1)^2-1)^4) (higher : 2523≤J) :
    (105088229637:ℝ)*1232*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1232 m :=
  @refund_from_read n A 264 2522 2523 J 1232 56 223 105088229637 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2522 2523 1232 56 223 prefix2522
      change (∑ i∈Ico 0 56,selected2522 i) ≤ _ at bound
      rwa [paid2522_56] at bound)

#print axioms refund2522

private def prefix2527 (i : ℕ) : ℕ := #[225, 221, 217, 213, 209, 205, 201, 197, 193, 189, 185, 181, 177, 173, 169, 165, 161, 157, 153, 149, 145, 141, 137, 133, 129, 125, 121, 117, 113, 109, 105, 101, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1][i]?.getD 0
private def selected2527 (i : ℕ) : ℕ := rowCredit 264 2527 2528 1232 (min 225 (prefix2527 i)) i

private theorem chunk2527_0 : ((List.range' 0 4).map selected2527).sum=22005453648 := by
  decide +kernel

private theorem paid2527_4 : (∑ i∈Ico 0 4,selected2527 i)=22005453648 :=
  @UnitPairs282.append_credit selected2527 0 0 4 0 22005453648 (by decide) (by simp only [Ico_self,sum_empty]) chunk2527_0

private theorem chunk2527_4 : ((List.range' 4 4).map selected2527).sum=18681919817 := by
  decide +kernel

private theorem paid2527_8 : (∑ i∈Ico 0 8,selected2527 i)=40687373465 :=
  @UnitPairs282.append_credit selected2527 0 4 4 22005453648 18681919817 (by decide) paid2527_4 chunk2527_4

private theorem chunk2527_8 : ((List.range' 8 4).map selected2527).sum=15671090034 := by
  decide +kernel

private theorem paid2527_12 : (∑ i∈Ico 0 12,selected2527 i)=56358463499 :=
  @UnitPairs282.append_credit selected2527 0 8 4 40687373465 15671090034 (by decide) paid2527_8 chunk2527_8

private theorem chunk2527_12 : ((List.range' 12 4).map selected2527).sum=12959189629 := by
  decide +kernel

private theorem paid2527_16 : (∑ i∈Ico 0 16,selected2527 i)=69317653128 :=
  @UnitPairs282.append_credit selected2527 0 12 4 56358463499 12959189629 (by decide) paid2527_12 chunk2527_12

private theorem chunk2527_16 : ((List.range' 16 4).map selected2527).sum=10534303402 := by
  decide +kernel

private theorem paid2527_20 : (∑ i∈Ico 0 20,selected2527 i)=79851956530 :=
  @UnitPairs282.append_credit selected2527 0 16 4 69317653128 10534303402 (by decide) paid2527_16 chunk2527_16

private theorem chunk2527_20 : ((List.range' 20 4).map selected2527).sum=8384652612 := by
  decide +kernel

private theorem paid2527_24 : (∑ i∈Ico 0 24,selected2527 i)=88236609142 :=
  @UnitPairs282.append_credit selected2527 0 20 4 79851956530 8384652612 (by decide) paid2527_20 chunk2527_20

private theorem chunk2527_24 : ((List.range' 24 4).map selected2527).sum=6499954529 := by
  decide +kernel

private theorem paid2527_28 : (∑ i∈Ico 0 28,selected2527 i)=94736563671 :=
  @UnitPairs282.append_credit selected2527 0 24 4 88236609142 6499954529 (by decide) paid2527_24 chunk2527_24

private theorem chunk2527_28 : ((List.range' 28 4).map selected2527).sum=4870774426 := by
  decide +kernel

private theorem paid2527_32 : (∑ i∈Ico 0 32,selected2527 i)=99607338097 :=
  @UnitPairs282.append_credit selected2527 0 28 4 94736563671 4870774426 (by decide) paid2527_28 chunk2527_28

private theorem chunk2527_32 : ((List.range' 32 4).map selected2527).sum=3488862344 := by
  decide +kernel

private theorem paid2527_36 : (∑ i∈Ico 0 36,selected2527 i)=103096200441 :=
  @UnitPairs282.append_credit selected2527 0 32 4 99607338097 3488862344 (by decide) paid2527_32 chunk2527_32

private theorem chunk2527_36 : ((List.range' 36 4).map selected2527).sum=2346429642 := by
  decide +kernel

private theorem paid2527_40 : (∑ i∈Ico 0 40,selected2527 i)=105442630083 :=
  @UnitPairs282.append_credit selected2527 0 36 4 103096200441 2346429642 (by decide) paid2527_36 chunk2527_36

private theorem chunk2527_40 : ((List.range' 40 4).map selected2527).sum=1436934523 := by
  decide +kernel

private theorem paid2527_44 : (∑ i∈Ico 0 44,selected2527 i)=106879564606 :=
  @UnitPairs282.append_credit selected2527 0 40 4 105442630083 1436934523 (by decide) paid2527_40 chunk2527_40

private theorem chunk2527_44 : ((List.range' 44 4).map selected2527).sum=754489905 := by
  decide +kernel

private theorem paid2527_48 : (∑ i∈Ico 0 48,selected2527 i)=107634054511 :=
  @UnitPairs282.append_credit selected2527 0 44 4 106879564606 754489905 (by decide) paid2527_44 chunk2527_44

private theorem chunk2527_48 : ((List.range' 48 4).map selected2527).sum=293979807 := by
  decide +kernel

private theorem paid2527_52 : (∑ i∈Ico 0 52,selected2527 i)=107928034318 :=
  @UnitPairs282.append_credit selected2527 0 48 4 107634054511 293979807 (by decide) paid2527_48 chunk2527_48

private theorem chunk2527_52 : ((List.range' 52 4).map selected2527).sum=51159901 := by
  decide +kernel

private theorem paid2527_56 : (∑ i∈Ico 0 56,selected2527 i)=107979194219 :=
  @UnitPairs282.append_credit selected2527 0 52 4 107928034318 51159901 (by decide) paid2527_52 chunk2527_52

private theorem chunk2527_56 : ((List.range' 56 1).map selected2527).sum=14427 := by
  decide +kernel

private theorem paid2527_57 : (∑ i∈Ico 0 57,selected2527 i)=107979208646 :=
  @UnitPairs282.append_credit selected2527 0 56 1 107979194219 14427 (by decide) paid2527_56 chunk2527_56

theorem refund2527 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2527≤((n+1)^2-1)^4) (higher : 2528≤J) :
    (107979208646:ℝ)*1232*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1232 m :=
  @refund_from_read n A 264 2527 2528 J 1232 57 225 107979208646 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2527 2528 1232 57 225 prefix2527
      change (∑ i∈Ico 0 57,selected2527 i) ≤ _ at bound
      rwa [paid2527_57] at bound)

#print axioms refund2527

private def prefix2529 (i : ℕ) : ℕ := #[226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 14, 10, 6, 2][i]?.getD 0
private def selected2529 (i : ℕ) : ℕ := rowCredit 264 2529 2530 1232 (min 226 (prefix2529 i)) i

private theorem chunk2529_0 : ((List.range' 0 4).map selected2529).sum=22200809919 := by
  decide +kernel

private theorem paid2529_4 : (∑ i∈Ico 0 4,selected2529 i)=22200809919 :=
  @UnitPairs282.append_credit selected2529 0 0 4 0 22200809919 (by decide) (by simp only [Ico_self,sum_empty]) chunk2529_0

private theorem chunk2529_4 : ((List.range' 4 4).map selected2529).sum=18861069385 := by
  decide +kernel

private theorem paid2529_8 : (∑ i∈Ico 0 8,selected2529 i)=41061879304 :=
  @UnitPairs282.append_credit selected2529 0 4 4 22200809919 18861069385 (by decide) paid2529_4 chunk2529_4

private theorem chunk2529_8 : ((List.range' 8 4).map selected2529).sum=15834470956 := by
  decide +kernel

private theorem paid2529_12 : (∑ i∈Ico 0 12,selected2529 i)=56896350260 :=
  @UnitPairs282.append_credit selected2529 0 8 4 41061879304 15834470956 (by decide) paid2529_8 chunk2529_8

private theorem chunk2529_12 : ((List.range' 12 4).map selected2529).sum=13107200962 := by
  decide +kernel

private theorem paid2529_16 : (∑ i∈Ico 0 16,selected2529 i)=70003551222 :=
  @UnitPairs282.append_credit selected2529 0 12 4 56896350260 13107200962 (by decide) paid2529_12 chunk2529_12

private theorem chunk2529_16 : ((List.range' 16 4).map selected2529).sum=10667314729 := by
  decide +kernel

private theorem paid2529_20 : (∑ i∈Ico 0 20,selected2529 i)=80670865951 :=
  @UnitPairs282.append_credit selected2529 0 16 4 70003551222 10667314729 (by decide) paid2529_16 chunk2529_16

private theorem chunk2529_20 : ((List.range' 20 4).map selected2529).sum=8502994382 := by
  decide +kernel

private theorem paid2529_24 : (∑ i∈Ico 0 24,selected2529 i)=89173860333 :=
  @UnitPairs282.append_credit selected2529 0 20 4 80670865951 8502994382 (by decide) paid2529_20 chunk2529_20

private theorem chunk2529_24 : ((List.range' 24 4).map selected2529).sum=6603923395 := by
  decide +kernel

private theorem paid2529_28 : (∑ i∈Ico 0 28,selected2529 i)=95777783728 :=
  @UnitPairs282.append_credit selected2529 0 24 4 89173860333 6603923395 (by decide) paid2529_24 chunk2529_24

private theorem chunk2529_28 : ((List.range' 28 4).map selected2529).sum=4960631800 := by
  decide +kernel

private theorem paid2529_32 : (∑ i∈Ico 0 32,selected2529 i)=100738415528 :=
  @UnitPairs282.append_credit selected2529 0 28 4 95777783728 4960631800 (by decide) paid2529_28 chunk2529_28

private theorem chunk2529_32 : ((List.range' 32 4).map selected2529).sum=3564839554 := by
  decide +kernel

private theorem paid2529_36 : (∑ i∈Ico 0 36,selected2529 i)=104303255082 :=
  @UnitPairs282.append_credit selected2529 0 32 4 100738415528 3564839554 (by decide) paid2529_32 chunk2529_32

private theorem chunk2529_36 : ((List.range' 36 4).map selected2529).sum=2408719408 := by
  decide +kernel

private theorem paid2529_40 : (∑ i∈Ico 0 40,selected2529 i)=106711974490 :=
  @UnitPairs282.append_credit selected2529 0 36 4 104303255082 2408719408 (by decide) paid2529_36 chunk2529_36

private theorem chunk2529_40 : ((List.range' 40 4).map selected2529).sum=1485698403 := by
  decide +kernel

private theorem paid2529_44 : (∑ i∈Ico 0 44,selected2529 i)=108197672893 :=
  @UnitPairs282.append_credit selected2529 0 40 4 106711974490 1485698403 (by decide) paid2529_40 chunk2529_40

private theorem chunk2529_44 : ((List.range' 44 4).map selected2529).sum=789855102 := by
  decide +kernel

private theorem paid2529_48 : (∑ i∈Ico 0 48,selected2529 i)=108987527995 :=
  @UnitPairs282.append_credit selected2529 0 44 4 108197672893 789855102 (by decide) paid2529_44 chunk2529_44

private theorem chunk2529_48 : ((List.range' 48 4).map selected2529).sum=316036014 := by
  decide +kernel

private theorem paid2529_52 : (∑ i∈Ico 0 52,selected2529 i)=109303564009 :=
  @UnitPairs282.append_credit selected2529 0 48 4 108987527995 316036014 (by decide) paid2529_48 chunk2529_48

private theorem chunk2529_52 : ((List.range' 52 4).map selected2529).sum=59961503 := by
  decide +kernel

private theorem paid2529_56 : (∑ i∈Ico 0 56,selected2529 i)=109363525512 :=
  @UnitPairs282.append_credit selected2529 0 52 4 109303564009 59961503 (by decide) paid2529_52 chunk2529_52

private theorem chunk2529_56 : ((List.range' 56 1).map selected2529).sum=146503 := by
  decide +kernel

private theorem paid2529_57 : (∑ i∈Ico 0 57,selected2529 i)=109363672015 :=
  @UnitPairs282.append_credit selected2529 0 56 1 109363525512 146503 (by decide) paid2529_56 chunk2529_56

theorem refund2529 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2529≤((n+1)^2-1)^4) (higher : 2530≤J) :
    (109363672015:ℝ)*1232*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1232 m :=
  @refund_from_read n A 264 2529 2530 J 1232 57 226 109363672015 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2529 2530 1232 57 226 prefix2529
      change (∑ i∈Ico 0 57,selected2529 i) ≤ _ at bound
      rwa [paid2529_57] at bound)

#print axioms refund2529

private def prefix2530 (i : ℕ) : ℕ := #[227, 223, 219, 215, 211, 207, 203, 199, 195, 191, 187, 183, 179, 175, 171, 167, 163, 159, 155, 151, 147, 143, 139, 135, 131, 127, 123, 119, 115, 111, 107, 103, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3][i]?.getD 0
private def selected2530 (i : ℕ) : ℕ := rowCredit 264 2530 2531 1232 (min 227 (prefix2530 i)) i

private theorem chunk2530_0 : ((List.range' 0 4).map selected2530).sum=22364622380 := by
  decide +kernel

private theorem paid2530_4 : (∑ i∈Ico 0 4,selected2530 i)=22364622380 :=
  @UnitPairs282.append_credit selected2530 0 0 4 0 22364622380 (by decide) (by simp only [Ico_self,sum_empty]) chunk2530_0

private theorem chunk2530_4 : ((List.range' 4 4).map selected2530).sum=19013411263 := by
  decide +kernel

private theorem paid2530_8 : (∑ i∈Ico 0 8,selected2530 i)=41378033643 :=
  @UnitPairs282.append_credit selected2530 0 4 4 22364622380 19013411263 (by decide) paid2530_4 chunk2530_4

private theorem chunk2530_8 : ((List.range' 8 4).map selected2530).sum=15975361294 := by
  decide +kernel

private theorem paid2530_12 : (∑ i∈Ico 0 12,selected2530 i)=57353394937 :=
  @UnitPairs282.append_credit selected2530 0 8 4 41378033643 15975361294 (by decide) paid2530_8 chunk2530_8

private theorem chunk2530_12 : ((List.range' 12 4).map selected2530).sum=13236635312 := by
  decide +kernel

private theorem paid2530_16 : (∑ i∈Ico 0 16,selected2530 i)=70590030249 :=
  @UnitPairs282.append_credit selected2530 0 12 4 57353394937 13236635312 (by decide) paid2530_12 chunk2530_12

private theorem chunk2530_16 : ((List.range' 16 4).map selected2530).sum=10785271949 := by
  decide +kernel

private theorem paid2530_20 : (∑ i∈Ico 0 20,selected2530 i)=81375302198 :=
  @UnitPairs282.append_credit selected2530 0 16 4 70590030249 10785271949 (by decide) paid2530_16 chunk2530_16

private theorem chunk2530_20 : ((List.range' 20 4).map selected2530).sum=8609427191 := by
  decide +kernel

private theorem paid2530_24 : (∑ i∈Ico 0 24,selected2530 i)=89984729389 :=
  @UnitPairs282.append_credit selected2530 0 20 4 81375302198 8609427191 (by decide) paid2530_20 chunk2530_20

private theorem chunk2530_24 : ((List.range' 24 4).map selected2530).sum=6698761585 := by
  decide +kernel

private theorem paid2530_28 : (∑ i∈Ico 0 28,selected2530 i)=96683490974 :=
  @UnitPairs282.append_credit selected2530 0 24 4 89984729389 6698761585 (by decide) paid2530_24 chunk2530_24

private theorem chunk2530_28 : ((List.range' 28 4).map selected2530).sum=5043779687 := by
  decide +kernel

private theorem paid2530_32 : (∑ i∈Ico 0 32,selected2530 i)=101727270661 :=
  @UnitPairs282.append_credit selected2530 0 28 4 96683490974 5043779687 (by decide) paid2530_28 chunk2530_28

private theorem chunk2530_32 : ((List.range' 32 4).map selected2530).sum=3636179722 := by
  decide +kernel

private theorem paid2530_36 : (∑ i∈Ico 0 36,selected2530 i)=105363450383 :=
  @UnitPairs282.append_credit selected2530 0 32 4 101727270661 3636179722 (by decide) paid2530_32 chunk2530_32

private theorem chunk2530_36 : ((List.range' 36 4).map selected2530).sum=2468103385 := by
  decide +kernel

private theorem paid2530_40 : (∑ i∈Ico 0 40,selected2530 i)=107831553768 :=
  @UnitPairs282.append_credit selected2530 0 36 4 105363450383 2468103385 (by decide) paid2530_36 chunk2530_36

private theorem chunk2530_40 : ((List.range' 40 4).map selected2530).sum=1532952547 := by
  decide +kernel

private theorem paid2530_44 : (∑ i∈Ico 0 44,selected2530 i)=109364506315 :=
  @UnitPairs282.append_credit selected2530 0 40 4 107831553768 1532952547 (by decide) paid2530_40 chunk2530_40

private theorem chunk2530_44 : ((List.range' 44 4).map selected2530).sum=824776499 := by
  decide +kernel

private theorem paid2530_48 : (∑ i∈Ico 0 48,selected2530 i)=110189282814 :=
  @UnitPairs282.append_credit selected2530 0 44 4 109364506315 824776499 (by decide) paid2530_44 chunk2530_44

private theorem chunk2530_48 : ((List.range' 48 4).map selected2530).sum=338388164 := by
  decide +kernel

private theorem paid2530_52 : (∑ i∈Ico 0 52,selected2530 i)=110527670978 :=
  @UnitPairs282.append_credit selected2530 0 48 4 110189282814 338388164 (by decide) paid2530_48 chunk2530_48

private theorem chunk2530_52 : ((List.range' 52 4).map selected2530).sum=69475400 := by
  decide +kernel

private theorem paid2530_56 : (∑ i∈Ico 0 56,selected2530 i)=110597146378 :=
  @UnitPairs282.append_credit selected2530 0 52 4 110527670978 69475400 (by decide) paid2530_52 chunk2530_52

private theorem chunk2530_56 : ((List.range' 56 1).map selected2530).sum=483990 := by
  decide +kernel

private theorem paid2530_57 : (∑ i∈Ico 0 57,selected2530 i)=110597630368 :=
  @UnitPairs282.append_credit selected2530 0 56 1 110597146378 483990 (by decide) paid2530_56 chunk2530_56

theorem refund2530 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2530≤((n+1)^2-1)^4) (higher : 2531≤J) :
    (110597630368:ℝ)*1232*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1232 m :=
  @refund_from_read n A 264 2530 2531 J 1232 57 227 110597630368 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2530 2531 1232 57 227 prefix2530
      change (∑ i∈Ico 0 57,selected2530 i) ≤ _ at bound
      rwa [paid2530_57] at bound)

#print axioms refund2530

end OppermannP2.D9Terminal.H628Sharp
