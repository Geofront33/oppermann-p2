import OppermannP2.Analytic.D9UnitPairsEarly

/-! Sparse unit cofactor refunds for a weighted opening. -/

namespace OppermannP2.D9Terminal.H644Sharp

open Finset SievePointwise FineD9 UnitPairsEarly
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2577 (i : ℕ) : ℕ := #[250, 246, 242, 238, 234, 230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 14, 10, 6, 2][i]?.getD 0
private def selected2577 (i : ℕ) : ℕ := rowCredit 264 2577 2578 1260 (min 250 (prefix2577 i)) i

private theorem chunk2577_0 : ((List.range' 0 4).map selected2577).sum=25493820508 := by
  decide +kernel

private theorem paid2577_4 : (∑ i∈Ico 0 4,selected2577 i)=25493820508 :=
  @UnitPairs282.append_credit selected2577 0 0 4 0 25493820508 (by decide) (by simp only [Ico_self,sum_empty]) chunk2577_0

private theorem chunk2577_4 : ((List.range' 4 4).map selected2577).sum=21985107183 := by
  decide +kernel

private theorem paid2577_8 : (∑ i∈Ico 0 8,selected2577 i)=47478927691 :=
  @UnitPairs282.append_credit selected2577 0 4 4 25493820508 21985107183 (by decide) paid2577_4 chunk2577_4

private theorem chunk2577_8 : ((List.range' 8 4).map selected2577).sum=18781698933 := by
  decide +kernel

private theorem paid2577_12 : (∑ i∈Ico 0 12,selected2577 i)=66260626624 :=
  @UnitPairs282.append_credit selected2577 0 8 4 47478927691 18781698933 (by decide) paid2577_8 chunk2577_8

private theorem chunk2577_12 : ((List.range' 12 4).map selected2577).sum=15869621485 := by
  decide +kernel

private theorem paid2577_16 : (∑ i∈Ico 0 16,selected2577 i)=82130248109 :=
  @UnitPairs282.append_credit selected2577 0 12 4 66260626624 15869621485 (by decide) paid2577_12 chunk2577_12

private theorem chunk2577_16 : ((List.range' 16 4).map selected2577).sum=13236889309 := by
  decide +kernel

private theorem paid2577_20 : (∑ i∈Ico 0 20,selected2577 i)=95367137418 :=
  @UnitPairs282.append_credit selected2577 0 16 4 82130248109 13236889309 (by decide) paid2577_16 chunk2577_16

private theorem chunk2577_20 : ((List.range' 20 4).map selected2577).sum=10871413871 := by
  decide +kernel

private theorem paid2577_24 : (∑ i∈Ico 0 24,selected2577 i)=106238551289 :=
  @UnitPairs282.append_credit selected2577 0 20 4 95367137418 10871413871 (by decide) paid2577_20 chunk2577_20

private theorem chunk2577_24 : ((List.range' 24 4).map selected2577).sum=8762648073 := by
  decide +kernel

private theorem paid2577_28 : (∑ i∈Ico 0 28,selected2577 i)=115001199362 :=
  @UnitPairs282.append_credit selected2577 0 24 4 106238551289 8762648073 (by decide) paid2577_24 chunk2577_24

private theorem chunk2577_28 : ((List.range' 28 4).map selected2577).sum=6900812117 := by
  decide +kernel

private theorem paid2577_32 : (∑ i∈Ico 0 32,selected2577 i)=121902011479 :=
  @UnitPairs282.append_credit selected2577 0 28 4 115001199362 6900812117 (by decide) paid2577_28 chunk2577_28

private theorem chunk2577_32 : ((List.range' 32 4).map selected2577).sum=5277378323 := by
  decide +kernel

private theorem paid2577_36 : (∑ i∈Ico 0 36,selected2577 i)=127179389802 :=
  @UnitPairs282.append_credit selected2577 0 32 4 121902011479 5277378323 (by decide) paid2577_32 chunk2577_32

private theorem chunk2577_36 : ((List.range' 36 4).map selected2577).sum=3884036372 := by
  decide +kernel

private theorem paid2577_40 : (∑ i∈Ico 0 40,selected2577 i)=131063426174 :=
  @UnitPairs282.append_credit selected2577 0 36 4 127179389802 3884036372 (by decide) paid2577_36 chunk2577_36

private theorem chunk2577_40 : ((List.range' 40 4).map selected2577).sum=2713847557 := by
  decide +kernel

private theorem paid2577_44 : (∑ i∈Ico 0 44,selected2577 i)=133777273731 :=
  @UnitPairs282.append_credit selected2577 0 40 4 131063426174 2713847557 (by decide) paid2577_40 chunk2577_40

private theorem chunk2577_44 : ((List.range' 44 4).map selected2577).sum=1760418224 := by
  decide +kernel

private theorem paid2577_48 : (∑ i∈Ico 0 48,selected2577 i)=135537691955 :=
  @UnitPairs282.append_credit selected2577 0 44 4 133777273731 1760418224 (by decide) paid2577_44 chunk2577_44

private theorem chunk2577_48 : ((List.range' 48 4).map selected2577).sum=1017993740 := by
  decide +kernel

private theorem paid2577_52 : (∑ i∈Ico 0 52,selected2577 i)=136555685695 :=
  @UnitPairs282.append_credit selected2577 0 48 4 135537691955 1017993740 (by decide) paid2577_48 chunk2577_48

private theorem chunk2577_52 : ((List.range' 52 4).map selected2577).sum=481715825 := by
  decide +kernel

private theorem paid2577_56 : (∑ i∈Ico 0 56,selected2577 i)=137037401520 :=
  @UnitPairs282.append_credit selected2577 0 52 4 136555685695 481715825 (by decide) paid2577_52 chunk2577_52

private theorem chunk2577_56 : ((List.range' 56 4).map selected2577).sum=147333183 := by
  decide +kernel

private theorem paid2577_60 : (∑ i∈Ico 0 60,selected2577 i)=137184734703 :=
  @UnitPairs282.append_credit selected2577 0 56 4 137037401520 147333183 (by decide) paid2577_56 chunk2577_56

private theorem chunk2577_60 : ((List.range' 60 3).map selected2577).sum=10502434 := by
  decide +kernel

private theorem paid2577_63 : (∑ i∈Ico 0 63,selected2577 i)=137195237137 :=
  @UnitPairs282.append_credit selected2577 0 60 3 137184734703 10502434 (by decide) paid2577_60 chunk2577_60

theorem refund2577 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2577≤((n+1)^2-1)^4) (higher : 2578≤J) :
    (137195237137:ℝ)*1260*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1260 m :=
  @refund_from_read n A 264 2577 2578 J 1260 63 250 137195237137 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2577 2578 1260 63 250 prefix2577
      change (∑ i∈Ico 0 63,selected2577 i) ≤ _ at bound
      rwa [paid2577_63] at bound)

#print axioms refund2577

private def prefix2580 (i : ℕ) : ℕ := #[252, 248, 244, 240, 236, 232, 228, 224, 220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4][i]?.getD 0
private def selected2580 (i : ℕ) : ℕ := rowCredit 264 2580 2581 1260 (min 252 (prefix2580 i)) i

private theorem chunk2580_0 : ((List.range' 0 4).map selected2580).sum=25864231132 := by
  decide +kernel

private theorem paid2580_4 : (∑ i∈Ico 0 4,selected2580 i)=25864231132 :=
  @UnitPairs282.append_credit selected2580 0 0 4 0 25864231132 (by decide) (by simp only [Ico_self,sum_empty]) chunk2580_0

private theorem chunk2580_4 : ((List.range' 4 4).map selected2580).sum=22329409975 := by
  decide +kernel

private theorem paid2580_8 : (∑ i∈Ico 0 8,selected2580 i)=48193641107 :=
  @UnitPairs282.append_credit selected2580 0 4 4 25864231132 22329409975 (by decide) paid2580_4 chunk2580_4

private theorem chunk2580_8 : ((List.range' 8 4).map selected2580).sum=19100380496 := by
  decide +kernel

private theorem paid2580_12 : (∑ i∈Ico 0 12,selected2580 i)=67294021603 :=
  @UnitPairs282.append_credit selected2580 0 8 4 48193641107 19100380496 (by decide) paid2580_8 chunk2580_8

private theorem chunk2580_12 : ((List.range' 12 4).map selected2580).sum=16163110928 := by
  decide +kernel

private theorem paid2580_16 : (∑ i∈Ico 0 16,selected2580 i)=83457132531 :=
  @UnitPairs282.append_credit selected2580 0 12 4 67294021603 16163110928 (by decide) paid2580_12 chunk2580_12

private theorem chunk2580_16 : ((List.range' 16 4).map selected2580).sum=13505576007 := by
  decide +kernel

private theorem paid2580_20 : (∑ i∈Ico 0 20,selected2580 i)=96962708538 :=
  @UnitPairs282.append_credit selected2580 0 16 4 83457132531 13505576007 (by decide) paid2580_16 chunk2580_16

private theorem chunk2580_20 : ((List.range' 20 4).map selected2580).sum=11115627717 := by
  decide +kernel

private theorem paid2580_24 : (∑ i∈Ico 0 24,selected2580 i)=108078336255 :=
  @UnitPairs282.append_credit selected2580 0 20 4 96962708538 11115627717 (by decide) paid2580_20 chunk2580_20

private theorem chunk2580_24 : ((List.range' 24 4).map selected2580).sum=8982668857 := by
  decide +kernel

private theorem paid2580_28 : (∑ i∈Ico 0 28,selected2580 i)=117061005112 :=
  @UnitPairs282.append_credit selected2580 0 24 4 108078336255 8982668857 (by decide) paid2580_24 chunk2580_24

private theorem chunk2580_28 : ((List.range' 28 4).map selected2580).sum=7096865705 := by
  decide +kernel

private theorem paid2580_32 : (∑ i∈Ico 0 32,selected2580 i)=124157870817 :=
  @UnitPairs282.append_credit selected2580 0 28 4 117061005112 7096865705 (by decide) paid2580_28 chunk2580_28

private theorem chunk2580_32 : ((List.range' 32 4).map selected2580).sum=5449647510 := by
  decide +kernel

private theorem paid2580_36 : (∑ i∈Ico 0 36,selected2580 i)=129607518327 :=
  @UnitPairs282.append_credit selected2580 0 32 4 124157870817 5449647510 (by decide) paid2580_32 chunk2580_32

private theorem chunk2580_36 : ((List.range' 36 4).map selected2580).sum=4032641346 := by
  decide +kernel

private theorem paid2580_40 : (∑ i∈Ico 0 40,selected2580 i)=133640159673 :=
  @UnitPairs282.append_credit selected2580 0 36 4 129607518327 4032641346 (by decide) paid2580_36 chunk2580_36

private theorem chunk2580_40 : ((List.range' 40 4).map selected2580).sum=2838862088 := by
  decide +kernel

private theorem paid2580_44 : (∑ i∈Ico 0 44,selected2580 i)=136479021761 :=
  @UnitPairs282.append_credit selected2580 0 40 4 133640159673 2838862088 (by decide) paid2580_40 chunk2580_40

private theorem chunk2580_44 : ((List.range' 44 4).map selected2580).sum=1861863420 := by
  decide +kernel

private theorem paid2580_48 : (∑ i∈Ico 0 48,selected2580 i)=138340885181 :=
  @UnitPairs282.append_credit selected2580 0 44 4 136479021761 1861863420 (by decide) paid2580_44 chunk2580_44

private theorem chunk2580_48 : ((List.range' 48 4).map selected2580).sum=1095829324 := by
  decide +kernel

private theorem paid2580_52 : (∑ i∈Ico 0 52,selected2580 i)=139436714505 :=
  @UnitPairs282.append_credit selected2580 0 48 4 138340885181 1095829324 (by decide) paid2580_48 chunk2580_48

private theorem chunk2580_52 : ((List.range' 52 4).map selected2580).sum=535847216 := by
  decide +kernel

private theorem paid2580_56 : (∑ i∈Ico 0 56,selected2580 i)=139972561721 :=
  @UnitPairs282.append_credit selected2580 0 52 4 139436714505 535847216 (by decide) paid2580_52 chunk2580_52

private theorem chunk2580_56 : ((List.range' 56 4).map selected2580).sum=177603532 := by
  decide +kernel

private theorem paid2580_60 : (∑ i∈Ico 0 60,selected2580 i)=140150165253 :=
  @UnitPairs282.append_credit selected2580 0 56 4 139972561721 177603532 (by decide) paid2580_56 chunk2580_56

private theorem chunk2580_60 : ((List.range' 60 3).map selected2580).sum=17415847 := by
  decide +kernel

private theorem paid2580_63 : (∑ i∈Ico 0 63,selected2580 i)=140167581100 :=
  @UnitPairs282.append_credit selected2580 0 60 3 140150165253 17415847 (by decide) paid2580_60 chunk2580_60

theorem refund2580 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2580≤((n+1)^2-1)^4) (higher : 2581≤J) :
    (140167581100:ℝ)*1260*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1260 m :=
  @refund_from_read n A 264 2580 2581 J 1260 63 252 140167581100 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2580 2581 1260 63 252 prefix2580
      change (∑ i∈Ico 0 63,selected2580 i) ≤ _ at bound
      rwa [paid2580_63] at bound)

#print axioms refund2580

end OppermannP2.D9Terminal.H644Sharp
