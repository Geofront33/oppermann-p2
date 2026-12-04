import OppermannP2.Analytic.D9UnitPairsEarly

/-! Sparse unit cofactor refunds for a weighted opening. -/

namespace OppermannP2.D9Terminal.H635Wide

open Finset SievePointwise FineD9 UnitPairsEarly
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2540 (i : ℕ) : ℕ := #[232, 228, 224, 220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4][i]?.getD 0
private def selected2540 (i : ℕ) : ℕ := rowCredit 264 2540 2541 1239 (min 232 (prefix2540 i)) i

private theorem chunk2540_0 : ((List.range' 0 4).map selected2540).sum=22991422794 := by
  decide +kernel

private theorem paid2540_4 : (∑ i∈Ico 0 4,selected2540 i)=22991422794 :=
  @UnitPairs282.append_credit selected2540 0 0 4 0 22991422794 (by decide) (by simp only [Ico_self,sum_empty]) chunk2540_0

private theorem chunk2540_4 : ((List.range' 4 4).map selected2540).sum=19612011587 := by
  decide +kernel

private theorem paid2540_8 : (∑ i∈Ico 0 8,selected2540 i)=42603434381 :=
  @UnitPairs282.append_credit selected2540 0 4 4 22991422794 19612011587 (by decide) paid2540_4 chunk2540_4

private theorem chunk2540_8 : ((List.range' 8 4).map selected2540).sum=16543274151 := by
  decide +kernel

private theorem paid2540_12 : (∑ i∈Ico 0 12,selected2540 i)=59146708532 :=
  @UnitPairs282.append_credit selected2540 0 8 4 42603434381 16543274151 (by decide) paid2540_8 chunk2540_8

private theorem chunk2540_12 : ((List.range' 12 4).map selected2540).sum=13771366384 := by
  decide +kernel

private theorem paid2540_16 : (∑ i∈Ico 0 16,selected2540 i)=72918074916 :=
  @UnitPairs282.append_credit selected2540 0 12 4 59146708532 13771366384 (by decide) paid2540_12 chunk2540_12

private theorem chunk2540_16 : ((List.range' 16 4).map selected2540).sum=11284339414 := by
  decide +kernel

private theorem paid2540_20 : (∑ i∈Ico 0 20,selected2540 i)=84202414330 :=
  @UnitPairs282.append_credit selected2540 0 16 4 72918074916 11284339414 (by decide) paid2540_16 chunk2540_16

private theorem chunk2540_20 : ((List.range' 20 4).map selected2540).sum=9070313477 := by
  decide +kernel

private theorem paid2540_24 : (∑ i∈Ico 0 24,selected2540 i)=93272727807 :=
  @UnitPairs282.append_credit selected2540 0 20 4 84202414330 9070313477 (by decide) paid2540_20 chunk2540_20

private theorem chunk2540_24 : ((List.range' 24 4).map selected2540).sum=7118917323 := by
  decide +kernel

private theorem paid2540_28 : (∑ i∈Ico 0 28,selected2540 i)=100391645130 :=
  @UnitPairs282.append_credit selected2540 0 24 4 93272727807 7118917323 (by decide) paid2540_24 chunk2540_24

private theorem chunk2540_28 : ((List.range' 28 4).map selected2540).sum=5420604663 := by
  decide +kernel

private theorem paid2540_32 : (∑ i∈Ico 0 32,selected2540 i)=105812249793 :=
  @UnitPairs282.append_credit selected2540 0 28 4 100391645130 5420604663 (by decide) paid2540_28 chunk2540_28

private theorem chunk2540_32 : ((List.range' 32 4).map selected2540).sum=3967031156 := by
  decide +kernel

private theorem paid2540_36 : (∑ i∈Ico 0 36,selected2540 i)=109779280949 :=
  @UnitPairs282.append_credit selected2540 0 32 4 105812249793 3967031156 (by decide) paid2540_32 chunk2540_32

private theorem chunk2540_36 : ((List.range' 36 4).map selected2540).sum=2750246586 := by
  decide +kernel

private theorem paid2540_40 : (∑ i∈Ico 0 40,selected2540 i)=112529527535 :=
  @UnitPairs282.append_credit selected2540 0 36 4 109779280949 2750246586 (by decide) paid2540_36 chunk2540_36

private theorem chunk2540_40 : ((List.range' 40 4).map selected2540).sum=1763579910 := by
  decide +kernel

private theorem paid2540_44 : (∑ i∈Ico 0 44,selected2540 i)=114293107445 :=
  @UnitPairs282.append_credit selected2540 0 40 4 112529527535 1763579910 (by decide) paid2540_40 chunk2540_40

private theorem chunk2540_44 : ((List.range' 44 4).map selected2540).sum=1000982360 := by
  decide +kernel

private theorem paid2540_48 : (∑ i∈Ico 0 48,selected2540 i)=115294089805 :=
  @UnitPairs282.append_credit selected2540 0 44 4 114293107445 1000982360 (by decide) paid2540_44 chunk2540_44

private theorem chunk2540_48 : ((List.range' 48 4).map selected2540).sum=457140466 := by
  decide +kernel

private theorem paid2540_52 : (∑ i∈Ico 0 52,selected2540 i)=115751230271 :=
  @UnitPairs282.append_credit selected2540 0 48 4 115294089805 457140466 (by decide) paid2540_48 chunk2540_48

private theorem chunk2540_52 : ((List.range' 52 4).map selected2540).sum=127614966 := by
  decide +kernel

private theorem paid2540_56 : (∑ i∈Ico 0 56,selected2540 i)=115878845237 :=
  @UnitPairs282.append_credit selected2540 0 52 4 115751230271 127614966 (by decide) paid2540_52 chunk2540_52

private theorem chunk2540_56 : ((List.range' 56 2).map selected2540).sum=6165344 := by
  decide +kernel

private theorem paid2540_58 : (∑ i∈Ico 0 58,selected2540 i)=115885010581 :=
  @UnitPairs282.append_credit selected2540 0 56 2 115878845237 6165344 (by decide) paid2540_56 chunk2540_56

theorem refund2540 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2540≤((n+1)^2-1)^4) (higher : 2541≤J) :
    (115885010581:ℝ)*1239*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1239 m :=
  @refund_from_read n A 264 2540 2541 J 1239 58 232 115885010581 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2540 2541 1239 58 232 prefix2540
      change (∑ i∈Ico 0 58,selected2540 i) ≤ _ at bound
      rwa [paid2540_58] at bound)

#print axioms refund2540

private def prefix2542 (i : ℕ) : ℕ := #[233, 229, 225, 221, 217, 213, 209, 205, 201, 197, 193, 189, 185, 181, 177, 173, 169, 165, 161, 157, 153, 149, 145, 141, 137, 133, 129, 125, 121, 117, 113, 109, 105, 101, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1][i]?.getD 0
private def selected2542 (i : ℕ) : ℕ := rowCredit 264 2542 2543 1239 (min 233 (prefix2542 i)) i

private theorem chunk2542_0 : ((List.range' 0 4).map selected2542).sum=23189222750 := by
  decide +kernel

private theorem paid2542_4 : (∑ i∈Ico 0 4,selected2542 i)=23189222750 :=
  @UnitPairs282.append_credit selected2542 0 0 4 0 23189222750 (by decide) (by simp only [Ico_self,sum_empty]) chunk2542_0

private theorem chunk2542_4 : ((List.range' 4 4).map selected2542).sum=19793802433 := by
  decide +kernel

private theorem paid2542_8 : (∑ i∈Ico 0 8,selected2542 i)=42983025183 :=
  @UnitPairs282.append_credit selected2542 0 4 4 23189222750 19793802433 (by decide) paid2542_4 chunk2542_4

private theorem chunk2542_8 : ((List.range' 8 4).map selected2542).sum=16709496100 := by
  decide +kernel

private theorem paid2542_12 : (∑ i∈Ico 0 12,selected2542 i)=59692521283 :=
  @UnitPairs282.append_credit selected2542 0 8 4 42983025183 16709496100 (by decide) paid2542_8 chunk2542_8

private theorem chunk2542_12 : ((List.range' 12 4).map selected2542).sum=13922421415 := by
  decide +kernel

private theorem paid2542_16 : (∑ i∈Ico 0 16,selected2542 i)=73614942698 :=
  @UnitPairs282.append_credit selected2542 0 12 4 59692521283 13922421415 (by decide) paid2542_12 chunk2542_12

private theorem chunk2542_16 : ((List.range' 16 4).map selected2542).sum=11420600909 := by
  decide +kernel

private theorem paid2542_20 : (∑ i∈Ico 0 20,selected2542 i)=85035543607 :=
  @UnitPairs282.append_credit selected2542 0 16 4 73614942698 11420600909 (by decide) paid2542_16 chunk2542_16

private theorem chunk2542_20 : ((List.range' 20 4).map selected2542).sum=9192116487 := by
  decide +kernel

private theorem paid2542_24 : (∑ i∈Ico 0 24,selected2542 i)=94227660094 :=
  @UnitPairs282.append_credit selected2542 0 20 4 85035543607 9192116487 (by decide) paid2542_20 chunk2542_20

private theorem chunk2542_24 : ((List.range' 24 4).map selected2542).sum=7226564027 := by
  decide +kernel

private theorem paid2542_28 : (∑ i∈Ico 0 28,selected2542 i)=101454224121 :=
  @UnitPairs282.append_credit selected2542 0 24 4 94227660094 7226564027 (by decide) paid2542_24 chunk2542_24

private theorem chunk2542_28 : ((List.range' 28 4).map selected2542).sum=5514362975 := by
  decide +kernel

private theorem paid2542_32 : (∑ i∈Ico 0 32,selected2542 i)=106968587096 :=
  @UnitPairs282.append_credit selected2542 0 28 4 101454224121 5514362975 (by decide) paid2542_28 chunk2542_28

private theorem chunk2542_32 : ((List.range' 32 4).map selected2542).sum=4047140121 := by
  decide +kernel

private theorem paid2542_36 : (∑ i∈Ico 0 36,selected2542 i)=111015727217 :=
  @UnitPairs282.append_credit selected2542 0 32 4 106968587096 4047140121 (by decide) paid2542_32 chunk2542_32

private theorem chunk2542_36 : ((List.range' 36 4).map selected2542).sum=2816907605 := by
  decide +kernel

private theorem paid2542_40 : (∑ i∈Ico 0 40,selected2542 i)=113832634822 :=
  @UnitPairs282.append_credit selected2542 0 36 4 111015727217 2816907605 (by decide) paid2542_36 chunk2542_36

private theorem chunk2542_40 : ((List.range' 40 4).map selected2542).sum=1816964555 := by
  decide +kernel

private theorem paid2542_44 : (∑ i∈Ico 0 44,selected2542 i)=115649599377 :=
  @UnitPairs282.append_credit selected2542 0 40 4 113832634822 1816964555 (by decide) paid2542_40 chunk2542_40

private theorem chunk2542_44 : ((List.range' 44 4).map selected2542).sum=1041229493 := by
  decide +kernel

private theorem paid2542_48 : (∑ i∈Ico 0 48,selected2542 i)=116690828870 :=
  @UnitPairs282.append_credit selected2542 0 44 4 115649599377 1041229493 (by decide) paid2542_44 chunk2542_44

private theorem chunk2542_48 : ((List.range' 48 4).map selected2542).sum=484352687 := by
  decide +kernel

private theorem paid2542_52 : (∑ i∈Ico 0 52,selected2542 i)=117175181557 :=
  @UnitPairs282.append_credit selected2542 0 48 4 116690828870 484352687 (by decide) paid2542_48 chunk2542_48

private theorem chunk2542_52 : ((List.range' 52 4).map selected2542).sum=141861483 := by
  decide +kernel

private theorem paid2542_56 : (∑ i∈Ico 0 56,selected2542 i)=117317043040 :=
  @UnitPairs282.append_credit selected2542 0 52 4 117175181557 141861483 (by decide) paid2542_52 chunk2542_52

private theorem chunk2542_56 : ((List.range' 56 3).map selected2542).sum=8450623 := by
  decide +kernel

private theorem paid2542_59 : (∑ i∈Ico 0 59,selected2542 i)=117325493663 :=
  @UnitPairs282.append_credit selected2542 0 56 3 117317043040 8450623 (by decide) paid2542_56 chunk2542_56

theorem refund2542 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2542≤((n+1)^2-1)^4) (higher : 2543≤J) :
    (117325493663:ℝ)*1239*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1239 m :=
  @refund_from_read n A 264 2542 2543 J 1239 59 233 117325493663 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2542 2543 1239 59 233 prefix2542
      change (∑ i∈Ico 0 59,selected2542 i) ≤ _ at bound
      rwa [paid2542_59] at bound)

#print axioms refund2542

private def prefix2544 (i : ℕ) : ℕ := #[234, 230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 14, 10, 6, 2][i]?.getD 0
private def selected2544 (i : ℕ) : ℕ := rowCredit 264 2544 2545 1239 (min 234 (prefix2544 i)) i

private theorem chunk2544_0 : ((List.range' 0 4).map selected2544).sum=23387756035 := by
  decide +kernel

private theorem paid2544_4 : (∑ i∈Ico 0 4,selected2544 i)=23387756035 :=
  @UnitPairs282.append_credit selected2544 0 0 4 0 23387756035 (by decide) (by simp only [Ico_self,sum_empty]) chunk2544_0

private theorem chunk2544_4 : ((List.range' 4 4).map selected2544).sum=19976329092 := by
  decide +kernel

private theorem paid2544_8 : (∑ i∈Ico 0 8,selected2544 i)=43364085127 :=
  @UnitPairs282.append_credit selected2544 0 4 4 23387756035 19976329092 (by decide) paid2544_4 chunk2544_4

private theorem chunk2544_8 : ((List.range' 8 4).map selected2544).sum=16876456471 := by
  decide +kernel

private theorem paid2544_12 : (∑ i∈Ico 0 12,selected2544 i)=60240541598 :=
  @UnitPairs282.append_credit selected2544 0 8 4 43364085127 16876456471 (by decide) paid2544_8 chunk2544_8

private theorem chunk2544_12 : ((List.range' 12 4).map selected2544).sum=14074217611 := by
  decide +kernel

private theorem paid2544_16 : (∑ i∈Ico 0 16,selected2544 i)=74314759209 :=
  @UnitPairs282.append_credit selected2544 0 12 4 60240541598 14074217611 (by decide) paid2544_12 chunk2544_12

private theorem chunk2544_16 : ((List.range' 16 4).map selected2544).sum=11557606552 := by
  decide +kernel

private theorem paid2544_20 : (∑ i∈Ico 0 20,selected2544 i)=85872365761 :=
  @UnitPairs282.append_credit selected2544 0 16 4 74314759209 11557606552 (by decide) paid2544_16 chunk2544_16

private theorem chunk2544_20 : ((List.range' 20 4).map selected2544).sum=9314666962 := by
  decide +kernel

private theorem paid2544_24 : (∑ i∈Ico 0 24,selected2544 i)=95187032723 :=
  @UnitPairs282.append_credit selected2544 0 20 4 85872365761 9314666962 (by decide) paid2544_20 chunk2544_20

private theorem chunk2544_24 : ((List.range' 24 4).map selected2544).sum=7334961865 := by
  decide +kernel

private theorem paid2544_28 : (∑ i∈Ico 0 28,selected2544 i)=102521994588 :=
  @UnitPairs282.append_credit selected2544 0 24 4 95187032723 7334961865 (by decide) paid2544_24 chunk2544_24

private theorem chunk2544_28 : ((List.range' 28 4).map selected2544).sum=5608876511 := by
  decide +kernel

private theorem paid2544_32 : (∑ i∈Ico 0 32,selected2544 i)=108130871099 :=
  @UnitPairs282.append_credit selected2544 0 28 4 102521994588 5608876511 (by decide) paid2544_28 chunk2544_28

private theorem chunk2544_32 : ((List.range' 32 4).map selected2544).sum=4128008956 := by
  decide +kernel

private theorem paid2544_36 : (∑ i∈Ico 0 36,selected2544 i)=112258880055 :=
  @UnitPairs282.append_credit selected2544 0 32 4 108130871099 4128008956 (by decide) paid2544_32 chunk2544_32

private theorem chunk2544_36 : ((List.range' 36 4).map selected2544).sum=2884333723 := by
  decide +kernel

private theorem paid2544_40 : (∑ i∈Ico 0 40,selected2544 i)=115143213778 :=
  @UnitPairs282.append_credit selected2544 0 36 4 112258880055 2884333723 (by decide) paid2544_36 chunk2544_36

private theorem chunk2544_40 : ((List.range' 40 4).map selected2544).sum=1871120308 := by
  decide +kernel

private theorem paid2544_44 : (∑ i∈Ico 0 44,selected2544 i)=117014334086 :=
  @UnitPairs282.append_credit selected2544 0 40 4 115143213778 1871120308 (by decide) paid2544_40 chunk2544_40

private theorem chunk2544_44 : ((List.range' 44 4).map selected2544).sum=1082254570 := by
  decide +kernel

private theorem paid2544_48 : (∑ i∈Ico 0 48,selected2544 i)=118096588656 :=
  @UnitPairs282.append_credit selected2544 0 44 4 117014334086 1082254570 (by decide) paid2544_44 chunk2544_44

private theorem chunk2544_48 : ((List.range' 48 4).map selected2544).sum=512350631 := by
  decide +kernel

private theorem paid2544_52 : (∑ i∈Ico 0 52,selected2544 i)=118608939287 :=
  @UnitPairs282.append_credit selected2544 0 48 4 118096588656 512350631 (by decide) paid2544_48 chunk2544_48

private theorem chunk2544_52 : ((List.range' 52 4).map selected2544).sum=156902644 := by
  decide +kernel

private theorem paid2544_56 : (∑ i∈Ico 0 56,selected2544 i)=118765841931 :=
  @UnitPairs282.append_credit selected2544 0 52 4 118608939287 156902644 (by decide) paid2544_52 chunk2544_52

private theorem chunk2544_56 : ((List.range' 56 3).map selected2544).sum=11250267 := by
  decide +kernel

private theorem paid2544_59 : (∑ i∈Ico 0 59,selected2544 i)=118777092198 :=
  @UnitPairs282.append_credit selected2544 0 56 3 118765841931 11250267 (by decide) paid2544_56 chunk2544_56

theorem refund2544 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2544≤((n+1)^2-1)^4) (higher : 2545≤J) :
    (118777092198:ℝ)*1239*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1239 m :=
  @refund_from_read n A 264 2544 2545 J 1239 59 234 118777092198 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2544 2545 1239 59 234 prefix2544
      change (∑ i∈Ico 0 59,selected2544 i) ≤ _ at bound
      rwa [paid2544_59] at bound)

#print axioms refund2544

end OppermannP2.D9Terminal.H635Wide
