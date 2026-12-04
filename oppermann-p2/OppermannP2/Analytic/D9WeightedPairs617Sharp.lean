import OppermannP2.Analytic.D9UnitPairsEarly

/-! Sparse unit cofactor refunds for a weighted opening. -/

namespace OppermannP2.D9Terminal.H617Sharp

open Finset SievePointwise FineD9 UnitPairsEarly
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2468 (i : ℕ) : ℕ := #[228, 224, 220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4][i]?.getD 0
private def selected2468 (i : ℕ) : ℕ := rowCredit 256 2468 2469 1208 (min 228 (prefix2468 i)) i

private theorem chunk2468_0 : ((List.range' 0 4).map selected2468).sum=23900106043 := by
  decide +kernel

private theorem paid2468_4 : (∑ i∈Ico 0 4,selected2468 i)=23900106043 :=
  @UnitPairs282.append_credit selected2468 0 0 4 0 23900106043 (by decide) (by simp only [Ico_self,sum_empty]) chunk2468_0

private theorem chunk2468_4 : ((List.range' 4 4).map selected2468).sum=20322975914 := by
  decide +kernel

private theorem paid2468_8 : (∑ i∈Ico 0 8,selected2468 i)=44223081957 :=
  @UnitPairs282.append_credit selected2468 0 4 4 23900106043 20322975914 (by decide) paid2468_4 chunk2468_4

private theorem chunk2468_8 : ((List.range' 8 4).map selected2468).sum=17081516408 := by
  decide +kernel

private theorem paid2468_12 : (∑ i∈Ico 0 12,selected2468 i)=61304598365 :=
  @UnitPairs282.append_credit selected2468 0 8 4 44223081957 17081516408 (by decide) paid2468_8 chunk2468_8

private theorem chunk2468_12 : ((List.range' 12 4).map selected2468).sum=14161334947 := by
  decide +kernel

private theorem paid2468_16 : (∑ i∈Ico 0 16,selected2468 i)=75465933312 :=
  @UnitPairs282.append_credit selected2468 0 12 4 61304598365 14161334947 (by decide) paid2468_12 chunk2468_12

private theorem chunk2468_16 : ((List.range' 16 4).map selected2468).sum=11547807783 := by
  decide +kernel

private theorem paid2468_20 : (∑ i∈Ico 0 20,selected2468 i)=87013741095 :=
  @UnitPairs282.append_credit selected2468 0 16 4 75465933312 11547807783 (by decide) paid2468_16 chunk2468_16

private theorem chunk2468_20 : ((List.range' 20 4).map selected2468).sum=9228121260 := by
  decide +kernel

private theorem paid2468_24 : (∑ i∈Ico 0 24,selected2468 i)=96241862355 :=
  @UnitPairs282.append_credit selected2468 0 20 4 87013741095 9228121260 (by decide) paid2468_20 chunk2468_20

private theorem chunk2468_24 : ((List.range' 24 4).map selected2468).sum=7191104406 := by
  decide +kernel

private theorem paid2468_28 : (∑ i∈Ico 0 28,selected2468 i)=103432966761 :=
  @UnitPairs282.append_credit selected2468 0 24 4 96241862355 7191104406 (by decide) paid2468_24 chunk2468_24

private theorem chunk2468_28 : ((List.range' 28 4).map selected2468).sum=5425985521 := by
  decide +kernel

private theorem paid2468_32 : (∑ i∈Ico 0 32,selected2468 i)=108858952282 :=
  @UnitPairs282.append_credit selected2468 0 28 4 103432966761 5425985521 (by decide) paid2468_28 chunk2468_28

private theorem chunk2468_32 : ((List.range' 32 4).map selected2468).sum=3923378149 := by
  decide +kernel

private theorem paid2468_36 : (∑ i∈Ico 0 36,selected2468 i)=112782330431 :=
  @UnitPairs282.append_credit selected2468 0 32 4 108858952282 3923378149 (by decide) paid2468_32 chunk2468_32

private theorem chunk2468_36 : ((List.range' 36 4).map selected2468).sum=2674800482 := by
  decide +kernel

private theorem paid2468_40 : (∑ i∈Ico 0 40,selected2468 i)=115457130913 :=
  @UnitPairs282.append_credit selected2468 0 36 4 112782330431 2674800482 (by decide) paid2468_36 chunk2468_36

private theorem chunk2468_40 : ((List.range' 40 4).map selected2468).sum=1672854807 := by
  decide +kernel

private theorem paid2468_44 : (∑ i∈Ico 0 44,selected2468 i)=117129985720 :=
  @UnitPairs282.append_credit selected2468 0 40 4 115457130913 1672854807 (by decide) paid2468_40 chunk2468_40

private theorem chunk2468_44 : ((List.range' 44 4).map selected2468).sum=910837156 := by
  decide +kernel

private theorem paid2468_48 : (∑ i∈Ico 0 48,selected2468 i)=118040822876 :=
  @UnitPairs282.append_credit selected2468 0 44 4 117129985720 910837156 (by decide) paid2468_44 chunk2468_44

private theorem chunk2468_48 : ((List.range' 48 4).map selected2468).sum=383135945 := by
  decide +kernel

private theorem paid2468_52 : (∑ i∈Ico 0 52,selected2468 i)=118423958821 :=
  @UnitPairs282.append_credit selected2468 0 48 4 118040822876 383135945 (by decide) paid2468_48 chunk2468_48

private theorem chunk2468_52 : ((List.range' 52 4).map selected2468).sum=84906361 := by
  decide +kernel

private theorem paid2468_56 : (∑ i∈Ico 0 56,selected2468 i)=118508865182 :=
  @UnitPairs282.append_credit selected2468 0 52 4 118423958821 84906361 (by decide) paid2468_52 chunk2468_52

private theorem chunk2468_56 : ((List.range' 56 1).map selected2468).sum=1128173 := by
  decide +kernel

private theorem paid2468_57 : (∑ i∈Ico 0 57,selected2468 i)=118509993355 :=
  @UnitPairs282.append_credit selected2468 0 56 1 118508865182 1128173 (by decide) paid2468_56 chunk2468_56

theorem refund2468 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2468≤((n+1)^2-1)^4) (higher : 2469≤J) :
    (118509993355:ℝ)*1208*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1208 m :=
  @refund_from_read n A 256 2468 2469 J 1208 57 228 118509993355 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2468 2469 1208 57 228 prefix2468
      change (∑ i∈Ico 0 57,selected2468 i) ≤ _ at bound
      rwa [paid2468_57] at bound)

#print axioms refund2468

private def prefix2472 (i : ℕ) : ℕ := #[230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 14, 10, 6, 2][i]?.getD 0
private def selected2472 (i : ℕ) : ℕ := rowCredit 256 2472 2473 1208 (min 230 (prefix2472 i)) i

private theorem chunk2472_0 : ((List.range' 0 4).map selected2472).sum=24320233801 := by
  decide +kernel

private theorem paid2472_4 : (∑ i∈Ico 0 4,selected2472 i)=24320233801 :=
  @UnitPairs282.append_credit selected2472 0 0 4 0 24320233801 (by decide) (by simp only [Ico_self,sum_empty]) chunk2472_0

private theorem chunk2472_4 : ((List.range' 4 4).map selected2472).sum=20708429312 := by
  decide +kernel

private theorem paid2472_8 : (∑ i∈Ico 0 8,selected2472 i)=45028663113 :=
  @UnitPairs282.append_credit selected2472 0 4 4 24320233801 20708429312 (by decide) paid2472_4 chunk2472_4

private theorem chunk2472_8 : ((List.range' 8 4).map selected2472).sum=17433283316 := by
  decide +kernel

private theorem paid2472_12 : (∑ i∈Ico 0 12,selected2472 i)=62461946429 :=
  @UnitPairs282.append_credit selected2472 0 8 4 45028663113 17433283316 (by decide) paid2472_8 chunk2472_8

private theorem chunk2472_12 : ((List.range' 12 4).map selected2472).sum=14480339051 := by
  decide +kernel

private theorem paid2472_16 : (∑ i∈Ico 0 16,selected2472 i)=76942285480 :=
  @UnitPairs282.append_credit selected2472 0 12 4 62461946429 14480339051 (by decide) paid2472_12 chunk2472_12

private theorem chunk2472_16 : ((List.range' 16 4).map selected2472).sum=11834880682 := by
  decide +kernel

private theorem paid2472_20 : (∑ i∈Ico 0 20,selected2472 i)=88777166162 :=
  @UnitPairs282.append_credit selected2472 0 16 4 76942285480 11834880682 (by decide) paid2472_16 chunk2472_16

private theorem chunk2472_20 : ((List.range' 20 4).map selected2472).sum=9484013296 := by
  decide +kernel

private theorem paid2472_24 : (∑ i∈Ico 0 24,selected2472 i)=98261179458 :=
  @UnitPairs282.append_credit selected2472 0 20 4 88777166162 9484013296 (by decide) paid2472_20 chunk2472_20

private theorem chunk2472_24 : ((List.range' 24 4).map selected2472).sum=7416500733 := by
  decide +kernel

private theorem paid2472_28 : (∑ i∈Ico 0 28,selected2472 i)=105677680191 :=
  @UnitPairs282.append_credit selected2472 0 24 4 98261179458 7416500733 (by decide) paid2472_24 chunk2472_24

private theorem chunk2472_28 : ((List.range' 28 4).map selected2472).sum=5621489038 := by
  decide +kernel

private theorem paid2472_32 : (∑ i∈Ico 0 32,selected2472 i)=111299169229 :=
  @UnitPairs282.append_credit selected2472 0 28 4 105677680191 5621489038 (by decide) paid2472_28 chunk2472_28

private theorem chunk2472_32 : ((List.range' 32 4).map selected2472).sum=4089518395 := by
  decide +kernel

private theorem paid2472_36 : (∑ i∈Ico 0 36,selected2472 i)=115388687624 :=
  @UnitPairs282.append_credit selected2472 0 32 4 111299169229 4089518395 (by decide) paid2472_32 chunk2472_32

private theorem chunk2472_36 : ((List.range' 36 4).map selected2472).sum=2812030941 := by
  decide +kernel

private theorem paid2472_40 : (∑ i∈Ico 0 40,selected2472 i)=118200718565 :=
  @UnitPairs282.append_credit selected2472 0 36 4 115388687624 2812030941 (by decide) paid2472_36 chunk2472_36

private theorem chunk2472_40 : ((List.range' 40 4).map selected2472).sum=1781559878 := by
  decide +kernel

private theorem paid2472_44 : (∑ i∈Ico 0 44,selected2472 i)=119982278443 :=
  @UnitPairs282.append_credit selected2472 0 40 4 118200718565 1781559878 (by decide) paid2472_40 chunk2472_40

private theorem chunk2472_44 : ((List.range' 44 4).map selected2472).sum=991318466 := by
  decide +kernel

private theorem paid2472_48 : (∑ i∈Ico 0 48,selected2472 i)=120973596909 :=
  @UnitPairs282.append_credit selected2472 0 44 4 119982278443 991318466 (by decide) paid2472_44 chunk2472_44

private theorem chunk2472_48 : ((List.range' 48 4).map selected2472).sum=435622569 := by
  decide +kernel

private theorem paid2472_52 : (∑ i∈Ico 0 52,selected2472 i)=121409219478 :=
  @UnitPairs282.append_credit selected2472 0 48 4 120973596909 435622569 (by decide) paid2472_48 chunk2472_48

private theorem chunk2472_52 : ((List.range' 52 4).map selected2472).sum=109547665 := by
  decide +kernel

private theorem paid2472_56 : (∑ i∈Ico 0 56,selected2472 i)=121518767143 :=
  @UnitPairs282.append_credit selected2472 0 52 4 121409219478 109547665 (by decide) paid2472_52 chunk2472_52

private theorem chunk2472_56 : ((List.range' 56 2).map selected2472).sum=3117897 := by
  decide +kernel

private theorem paid2472_58 : (∑ i∈Ico 0 58,selected2472 i)=121521885040 :=
  @UnitPairs282.append_credit selected2472 0 56 2 121518767143 3117897 (by decide) paid2472_56 chunk2472_56

theorem refund2472 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2472≤((n+1)^2-1)^4) (higher : 2473≤J) :
    (121521885040:ℝ)*1208*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1208 m :=
  @refund_from_read n A 256 2472 2473 J 1208 58 230 121521885040 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2472 2473 1208 58 230 prefix2472
      change (∑ i∈Ico 0 58,selected2472 i) ≤ _ at bound
      rwa [paid2472_58] at bound)

#print axioms refund2472

private def prefix2476 (i : ℕ) : ℕ := #[232, 228, 224, 220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4][i]?.getD 0
private def selected2476 (i : ℕ) : ℕ := rowCredit 256 2476 2477 1208 (min 232 (prefix2476 i)) i

private theorem chunk2476_0 : ((List.range' 0 4).map selected2476).sum=24743525654 := by
  decide +kernel

private theorem paid2476_4 : (∑ i∈Ico 0 4,selected2476 i)=24743525654 :=
  @UnitPairs282.append_credit selected2476 0 0 4 0 24743525654 (by decide) (by simp only [Ico_self,sum_empty]) chunk2476_0

private theorem chunk2476_4 : ((List.range' 4 4).map selected2476).sum=21097056654 := by
  decide +kernel

private theorem paid2476_8 : (∑ i∈Ico 0 8,selected2476 i)=45840582308 :=
  @UnitPairs282.append_credit selected2476 0 4 4 24743525654 21097056654 (by decide) paid2476_4 chunk2476_4

private theorem chunk2476_8 : ((List.range' 8 4).map selected2476).sum=17788234522 := by
  decide +kernel

private theorem paid2476_12 : (∑ i∈Ico 0 12,selected2476 i)=63628816830 :=
  @UnitPairs282.append_credit selected2476 0 8 4 45840582308 17788234522 (by decide) paid2476_8 chunk2476_8

private theorem chunk2476_12 : ((List.range' 12 4).map selected2476).sum=14802538642 := by
  decide +kernel

private theorem paid2476_16 : (∑ i∈Ico 0 16,selected2476 i)=78431355472 :=
  @UnitPairs282.append_credit selected2476 0 12 4 63628816830 14802538642 (by decide) paid2476_12 chunk2476_12

private theorem chunk2476_16 : ((List.range' 16 4).map selected2476).sum=12125161208 := by
  decide +kernel

private theorem paid2476_20 : (∑ i∈Ico 0 20,selected2476 i)=90556516680 :=
  @UnitPairs282.append_credit selected2476 0 16 4 78431355472 12125161208 (by decide) paid2476_16 chunk2476_16

private theorem chunk2476_20 : ((List.range' 20 4).map selected2476).sum=9743126345 := by
  decide +kernel

private theorem paid2476_24 : (∑ i∈Ico 0 24,selected2476 i)=100299643025 :=
  @UnitPairs282.append_credit selected2476 0 20 4 90556516680 9743126345 (by decide) paid2476_20 chunk2476_20

private theorem chunk2476_24 : ((List.range' 24 4).map selected2476).sum=7645133143 := by
  decide +kernel

private theorem paid2476_28 : (∑ i∈Ico 0 28,selected2476 i)=107944776168 :=
  @UnitPairs282.append_credit selected2476 0 24 4 100299643025 7645133143 (by decide) paid2476_24 chunk2476_24

private theorem chunk2476_28 : ((List.range' 28 4).map selected2476).sum=5820245620 := by
  decide +kernel

private theorem paid2476_32 : (∑ i∈Ico 0 32,selected2476 i)=113765021788 :=
  @UnitPairs282.append_credit selected2476 0 28 4 107944776168 5820245620 (by decide) paid2476_28 chunk2476_28

private theorem chunk2476_32 : ((List.range' 32 4).map selected2476).sum=4258931050 := by
  decide +kernel

private theorem paid2476_36 : (∑ i∈Ico 0 36,selected2476 i)=118023952838 :=
  @UnitPairs282.append_credit selected2476 0 32 4 113765021788 4258931050 (by decide) paid2476_32 chunk2476_32

private theorem chunk2476_36 : ((List.range' 36 4).map selected2476).sum=2952555847 := by
  decide +kernel

private theorem paid2476_40 : (∑ i∈Ico 0 40,selected2476 i)=120976508685 :=
  @UnitPairs282.append_credit selected2476 0 36 4 118023952838 2952555847 (by decide) paid2476_36 chunk2476_36

private theorem chunk2476_40 : ((List.range' 40 4).map selected2476).sum=1893584726 := by
  decide +kernel

private theorem paid2476_44 : (∑ i∈Ico 0 44,selected2476 i)=122870093411 :=
  @UnitPairs282.append_credit selected2476 0 40 4 120976508685 1893584726 (by decide) paid2476_40 chunk2476_40

private theorem chunk2476_44 : ((List.range' 44 4).map selected2476).sum=1075148526 := by
  decide +kernel

private theorem paid2476_48 : (∑ i∈Ico 0 48,selected2476 i)=123945241937 :=
  @UnitPairs282.append_credit selected2476 0 44 4 122870093411 1075148526 (by decide) paid2476_44 chunk2476_44

private theorem chunk2476_48 : ((List.range' 48 4).map selected2476).sum=491491261 := by
  decide +kernel

private theorem paid2476_52 : (∑ i∈Ico 0 52,selected2476 i)=124436733198 :=
  @UnitPairs282.append_credit selected2476 0 48 4 123945241937 491491261 (by decide) paid2476_48 chunk2476_48

private theorem chunk2476_52 : ((List.range' 52 4).map selected2476).sum=137609426 := by
  decide +kernel

private theorem paid2476_56 : (∑ i∈Ico 0 56,selected2476 i)=124574342624 :=
  @UnitPairs282.append_credit selected2476 0 52 4 124436733198 137609426 (by decide) paid2476_52 chunk2476_52

private theorem chunk2476_56 : ((List.range' 56 2).map selected2476).sum=6746494 := by
  decide +kernel

private theorem paid2476_58 : (∑ i∈Ico 0 58,selected2476 i)=124581089118 :=
  @UnitPairs282.append_credit selected2476 0 56 2 124574342624 6746494 (by decide) paid2476_56 chunk2476_56

theorem refund2476 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2476≤((n+1)^2-1)^4) (higher : 2477≤J) :
    (124581089118:ℝ)*1208*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1208 m :=
  @refund_from_read n A 256 2476 2477 J 1208 58 232 124581089118 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2476 2477 1208 58 232 prefix2476
      change (∑ i∈Ico 0 58,selected2476 i) ≤ _ at bound
      rwa [paid2476_58] at bound)

#print axioms refund2476

private def prefix2478 (i : ℕ) : ℕ := #[233, 229, 225, 221, 217, 213, 209, 205, 201, 197, 193, 189, 185, 181, 177, 173, 169, 165, 161, 157, 153, 149, 145, 141, 137, 133, 129, 125, 121, 117, 113, 109, 105, 101, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1][i]?.getD 0
private def selected2478 (i : ℕ) : ℕ := rowCredit 256 2478 2479 1208 (min 233 (prefix2478 i)) i

private theorem chunk2478_0 : ((List.range' 0 4).map selected2478).sum=24956353261 := by
  decide +kernel

private theorem paid2478_4 : (∑ i∈Ico 0 4,selected2478 i)=24956353261 :=
  @UnitPairs282.append_credit selected2478 0 0 4 0 24956353261 (by decide) (by simp only [Ico_self,sum_empty]) chunk2478_0

private theorem chunk2478_4 : ((List.range' 4 4).map selected2478).sum=21292555851 := by
  decide +kernel

private theorem paid2478_8 : (∑ i∈Ico 0 8,selected2478 i)=46248909112 :=
  @UnitPairs282.append_credit selected2478 0 4 4 24956353261 21292555851 (by decide) paid2478_4 chunk2478_4

private theorem chunk2478_8 : ((List.range' 8 4).map selected2478).sum=17966899628 := by
  decide +kernel

private theorem paid2478_12 : (∑ i∈Ico 0 12,selected2478 i)=64215808740 :=
  @UnitPairs282.append_credit selected2478 0 8 4 46248909112 17966899628 (by decide) paid2478_8 chunk2478_8

private theorem chunk2478_12 : ((List.range' 12 4).map selected2478).sum=14964832223 := by
  decide +kernel

private theorem paid2478_16 : (∑ i∈Ico 0 16,selected2478 i)=79180640963 :=
  @UnitPairs282.append_credit selected2478 0 12 4 64215808740 14964832223 (by decide) paid2478_12 chunk2478_12

private theorem chunk2478_16 : ((List.range' 16 4).map selected2478).sum=12271499952 := by
  decide +kernel

private theorem paid2478_20 : (∑ i∈Ico 0 20,selected2478 i)=91452140915 :=
  @UnitPairs282.append_credit selected2478 0 16 4 79180640963 12271499952 (by decide) paid2478_16 chunk2478_16

private theorem chunk2478_20 : ((List.range' 20 4).map selected2478).sum=9873886511 := by
  decide +kernel

private theorem paid2478_24 : (∑ i∈Ico 0 24,selected2478 i)=101326027426 :=
  @UnitPairs282.append_credit selected2478 0 20 4 91452140915 9873886511 (by decide) paid2478_20 chunk2478_20

private theorem chunk2478_24 : ((List.range' 24 4).map selected2478).sum=7760658720 := by
  decide +kernel

private theorem paid2478_28 : (∑ i∈Ico 0 28,selected2478 i)=109086686146 :=
  @UnitPairs282.append_credit selected2478 0 24 4 101326027426 7760658720 (by decide) paid2478_24 chunk2478_24

private theorem chunk2478_28 : ((List.range' 28 4).map selected2478).sum=5920839781 := by
  decide +kernel

private theorem paid2478_32 : (∑ i∈Ico 0 32,selected2478 i)=115007525927 :=
  @UnitPairs282.append_credit selected2478 0 28 4 109086686146 5920839781 (by decide) paid2478_28 chunk2478_28

private theorem chunk2478_32 : ((List.range' 32 4).map selected2478).sum=4344860594 := by
  decide +kernel

private theorem paid2478_36 : (∑ i∈Ico 0 36,selected2478 i)=119352386521 :=
  @UnitPairs282.append_credit selected2478 0 32 4 115007525927 4344860594 (by decide) paid2478_32 chunk2478_32

private theorem chunk2478_36 : ((List.range' 36 4).map selected2478).sum=3024049854 := by
  decide +kernel

private theorem paid2478_40 : (∑ i∈Ico 0 40,selected2478 i)=122376436375 :=
  @UnitPairs282.append_credit selected2478 0 36 4 119352386521 3024049854 (by decide) paid2478_36 chunk2478_36

private theorem chunk2478_40 : ((List.range' 40 4).map selected2478).sum=1950838261 := by
  decide +kernel

private theorem paid2478_44 : (∑ i∈Ico 0 44,selected2478 i)=124327274636 :=
  @UnitPairs282.append_credit selected2478 0 40 4 122376436375 1950838261 (by decide) paid2478_40 chunk2478_40

private theorem chunk2478_44 : ((List.range' 44 4).map selected2478).sum=1118315637 := by
  decide +kernel

private theorem paid2478_48 : (∑ i∈Ico 0 48,selected2478 i)=125445590273 :=
  @UnitPairs282.append_credit selected2478 0 44 4 124327274636 1118315637 (by decide) paid2478_44 chunk2478_44

private theorem chunk2478_48 : ((List.range' 48 4).map selected2478).sum=520690233 := by
  decide +kernel

private theorem paid2478_52 : (∑ i∈Ico 0 52,selected2478 i)=125966280506 :=
  @UnitPairs282.append_credit selected2478 0 48 4 125445590273 520690233 (by decide) paid2478_48 chunk2478_48

private theorem chunk2478_52 : ((List.range' 52 4).map selected2478).sum=152919360 := by
  decide +kernel

private theorem paid2478_56 : (∑ i∈Ico 0 56,selected2478 i)=126119199866 :=
  @UnitPairs282.append_credit selected2478 0 52 4 125966280506 152919360 (by decide) paid2478_52 chunk2478_52

private theorem chunk2478_56 : ((List.range' 56 3).map selected2478).sum=9226329 := by
  decide +kernel

private theorem paid2478_59 : (∑ i∈Ico 0 59,selected2478 i)=126128426195 :=
  @UnitPairs282.append_credit selected2478 0 56 3 126119199866 9226329 (by decide) paid2478_56 chunk2478_56

theorem refund2478 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2478≤((n+1)^2-1)^4) (higher : 2479≤J) :
    (126128426195:ℝ)*1208*halfTableVolume n 256 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund (J:ℝ) 1208 m :=
  @refund_from_read n A 256 2478 2479 J 1208 59 233 126128426195 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 256 2478 2479 1208 59 233 prefix2478
      change (∑ i∈Ico 0 59,selected2478 i) ≤ _ at bound
      rwa [paid2478_59] at bound)

#print axioms refund2478

end OppermannP2.D9Terminal.H617Sharp
