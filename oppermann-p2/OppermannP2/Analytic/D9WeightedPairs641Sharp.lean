import OppermannP2.Analytic.D9UnitPairsEarly

/-! Sparse unit cofactor refunds for a weighted opening. -/

namespace OppermannP2.D9Terminal.H641Sharp

open Finset SievePointwise FineD9 UnitPairsEarly
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2565 (i : ℕ) : ℕ := #[244, 240, 236, 232, 228, 224, 220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4][i]?.getD 0
private def selected2565 (i : ℕ) : ℕ := rowCredit 264 2565 2566 1254 (min 244 (prefix2565 i)) i

private theorem chunk2565_0 : ((List.range' 0 4).map selected2565).sum=24616622513 := by
  decide +kernel

private theorem paid2565_4 : (∑ i∈Ico 0 4,selected2565 i)=24616622513 :=
  @UnitPairs282.append_credit selected2565 0 0 4 0 24616622513 (by decide) (by simp only [Ico_self,sum_empty]) chunk2565_0

private theorem chunk2565_4 : ((List.range' 4 4).map selected2565).sum=21155615239 := by
  decide +kernel

private theorem paid2565_8 : (∑ i∈Ico 0 8,selected2565 i)=45772237752 :=
  @UnitPairs282.append_credit selected2565 0 4 4 24616622513 21155615239 (by decide) paid2565_4 chunk2565_4

private theorem chunk2565_8 : ((List.range' 8 4).map selected2565).sum=18001131500 := by
  decide +kernel

private theorem paid2565_12 : (∑ i∈Ico 0 12,selected2565 i)=63773369252 :=
  @UnitPairs282.append_credit selected2565 0 8 4 45772237752 18001131500 (by decide) paid2565_8 chunk2565_8

private theorem chunk2565_12 : ((List.range' 12 4).map selected2565).sum=15139258280 := by
  decide +kernel

private theorem paid2565_16 : (∑ i∈Ico 0 16,selected2565 i)=78912627532 :=
  @UnitPairs282.append_credit selected2565 0 12 4 63773369252 15139258280 (by decide) paid2565_12 chunk2565_12

private theorem chunk2565_16 : ((List.range' 16 4).map selected2565).sum=12558036275 := by
  decide +kernel

private theorem paid2565_20 : (∑ i∈Ico 0 20,selected2565 i)=91470663807 :=
  @UnitPairs282.append_credit selected2565 0 16 4 78912627532 12558036275 (by decide) paid2565_16 chunk2565_16

private theorem chunk2565_20 : ((List.range' 20 4).map selected2565).sum=10245460361 := by
  decide +kernel

private theorem paid2565_24 : (∑ i∈Ico 0 24,selected2565 i)=101716124168 :=
  @UnitPairs282.append_credit selected2565 0 20 4 91470663807 10245460361 (by decide) paid2565_20 chunk2565_20

private theorem chunk2565_24 : ((List.range' 24 4).map selected2565).sum=8191052985 := by
  decide +kernel

private theorem paid2565_28 : (∑ i∈Ico 0 28,selected2565 i)=109907177153 :=
  @UnitPairs282.append_credit selected2565 0 24 4 101716124168 8191052985 (by decide) paid2565_24 chunk2565_24

private theorem chunk2565_28 : ((List.range' 28 4).map selected2565).sum=6385121329 := by
  decide +kernel

private theorem paid2565_32 : (∑ i∈Ico 0 32,selected2565 i)=116292298482 :=
  @UnitPairs282.append_credit selected2565 0 28 4 109907177153 6385121329 (by decide) paid2565_28 chunk2565_28

private theorem chunk2565_32 : ((List.range' 32 4).map selected2565).sum=4819204683 := by
  decide +kernel

private theorem paid2565_36 : (∑ i∈Ico 0 36,selected2565 i)=121111503165 :=
  @UnitPairs282.append_credit selected2565 0 32 4 116292298482 4819204683 (by decide) paid2565_32 chunk2565_32

private theorem chunk2565_36 : ((List.range' 36 4).map selected2565).sum=3485118747 := by
  decide +kernel

private theorem paid2565_40 : (∑ i∈Ico 0 40,selected2565 i)=124596621912 :=
  @UnitPairs282.append_credit selected2565 0 36 4 121111503165 3485118747 (by decide) paid2565_36 chunk2565_36

private theorem chunk2565_40 : ((List.range' 40 4).map selected2565).sum=2376015883 := by
  decide +kernel

private theorem paid2565_44 : (∑ i∈Ico 0 44,selected2565 i)=126972637795 :=
  @UnitPairs282.append_credit selected2565 0 40 4 124596621912 2376015883 (by decide) paid2565_40 chunk2565_40

private theorem chunk2565_44 : ((List.range' 44 4).map selected2565).sum=1485617501 := by
  decide +kernel

private theorem paid2565_48 : (∑ i∈Ico 0 48,selected2565 i)=128458255296 :=
  @UnitPairs282.append_credit selected2565 0 44 4 126972637795 1485617501 (by decide) paid2565_44 chunk2565_44

private theorem chunk2565_48 : ((List.range' 48 4).map selected2565).sum=808315128 := by
  decide +kernel

private theorem paid2565_52 : (∑ i∈Ico 0 52,selected2565 i)=129266570424 :=
  @UnitPairs282.append_credit selected2565 0 48 4 128458255296 808315128 (by decide) paid2565_48 chunk2565_48

private theorem chunk2565_52 : ((List.range' 52 4).map selected2565).sum=339385378 := by
  decide +kernel

private theorem paid2565_56 : (∑ i∈Ico 0 56,selected2565 i)=129605955802 :=
  @UnitPairs282.append_credit selected2565 0 52 4 129266570424 339385378 (by decide) paid2565_52 chunk2565_52

private theorem chunk2565_56 : ((List.range' 56 4).map selected2565).sum=74740947 := by
  decide +kernel

private theorem paid2565_60 : (∑ i∈Ico 0 60,selected2565 i)=129680696749 :=
  @UnitPairs282.append_credit selected2565 0 56 4 129605955802 74740947 (by decide) paid2565_56 chunk2565_56

private theorem chunk2565_60 : ((List.range' 60 1).map selected2565).sum=944676 := by
  decide +kernel

private theorem paid2565_61 : (∑ i∈Ico 0 61,selected2565 i)=129681641425 :=
  @UnitPairs282.append_credit selected2565 0 60 1 129680696749 944676 (by decide) paid2565_60 chunk2565_60

theorem refund2565 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2565≤((n+1)^2-1)^4) (higher : 2566≤J) :
    (129681641425:ℝ)*1254*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1254 m :=
  @refund_from_read n A 264 2565 2566 J 1254 61 244 129681641425 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2565 2566 1254 61 244 prefix2565
      change (∑ i∈Ico 0 61,selected2565 i) ≤ _ at bound
      rwa [paid2565_61] at bound)

#print axioms refund2565

private def prefix2568 (i : ℕ) : ℕ := #[246, 242, 238, 234, 230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 14, 10, 6, 2][i]?.getD 0
private def selected2568 (i : ℕ) : ℕ := rowCredit 264 2568 2569 1254 (min 246 (prefix2568 i)) i

private theorem chunk2568_0 : ((List.range' 0 4).map selected2568).sum=24984086314 := by
  decide +kernel

private theorem paid2568_4 : (∑ i∈Ico 0 4,selected2568 i)=24984086314 :=
  @UnitPairs282.append_credit selected2568 0 0 4 0 24984086314 (by decide) (by simp only [Ico_self,sum_empty]) chunk2568_0

private theorem chunk2568_4 : ((List.range' 4 4).map selected2568).sum=21496642384 := by
  decide +kernel

private theorem paid2568_8 : (∑ i∈Ico 0 8,selected2568 i)=46480728698 :=
  @UnitPairs282.append_credit selected2568 0 4 4 24984086314 21496642384 (by decide) paid2568_4 chunk2568_4

private theorem chunk2568_8 : ((List.range' 8 4).map selected2568).sum=18316202785 := by
  decide +kernel

private theorem paid2568_12 : (∑ i∈Ico 0 12,selected2568 i)=64796931483 :=
  @UnitPairs282.append_credit selected2568 0 8 4 46480728698 18316202785 (by decide) paid2568_8 chunk2568_8

private theorem chunk2568_12 : ((List.range' 12 4).map selected2568).sum=15428796013 := by
  decide +kernel

private theorem paid2568_16 : (∑ i∈Ico 0 16,selected2568 i)=80225727496 :=
  @UnitPairs282.append_credit selected2568 0 12 4 64796931483 15428796013 (by decide) paid2568_12 chunk2568_12

private theorem chunk2568_16 : ((List.range' 16 4).map selected2568).sum=12822421574 := by
  decide +kernel

private theorem paid2568_20 : (∑ i∈Ico 0 20,selected2568 i)=93048149070 :=
  @UnitPairs282.append_credit selected2568 0 16 4 80225727496 12822421574 (by decide) paid2568_16 chunk2568_16

private theorem chunk2568_20 : ((List.range' 20 4).map selected2568).sum=10485013781 := by
  decide +kernel

private theorem paid2568_24 : (∑ i∈Ico 0 24,selected2568 i)=103533162851 :=
  @UnitPairs282.append_credit selected2568 0 20 4 93048149070 10485013781 (by decide) paid2568_20 chunk2568_20

private theorem chunk2568_24 : ((List.range' 24 4).map selected2568).sum=8406043469 := by
  decide +kernel

private theorem paid2568_28 : (∑ i∈Ico 0 28,selected2568 i)=111939206320 :=
  @UnitPairs282.append_credit selected2568 0 24 4 103533162851 8406043469 (by decide) paid2568_24 chunk2568_24

private theorem chunk2568_28 : ((List.range' 28 4).map selected2568).sum=6575762618 := by
  decide +kernel

private theorem paid2568_32 : (∑ i∈Ico 0 32,selected2568 i)=118514968938 :=
  @UnitPairs282.append_credit selected2568 0 28 4 111939206320 6575762618 (by decide) paid2568_28 chunk2568_28

private theorem chunk2568_32 : ((List.range' 32 4).map selected2568).sum=4985665500 := by
  decide +kernel

private theorem paid2568_36 : (∑ i∈Ico 0 36,selected2568 i)=123500634438 :=
  @UnitPairs282.append_credit selected2568 0 32 4 118514968938 4985665500 (by decide) paid2568_32 chunk2568_32

private theorem chunk2568_36 : ((List.range' 36 4).map selected2568).sum=3627503824 := by
  decide +kernel

private theorem paid2568_40 : (∑ i∈Ico 0 40,selected2568 i)=127128138262 :=
  @UnitPairs282.append_credit selected2568 0 36 4 123500634438 3627503824 (by decide) paid2568_36 chunk2568_36

private theorem chunk2568_40 : ((List.range' 40 4).map selected2568).sum=2494381494 := by
  decide +kernel

private theorem paid2568_44 : (∑ i∈Ico 0 44,selected2568 i)=129622519756 :=
  @UnitPairs282.append_credit selected2568 0 40 4 127128138262 2494381494 (by decide) paid2568_40 chunk2568_40

private theorem chunk2568_44 : ((List.range' 44 4).map selected2568).sum=1579964939 := by
  decide +kernel

private theorem paid2568_48 : (∑ i∈Ico 0 48,selected2568 i)=131202484695 :=
  @UnitPairs282.append_credit selected2568 0 44 4 129622519756 1579964939 (by decide) paid2568_44 chunk2568_44

private theorem chunk2568_48 : ((List.range' 48 4).map selected2568).sum=878582361 := by
  decide +kernel

private theorem paid2568_52 : (∑ i∈Ico 0 52,selected2568 i)=132081067056 :=
  @UnitPairs282.append_credit selected2568 0 48 4 131202484695 878582361 (by decide) paid2568_48 chunk2568_48

private theorem chunk2568_52 : ((List.range' 52 4).map selected2568).sum=385453251 := by
  decide +kernel

private theorem paid2568_56 : (∑ i∈Ico 0 56,selected2568 i)=132466520307 :=
  @UnitPairs282.append_credit selected2568 0 52 4 132081067056 385453251 (by decide) paid2568_52 chunk2568_52

private theorem chunk2568_56 : ((List.range' 56 4).map selected2568).sum=96425307 := by
  decide +kernel

private theorem paid2568_60 : (∑ i∈Ico 0 60,selected2568 i)=132562945614 :=
  @UnitPairs282.append_credit selected2568 0 56 4 132466520307 96425307 (by decide) paid2568_56 chunk2568_56

private theorem chunk2568_60 : ((List.range' 60 2).map selected2568).sum=2653805 := by
  decide +kernel

private theorem paid2568_62 : (∑ i∈Ico 0 62,selected2568 i)=132565599419 :=
  @UnitPairs282.append_credit selected2568 0 60 2 132562945614 2653805 (by decide) paid2568_60 chunk2568_60

theorem refund2568 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2568≤((n+1)^2-1)^4) (higher : 2569≤J) :
    (132565599419:ℝ)*1254*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1254 m :=
  @refund_from_read n A 264 2568 2569 J 1254 62 246 132565599419 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2568 2569 1254 62 246 prefix2568
      change (∑ i∈Ico 0 62,selected2568 i) ≤ _ at bound
      rwa [paid2568_62] at bound)

#print axioms refund2568

private def prefix2572 (i : ℕ) : ℕ := #[248, 244, 240, 236, 232, 228, 224, 220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4][i]?.getD 0
private def selected2572 (i : ℕ) : ℕ := rowCredit 264 2572 2573 1254 (min 248 (prefix2572 i)) i

private theorem chunk2572_0 : ((List.range' 0 4).map selected2572).sum=25389530519 := by
  decide +kernel

private theorem paid2572_4 : (∑ i∈Ico 0 4,selected2572 i)=25389530519 :=
  @UnitPairs282.append_credit selected2572 0 0 4 0 25389530519 (by decide) (by simp only [Ico_self,sum_empty]) chunk2572_0

private theorem chunk2572_4 : ((List.range' 4 4).map selected2572).sum=21870828401 := by
  decide +kernel

private theorem paid2572_8 : (∑ i∈Ico 0 8,selected2572 i)=47260358920 :=
  @UnitPairs282.append_credit selected2572 0 4 4 25389530519 21870828401 (by decide) paid2572_4 chunk2572_4

private theorem chunk2572_8 : ((List.range' 8 4).map selected2572).sum=18660016136 := by
  decide +kernel

private theorem paid2572_12 : (∑ i∈Ico 0 12,selected2572 i)=65920375056 :=
  @UnitPairs282.append_credit selected2572 0 8 4 47260358920 18660016136 (by decide) paid2572_8 chunk2572_8

private theorem chunk2572_12 : ((List.range' 12 4).map selected2572).sum=15743048371 := by
  decide +kernel

private theorem paid2572_16 : (∑ i∈Ico 0 16,selected2572 i)=81663423427 :=
  @UnitPairs282.append_credit selected2572 0 12 4 65920375056 15743048371 (by decide) paid2572_12 chunk2572_12

private theorem chunk2572_16 : ((List.range' 16 4).map selected2572).sum=13107870991 := by
  decide +kernel

private theorem paid2572_20 : (∑ i∈Ico 0 20,selected2572 i)=94771294418 :=
  @UnitPairs282.append_credit selected2572 0 16 4 81663423427 13107870991 (by decide) paid2572_16 chunk2572_16

private theorem chunk2572_20 : ((List.range' 20 4).map selected2572).sum=10742344610 := by
  decide +kernel

private theorem paid2572_24 : (∑ i∈Ico 0 24,selected2572 i)=105513639028 :=
  @UnitPairs282.append_credit selected2572 0 20 4 94771294418 10742344610 (by decide) paid2572_20 chunk2572_20

private theorem chunk2572_24 : ((List.range' 24 4).map selected2572).sum=8635877755 := by
  decide +kernel

private theorem paid2572_28 : (∑ i∈Ico 0 28,selected2572 i)=114149516783 :=
  @UnitPairs282.append_credit selected2572 0 24 4 105513639028 8635877755 (by decide) paid2572_24 chunk2572_24

private theorem chunk2572_28 : ((List.range' 28 4).map selected2572).sum=6778657262 := by
  decide +kernel

private theorem paid2572_32 : (∑ i∈Ico 0 32,selected2572 i)=120928174045 :=
  @UnitPairs282.append_credit selected2572 0 28 4 114149516783 6778657262 (by decide) paid2572_28 chunk2572_28

private theorem chunk2572_32 : ((List.range' 32 4).map selected2572).sum=5162124327 := by
  decide +kernel

private theorem paid2572_36 : (∑ i∈Ico 0 36,selected2572 i)=126090298372 :=
  @UnitPairs282.append_credit selected2572 0 32 4 120928174045 5162124327 (by decide) paid2572_32 chunk2572_32

private theorem chunk2572_36 : ((List.range' 36 4).map selected2572).sum=3777958681 := by
  decide +kernel

private theorem paid2572_40 : (∑ i∈Ico 0 40,selected2572 i)=129868257053 :=
  @UnitPairs282.append_credit selected2572 0 36 4 126090298372 3777958681 (by decide) paid2572_36 chunk2572_36

private theorem chunk2572_40 : ((List.range' 40 4).map selected2572).sum=2619209825 := by
  decide +kernel

private theorem paid2572_44 : (∑ i∈Ico 0 44,selected2572 i)=132487466878 :=
  @UnitPairs282.append_credit selected2572 0 40 4 129868257053 2619209825 (by decide) paid2572_40 chunk2572_40

private theorem chunk2572_44 : ((List.range' 44 4).map selected2572).sum=1679484129 := by
  decide +kernel

private theorem paid2572_48 : (∑ i∈Ico 0 48,selected2572 i)=134166951007 :=
  @UnitPairs282.append_credit selected2572 0 44 4 132487466878 1679484129 (by decide) paid2572_44 chunk2572_44

private theorem chunk2572_48 : ((List.range' 48 4).map selected2572).sum=953042144 := by
  decide +kernel

private theorem paid2572_52 : (∑ i∈Ico 0 52,selected2572 i)=135119993151 :=
  @UnitPairs282.append_credit selected2572 0 48 4 134166951007 953042144 (by decide) paid2572_48 chunk2572_48

private theorem chunk2572_52 : ((List.range' 52 4).map selected2572).sum=435043373 := by
  decide +kernel

private theorem paid2572_56 : (∑ i∈Ico 0 56,selected2572 i)=135555036524 :=
  @UnitPairs282.append_credit selected2572 0 52 4 135119993151 435043373 (by decide) paid2572_52 chunk2572_52

private theorem chunk2572_56 : ((List.range' 56 4).map selected2572).sum=121268567 := by
  decide +kernel

private theorem paid2572_60 : (∑ i∈Ico 0 60,selected2572 i)=135676305091 :=
  @UnitPairs282.append_credit selected2572 0 56 4 135555036524 121268567 (by decide) paid2572_56 chunk2572_56

private theorem chunk2572_60 : ((List.range' 60 2).map selected2572).sum=5815100 := by
  decide +kernel

private theorem paid2572_62 : (∑ i∈Ico 0 62,selected2572 i)=135682120191 :=
  @UnitPairs282.append_credit selected2572 0 60 2 135676305091 5815100 (by decide) paid2572_60 chunk2572_60

theorem refund2572 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2572≤((n+1)^2-1)^4) (higher : 2573≤J) :
    (135682120191:ℝ)*1254*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1254 m :=
  @refund_from_read n A 264 2572 2573 J 1254 62 248 135682120191 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2572 2573 1254 62 248 prefix2572
      change (∑ i∈Ico 0 62,selected2572 i) ≤ _ at bound
      rwa [paid2572_62] at bound)

#print axioms refund2572

private def prefix2574 (i : ℕ) : ℕ := #[249, 245, 241, 237, 233, 229, 225, 221, 217, 213, 209, 205, 201, 197, 193, 189, 185, 181, 177, 173, 169, 165, 161, 157, 153, 149, 145, 141, 137, 133, 129, 125, 121, 117, 113, 109, 105, 101, 97, 93, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1][i]?.getD 0
private def selected2574 (i : ℕ) : ℕ := rowCredit 264 2574 2575 1254 (min 249 (prefix2574 i)) i

private theorem chunk2574_0 : ((List.range' 0 4).map selected2574).sum=25593300869 := by
  decide +kernel

private theorem paid2574_4 : (∑ i∈Ico 0 4,selected2574 i)=25593300869 :=
  @UnitPairs282.append_credit selected2574 0 0 4 0 25593300869 (by decide) (by simp only [Ico_self,sum_empty]) chunk2574_0

private theorem chunk2574_4 : ((List.range' 4 4).map selected2574).sum=22058973012 := by
  decide +kernel

private theorem paid2574_8 : (∑ i∈Ico 0 8,selected2574 i)=47652273881 :=
  @UnitPairs282.append_credit selected2574 0 4 4 25593300869 22058973012 (by decide) paid2574_4 chunk2574_4

private theorem chunk2574_8 : ((List.range' 8 4).map selected2574).sum=18832977870 := by
  decide +kernel

private theorem paid2574_12 : (∑ i∈Ico 0 12,selected2574 i)=66485251751 :=
  @UnitPairs282.append_credit selected2574 0 8 4 47652273881 18832977870 (by decide) paid2574_8 chunk2574_8

private theorem chunk2574_12 : ((List.range' 12 4).map selected2574).sum=15901233266 := by
  decide +kernel

private theorem paid2574_16 : (∑ i∈Ico 0 16,selected2574 i)=82386485017 :=
  @UnitPairs282.append_credit selected2574 0 12 4 66485251751 15901233266 (by decide) paid2574_12 chunk2574_12

private theorem chunk2574_16 : ((List.range' 16 4).map selected2574).sum=13251658328 := by
  decide +kernel

private theorem paid2574_20 : (∑ i∈Ico 0 20,selected2574 i)=95638143345 :=
  @UnitPairs282.append_credit selected2574 0 16 4 82386485017 13251658328 (by decide) paid2574_16 chunk2574_16

private theorem chunk2574_20 : ((List.range' 20 4).map selected2574).sum=10872076956 := by
  decide +kernel

private theorem paid2574_24 : (∑ i∈Ico 0 24,selected2574 i)=106510220301 :=
  @UnitPairs282.append_credit selected2574 0 20 4 95638143345 10872076956 (by decide) paid2574_20 chunk2574_20

private theorem chunk2574_24 : ((List.range' 24 4).map selected2574).sum=8751866553 := by
  decide +kernel

private theorem paid2574_28 : (∑ i∈Ico 0 28,selected2574 i)=115262086854 :=
  @UnitPairs282.append_credit selected2574 0 24 4 106510220301 8751866553 (by decide) paid2574_24 chunk2574_24

private theorem chunk2574_28 : ((List.range' 28 4).map selected2574).sum=6881181461 := by
  decide +kernel

private theorem paid2574_32 : (∑ i∈Ico 0 32,selected2574 i)=122143268315 :=
  @UnitPairs282.append_credit selected2574 0 28 4 115262086854 6881181461 (by decide) paid2574_28 chunk2574_28

private theorem chunk2574_32 : ((List.range' 32 4).map selected2574).sum=5251436521 := by
  decide +kernel

private theorem paid2574_36 : (∑ i∈Ico 0 36,selected2574 i)=127394704836 :=
  @UnitPairs282.append_credit selected2574 0 32 4 122143268315 5251436521 (by decide) paid2574_32 chunk2574_32

private theorem chunk2574_36 : ((List.range' 36 4).map selected2574).sum=3854275531 := by
  decide +kernel

private theorem paid2574_40 : (∑ i∈Ico 0 40,selected2574 i)=131248980367 :=
  @UnitPairs282.append_credit selected2574 0 36 4 127394704836 3854275531 (by decide) paid2574_36 chunk2574_36

private theorem chunk2574_40 : ((List.range' 40 4).map selected2574).sum=2682720934 := by
  decide +kernel

private theorem paid2574_44 : (∑ i∈Ico 0 44,selected2574 i)=133931701301 :=
  @UnitPairs282.append_credit selected2574 0 40 4 131248980367 2682720934 (by decide) paid2574_40 chunk2574_40

private theorem chunk2574_44 : ((List.range' 44 4).map selected2574).sum=1730349269 := by
  decide +kernel

private theorem paid2574_48 : (∑ i∈Ico 0 48,selected2574 i)=135662050570 :=
  @UnitPairs282.append_credit selected2574 0 44 4 133931701301 1730349269 (by decide) paid2574_44 chunk2574_44

private theorem chunk2574_48 : ((List.range' 48 4).map selected2574).sum=991387314 := by
  decide +kernel

private theorem paid2574_52 : (∑ i∈Ico 0 52,selected2574 i)=136653437884 :=
  @UnitPairs282.append_credit selected2574 0 48 4 135662050570 991387314 (by decide) paid2574_48 chunk2574_48

private theorem chunk2574_52 : ((List.range' 52 4).map selected2574).sum=460964862 := by
  decide +kernel

private theorem paid2574_56 : (∑ i∈Ico 0 56,selected2574 i)=137114402746 :=
  @UnitPairs282.append_credit selected2574 0 52 4 136653437884 460964862 (by decide) paid2574_52 chunk2574_52

private theorem chunk2574_56 : ((List.range' 56 4).map selected2574).sum=134829362 := by
  decide +kernel

private theorem paid2574_60 : (∑ i∈Ico 0 60,selected2574 i)=137249232108 :=
  @UnitPairs282.append_credit selected2574 0 56 4 137114402746 134829362 (by decide) paid2574_56 chunk2574_56

private theorem chunk2574_60 : ((List.range' 60 3).map selected2574).sum=7979769 := by
  decide +kernel

private theorem paid2574_63 : (∑ i∈Ico 0 63,selected2574 i)=137257211877 :=
  @UnitPairs282.append_credit selected2574 0 60 3 137249232108 7979769 (by decide) paid2574_60 chunk2574_60

theorem refund2574 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2574≤((n+1)^2-1)^4) (higher : 2575≤J) :
    (137257211877:ℝ)*1254*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1254 m :=
  @refund_from_read n A 264 2574 2575 J 1254 63 249 137257211877 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2574 2575 1254 63 249 prefix2574
      change (∑ i∈Ico 0 63,selected2574 i) ≤ _ at bound
      rwa [paid2574_63] at bound)

#print axioms refund2574

private def prefix2576 (i : ℕ) : ℕ := #[250, 246, 242, 238, 234, 230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 14, 10, 6, 2][i]?.getD 0
private def selected2576 (i : ℕ) : ℕ := rowCredit 264 2576 2577 1254 (min 250 (prefix2576 i)) i

private theorem chunk2576_0 : ((List.range' 0 4).map selected2576).sum=25797767894 := by
  decide +kernel

private theorem paid2576_4 : (∑ i∈Ico 0 4,selected2576 i)=25797767894 :=
  @UnitPairs282.append_credit selected2576 0 0 4 0 25797767894 (by decide) (by simp only [Ico_self,sum_empty]) chunk2576_0

private theorem chunk2576_4 : ((List.range' 4 4).map selected2576).sum=22247816545 := by
  decide +kernel

private theorem paid2576_8 : (∑ i∈Ico 0 8,selected2576 i)=48045584439 :=
  @UnitPairs282.append_credit selected2576 0 4 4 25797767894 22247816545 (by decide) paid2576_4 chunk2576_4

private theorem chunk2576_8 : ((List.range' 8 4).map selected2576).sum=19006640894 := by
  decide +kernel

private theorem paid2576_12 : (∑ i∈Ico 0 12,selected2576 i)=67052225333 :=
  @UnitPairs282.append_credit selected2576 0 8 4 48045584439 19006640894 (by decide) paid2576_8 chunk2576_8

private theorem chunk2576_12 : ((List.range' 12 4).map selected2576).sum=16060121924 := by
  decide +kernel

private theorem paid2576_16 : (∑ i∈Ico 0 16,selected2576 i)=83112347257 :=
  @UnitPairs282.append_credit selected2576 0 12 4 67052225333 16060121924 (by decide) paid2576_12 chunk2576_12

private theorem chunk2576_16 : ((List.range' 16 4).map selected2576).sum=13396152091 := by
  decide +kernel

private theorem paid2576_20 : (∑ i∈Ico 0 20,selected2576 i)=96508499348 :=
  @UnitPairs282.append_credit selected2576 0 16 4 83112347257 13396152091 (by decide) paid2576_16 chunk2576_16

private theorem chunk2576_20 : ((List.range' 20 4).map selected2576).sum=11002518600 := by
  decide +kernel

private theorem paid2576_24 : (∑ i∈Ico 0 24,selected2576 i)=107511017948 :=
  @UnitPairs282.append_credit selected2576 0 20 4 96508499348 11002518600 (by decide) paid2576_20 chunk2576_20

private theorem chunk2576_24 : ((List.range' 24 4).map selected2576).sum=8868567851 := by
  decide +kernel

private theorem paid2576_28 : (∑ i∈Ico 0 28,selected2576 i)=116379585799 :=
  @UnitPairs282.append_credit selected2576 0 24 4 107511017948 8868567851 (by decide) paid2576_24 chunk2576_24

private theorem chunk2576_28 : ((List.range' 28 4).map selected2576).sum=6984421701 := by
  decide +kernel

private theorem paid2576_32 : (∑ i∈Ico 0 32,selected2576 i)=123364007500 :=
  @UnitPairs282.append_credit selected2576 0 28 4 116379585799 6984421701 (by decide) paid2576_28 chunk2576_28

private theorem chunk2576_32 : ((List.range' 32 4).map selected2576).sum=5341468762 := by
  decide +kernel

private theorem paid2576_36 : (∑ i∈Ico 0 36,selected2576 i)=128705476262 :=
  @UnitPairs282.append_credit selected2576 0 32 4 123364007500 5341468762 (by decide) paid2576_32 chunk2576_32

private theorem chunk2576_36 : ((List.range' 36 4).map selected2576).sum=3931316864 := by
  decide +kernel

private theorem paid2576_40 : (∑ i∈Ico 0 40,selected2576 i)=132636793126 :=
  @UnitPairs282.append_credit selected2576 0 36 4 128705476262 3931316864 (by decide) paid2576_36 chunk2576_36

private theorem chunk2576_40 : ((List.range' 40 4).map selected2576).sum=2746961585 := by
  decide +kernel

private theorem paid2576_44 : (∑ i∈Ico 0 44,selected2576 i)=135383754711 :=
  @UnitPairs282.append_credit selected2576 0 40 4 132636793126 2746961585 (by decide) paid2576_40 chunk2576_40

private theorem chunk2576_44 : ((List.range' 44 4).map selected2576).sum=1781949685 := by
  decide +kernel

private theorem paid2576_48 : (∑ i∈Ico 0 48,selected2576 i)=137165704396 :=
  @UnitPairs282.append_credit selected2576 0 44 4 135383754711 1781949685 (by decide) paid2576_44 chunk2576_44

private theorem chunk2576_48 : ((List.range' 48 4).map selected2576).sum=1030474315 := by
  decide +kernel

private theorem paid2576_52 : (∑ i∈Ico 0 52,selected2576 i)=138196178711 :=
  @UnitPairs282.append_credit selected2576 0 48 4 137165704396 1030474315 (by decide) paid2576_48 chunk2576_48

private theorem chunk2576_52 : ((List.range' 52 4).map selected2576).sum=487635628 := by
  decide +kernel

private theorem paid2576_56 : (∑ i∈Ico 0 56,selected2576 i)=138683814339 :=
  @UnitPairs282.append_credit selected2576 0 52 4 138196178711 487635628 (by decide) paid2576_52 chunk2576_52

private theorem chunk2576_56 : ((List.range' 56 4).map selected2576).sum=149147922 := by
  decide +kernel

private theorem paid2576_60 : (∑ i∈Ico 0 60,selected2576 i)=138832962261 :=
  @UnitPairs282.append_credit selected2576 0 56 4 138683814339 149147922 (by decide) paid2576_56 chunk2576_56

private theorem chunk2576_60 : ((List.range' 60 3).map selected2576).sum=10632048 := by
  decide +kernel

private theorem paid2576_63 : (∑ i∈Ico 0 63,selected2576 i)=138843594309 :=
  @UnitPairs282.append_credit selected2576 0 60 3 138832962261 10632048 (by decide) paid2576_60 chunk2576_60

theorem refund2576 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2576≤((n+1)^2-1)^4) (higher : 2577≤J) :
    (138843594309:ℝ)*1254*halfTableVolume n 264 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 264),halfTent n A m*refund (J:ℝ) 1254 m :=
  @refund_from_read n A 264 2576 2577 J 1254 63 250 138843594309 hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 264 2576 2577 1254 63 250 prefix2576
      change (∑ i∈Ico 0 63,selected2576 i) ≤ _ at bound
      rwa [paid2576_63] at bound)

#print axioms refund2576

end OppermannP2.D9Terminal.H641Sharp
