import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H701

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2804 (i : ℕ) : ℕ := #[292, 288, 284, 280, 276, 272, 268, 264, 260, 256, 252, 248, 244, 240, 236, 232, 228, 224, 220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2804 (i : ℕ) : ℕ := rowCredit 2804 2805 1380 (min 845 (prefix2804 i)) i

private theorem chunk2804_0 : ((List.range' 0 4).map selected2804).sum=26721964568 := by
  decide +kernel

private theorem paid2804_4 : (∑ i∈Ico 0 4,selected2804 i)=26721964568 :=
  @append_credit selected2804 0 0 4 0 26721964568 (by decide) (by simp only [Ico_self,sum_empty]) chunk2804_0

private theorem chunk2804_4 : ((List.range' 4 4).map selected2804).sum=23529406448 := by
  decide +kernel

private theorem paid2804_8 : (∑ i∈Ico 0 8,selected2804 i)=50251371016 :=
  @append_credit selected2804 0 4 4 26721964568 23529406448 (by decide) paid2804_4 chunk2804_4

private theorem chunk2804_8 : ((List.range' 8 4).map selected2804).sum=20581596832 := by
  decide +kernel

private theorem paid2804_12 : (∑ i∈Ico 0 12,selected2804 i)=70832967848 :=
  @append_credit selected2804 0 8 4 50251371016 20581596832 (by decide) paid2804_8 chunk2804_8

private theorem chunk2804_12 : ((List.range' 12 4).map selected2804).sum=17866895578 := by
  decide +kernel

private theorem paid2804_16 : (∑ i∈Ico 0 16,selected2804 i)=88699863426 :=
  @append_credit selected2804 0 12 4 70832967848 17866895578 (by decide) paid2804_12 chunk2804_12

private theorem chunk2804_16 : ((List.range' 16 4).map selected2804).sum=15376229623 := by
  decide +kernel

private theorem paid2804_20 : (∑ i∈Ico 0 20,selected2804 i)=104076093049 :=
  @append_credit selected2804 0 16 4 88699863426 15376229623 (by decide) paid2804_16 chunk2804_16

private theorem chunk2804_20 : ((List.range' 20 4).map selected2804).sum=13100656361 := by
  decide +kernel

private theorem paid2804_24 : (∑ i∈Ico 0 24,selected2804 i)=117176749410 :=
  @append_credit selected2804 0 20 4 104076093049 13100656361 (by decide) paid2804_20 chunk2804_20

private theorem chunk2804_24 : ((List.range' 24 4).map selected2804).sum=11030965417 := by
  decide +kernel

private theorem paid2804_28 : (∑ i∈Ico 0 28,selected2804 i)=128207714827 :=
  @append_credit selected2804 0 24 4 117176749410 11030965417 (by decide) paid2804_24 chunk2804_24

private theorem chunk2804_28 : ((List.range' 28 4).map selected2804).sum=9159800801 := by
  decide +kernel

private theorem paid2804_32 : (∑ i∈Ico 0 32,selected2804 i)=137367515628 :=
  @append_credit selected2804 0 28 4 128207714827 9159800801 (by decide) paid2804_28 chunk2804_28

private theorem chunk2804_32 : ((List.range' 32 4).map selected2804).sum=7480071500 := by
  decide +kernel

private theorem paid2804_36 : (∑ i∈Ico 0 36,selected2804 i)=144847587128 :=
  @append_credit selected2804 0 32 4 137367515628 7480071500 (by decide) paid2804_32 chunk2804_32

private theorem chunk2804_36 : ((List.range' 36 4).map selected2804).sum=5984880584 := by
  decide +kernel

private theorem paid2804_40 : (∑ i∈Ico 0 40,selected2804 i)=150832467712 :=
  @append_credit selected2804 0 36 4 144847587128 5984880584 (by decide) paid2804_36 chunk2804_36

private theorem chunk2804_40 : ((List.range' 40 4).map selected2804).sum=4668270575 := by
  decide +kernel

private theorem paid2804_44 : (∑ i∈Ico 0 44,selected2804 i)=155500738287 :=
  @append_credit selected2804 0 40 4 150832467712 4668270575 (by decide) paid2804_40 chunk2804_40

private theorem chunk2804_44 : ((List.range' 44 4).map selected2804).sum=3524830900 := by
  decide +kernel

private theorem paid2804_48 : (∑ i∈Ico 0 48,selected2804 i)=159025569187 :=
  @append_credit selected2804 0 44 4 155500738287 3524830900 (by decide) paid2804_44 chunk2804_44

private theorem chunk2804_48 : ((List.range' 48 4).map selected2804).sum=2549498405 := by
  decide +kernel

private theorem paid2804_52 : (∑ i∈Ico 0 52,selected2804 i)=161575067592 :=
  @append_credit selected2804 0 48 4 159025569187 2549498405 (by decide) paid2804_48 chunk2804_48

private theorem chunk2804_52 : ((List.range' 52 4).map selected2804).sum=1737770182 := by
  decide +kernel

private theorem paid2804_56 : (∑ i∈Ico 0 56,selected2804 i)=163312837774 :=
  @append_credit selected2804 0 52 4 161575067592 1737770182 (by decide) paid2804_52 chunk2804_52

private theorem chunk2804_56 : ((List.range' 56 4).map selected2804).sum=1085652411 := by
  decide +kernel

private theorem paid2804_60 : (∑ i∈Ico 0 60,selected2804 i)=164398490185 :=
  @append_credit selected2804 0 56 4 163312837774 1085652411 (by decide) paid2804_56 chunk2804_56

private theorem chunk2804_60 : ((List.range' 60 4).map selected2804).sum=589563119 := by
  decide +kernel

private theorem paid2804_64 : (∑ i∈Ico 0 64,selected2804 i)=164988053304 :=
  @append_credit selected2804 0 60 4 164398490185 589563119 (by decide) paid2804_60 chunk2804_60

private theorem chunk2804_64 : ((List.range' 64 4).map selected2804).sum=246383244 := by
  decide +kernel

private theorem paid2804_68 : (∑ i∈Ico 0 68,selected2804 i)=165234436548 :=
  @append_credit selected2804 0 64 4 164988053304 246383244 (by decide) paid2804_64 chunk2804_64

private theorem chunk2804_68 : ((List.range' 68 4).map selected2804).sum=53443625 := by
  decide +kernel

private theorem paid2804_72 : (∑ i∈Ico 0 72,selected2804 i)=165287880173 :=
  @append_credit selected2804 0 68 4 165234436548 53443625 (by decide) paid2804_68 chunk2804_68

private theorem chunk2804_72 : ((List.range' 72 4).map selected2804).sum=602125 := by
  decide +kernel

private theorem paid2804_76 : (∑ i∈Ico 0 76,selected2804 i)=165288482298 :=
  @append_credit selected2804 0 72 4 165287880173 602125 (by decide) paid2804_72 chunk2804_72

private theorem chunk2804_76 : ((List.range' 76 4).map selected2804).sum=0 := by
  decide +kernel

private theorem paid2804_80 : (∑ i∈Ico 0 80,selected2804 i)=165288482298 :=
  @append_credit selected2804 0 76 4 165288482298 0 (by decide) paid2804_76 chunk2804_76

private theorem chunk2804_80 : ((List.range' 80 4).map selected2804).sum=0 := by
  decide +kernel

private theorem paid2804_84 : (∑ i∈Ico 0 84,selected2804 i)=165288482298 :=
  @append_credit selected2804 0 80 4 165288482298 0 (by decide) paid2804_80 chunk2804_80

private theorem chunk2804_84 : ((List.range' 84 4).map selected2804).sum=0 := by
  decide +kernel

private theorem paid2804_88 : (∑ i∈Ico 0 88,selected2804 i)=165288482298 :=
  @append_credit selected2804 0 84 4 165288482298 0 (by decide) paid2804_84 chunk2804_84

private theorem chunk2804_88 : ((List.range' 88 4).map selected2804).sum=0 := by
  decide +kernel

private theorem paid2804_92 : (∑ i∈Ico 0 92,selected2804 i)=165288482298 :=
  @append_credit selected2804 0 88 4 165288482298 0 (by decide) paid2804_88 chunk2804_88

private theorem chunk2804_92 : ((List.range' 92 4).map selected2804).sum=0 := by
  decide +kernel

private theorem paid2804_96 : (∑ i∈Ico 0 96,selected2804 i)=165288482298 :=
  @append_credit selected2804 0 92 4 165288482298 0 (by decide) paid2804_92 chunk2804_92

private theorem chunk2804_96 : ((List.range' 96 4).map selected2804).sum=0 := by
  decide +kernel

private theorem paid2804_100 : (∑ i∈Ico 0 100,selected2804 i)=165288482298 :=
  @append_credit selected2804 0 96 4 165288482298 0 (by decide) paid2804_96 chunk2804_96

private theorem chunk2804_100 : ((List.range' 100 2).map selected2804).sum=0 := by
  decide +kernel

private theorem paid2804_102 : (∑ i∈Ico 0 102,selected2804 i)=165288482298 :=
  @append_credit selected2804 0 100 2 165288482298 0 (by decide) paid2804_100 chunk2804_100

theorem refund2804 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2804≤((n+1)^2-1)^4) (higher : 2805≤J) :
    (165288482298:ℝ)*1380*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1380 m :=
  @refund_from_read n A 2804 2805 J 1380 845 165288482298 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2804 2805 1380 845 prefix2804
      change (∑ i∈Ico 0 102,selected2804 i) ≤ _ at bound
      rwa [paid2804_102] at bound)

#print axioms refund2804

private def prefix2824 (i : ℕ) : ℕ := #[302, 298, 294, 290, 286, 282, 278, 274, 270, 266, 262, 258, 254, 250, 246, 242, 238, 234, 230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2824 (i : ℕ) : ℕ := rowCredit 2824 2825 1380 (min 855 (prefix2824 i)) i

private theorem chunk2824_0 : ((List.range' 0 4).map selected2824).sum=28567418006 := by
  decide +kernel

private theorem paid2824_4 : (∑ i∈Ico 0 4,selected2824 i)=28567418006 :=
  @append_credit selected2824 0 0 4 0 28567418006 (by decide) (by simp only [Ico_self,sum_empty]) chunk2824_0

private theorem chunk2824_4 : ((List.range' 4 4).map selected2824).sum=25253140765 := by
  decide +kernel

private theorem paid2824_8 : (∑ i∈Ico 0 8,selected2824 i)=53820558771 :=
  @append_credit selected2824 0 4 4 28567418006 25253140765 (by decide) paid2824_4 chunk2824_4

private theorem chunk2824_8 : ((List.range' 8 4).map selected2824).sum=22187075172 := by
  decide +kernel

private theorem paid2824_12 : (∑ i∈Ico 0 12,selected2824 i)=76007633943 :=
  @append_credit selected2824 0 8 4 53820558771 22187075172 (by decide) paid2824_8 chunk2824_8

private theorem chunk2824_12 : ((List.range' 12 4).map selected2824).sum=19357276201 := by
  decide +kernel

private theorem paid2824_16 : (∑ i∈Ico 0 16,selected2824 i)=95364910144 :=
  @append_credit selected2824 0 12 4 76007633943 19357276201 (by decide) paid2824_12 chunk2824_12

private theorem chunk2824_16 : ((List.range' 16 4).map selected2824).sum=16754509849 := by
  decide +kernel

private theorem paid2824_20 : (∑ i∈Ico 0 20,selected2824 i)=112119419993 :=
  @append_credit selected2824 0 16 4 95364910144 16754509849 (by decide) paid2824_16 chunk2824_16

private theorem chunk2824_20 : ((List.range' 20 4).map selected2824).sum=14369645386 := by
  decide +kernel

private theorem paid2824_24 : (∑ i∈Ico 0 24,selected2824 i)=126489065379 :=
  @append_credit selected2824 0 20 4 112119419993 14369645386 (by decide) paid2824_20 chunk2824_20

private theorem chunk2824_24 : ((List.range' 24 4).map selected2824).sum=12193195570 := by
  decide +kernel

private theorem paid2824_28 : (∑ i∈Ico 0 28,selected2824 i)=138682260949 :=
  @append_credit selected2824 0 24 4 126489065379 12193195570 (by decide) paid2824_24 chunk2824_24

private theorem chunk2824_28 : ((List.range' 28 4).map selected2824).sum=10217642844 := by
  decide +kernel

private theorem paid2824_32 : (∑ i∈Ico 0 32,selected2824 i)=148899903793 :=
  @append_credit selected2824 0 28 4 138682260949 10217642844 (by decide) paid2824_28 chunk2824_28

private theorem chunk2824_32 : ((List.range' 32 4).map selected2824).sum=8435715207 := by
  decide +kernel

private theorem paid2824_36 : (∑ i∈Ico 0 36,selected2824 i)=157335619000 :=
  @append_credit selected2824 0 32 4 148899903793 8435715207 (by decide) paid2824_32 chunk2824_32

private theorem chunk2824_36 : ((List.range' 36 4).map selected2824).sum=6840287166 := by
  decide +kernel

private theorem paid2824_40 : (∑ i∈Ico 0 40,selected2824 i)=164175906166 :=
  @append_credit selected2824 0 36 4 157335619000 6840287166 (by decide) paid2824_36 chunk2824_36

private theorem chunk2824_40 : ((List.range' 40 4).map selected2824).sum=5425217062 := by
  decide +kernel

private theorem paid2824_44 : (∑ i∈Ico 0 44,selected2824 i)=169601123228 :=
  @append_credit selected2824 0 40 4 164175906166 5425217062 (by decide) paid2824_40 chunk2824_40

private theorem chunk2824_44 : ((List.range' 44 4).map selected2824).sum=4184920130 := by
  decide +kernel

private theorem paid2824_48 : (∑ i∈Ico 0 48,selected2824 i)=173786043358 :=
  @append_credit selected2824 0 44 4 169601123228 4184920130 (by decide) paid2824_44 chunk2824_44

private theorem chunk2824_48 : ((List.range' 48 4).map selected2824).sum=3114134751 := by
  decide +kernel

private theorem paid2824_52 : (∑ i∈Ico 0 52,selected2824 i)=176900178109 :=
  @append_credit selected2824 0 48 4 173786043358 3114134751 (by decide) paid2824_48 chunk2824_48

private theorem chunk2824_52 : ((List.range' 52 4).map selected2824).sum=2208166631 := by
  decide +kernel

private theorem paid2824_56 : (∑ i∈Ico 0 56,selected2824 i)=179108344740 :=
  @append_credit selected2824 0 52 4 176900178109 2208166631 (by decide) paid2824_52 chunk2824_52

private theorem chunk2824_56 : ((List.range' 56 4).map selected2824).sum=1462838747 := by
  decide +kernel

private theorem paid2824_60 : (∑ i∈Ico 0 60,selected2824 i)=180571183487 :=
  @append_credit selected2824 0 56 4 179108344740 1462838747 (by decide) paid2824_56 chunk2824_56

private theorem chunk2824_60 : ((List.range' 60 4).map selected2824).sum=874369244 := by
  decide +kernel

private theorem paid2824_64 : (∑ i∈Ico 0 64,selected2824 i)=181445552731 :=
  @append_credit selected2824 0 60 4 180571183487 874369244 (by decide) paid2824_60 chunk2824_60

private theorem chunk2824_64 : ((List.range' 64 4).map selected2824).sum=439441344 := by
  decide +kernel

private theorem paid2824_68 : (∑ i∈Ico 0 68,selected2824 i)=181884994075 :=
  @append_credit selected2824 0 64 4 181445552731 439441344 (by decide) paid2824_64 chunk2824_64

private theorem chunk2824_68 : ((List.range' 68 4).map selected2824).sum=155180733 := by
  decide +kernel

private theorem paid2824_72 : (∑ i∈Ico 0 72,selected2824 i)=182040174808 :=
  @append_credit selected2824 0 68 4 181884994075 155180733 (by decide) paid2824_68 chunk2824_68

private theorem chunk2824_72 : ((List.range' 72 4).map selected2824).sum=19150123 := by
  decide +kernel

private theorem paid2824_76 : (∑ i∈Ico 0 76,selected2824 i)=182059324931 :=
  @append_credit selected2824 0 72 4 182040174808 19150123 (by decide) paid2824_72 chunk2824_72

private theorem chunk2824_76 : ((List.range' 76 4).map selected2824).sum=0 := by
  decide +kernel

private theorem paid2824_80 : (∑ i∈Ico 0 80,selected2824 i)=182059324931 :=
  @append_credit selected2824 0 76 4 182059324931 0 (by decide) paid2824_76 chunk2824_76

private theorem chunk2824_80 : ((List.range' 80 4).map selected2824).sum=0 := by
  decide +kernel

private theorem paid2824_84 : (∑ i∈Ico 0 84,selected2824 i)=182059324931 :=
  @append_credit selected2824 0 80 4 182059324931 0 (by decide) paid2824_80 chunk2824_80

private theorem chunk2824_84 : ((List.range' 84 4).map selected2824).sum=0 := by
  decide +kernel

private theorem paid2824_88 : (∑ i∈Ico 0 88,selected2824 i)=182059324931 :=
  @append_credit selected2824 0 84 4 182059324931 0 (by decide) paid2824_84 chunk2824_84

private theorem chunk2824_88 : ((List.range' 88 4).map selected2824).sum=0 := by
  decide +kernel

private theorem paid2824_92 : (∑ i∈Ico 0 92,selected2824 i)=182059324931 :=
  @append_credit selected2824 0 88 4 182059324931 0 (by decide) paid2824_88 chunk2824_88

private theorem chunk2824_92 : ((List.range' 92 4).map selected2824).sum=0 := by
  decide +kernel

private theorem paid2824_96 : (∑ i∈Ico 0 96,selected2824 i)=182059324931 :=
  @append_credit selected2824 0 92 4 182059324931 0 (by decide) paid2824_92 chunk2824_92

private theorem chunk2824_96 : ((List.range' 96 4).map selected2824).sum=0 := by
  decide +kernel

private theorem paid2824_100 : (∑ i∈Ico 0 100,selected2824 i)=182059324931 :=
  @append_credit selected2824 0 96 4 182059324931 0 (by decide) paid2824_96 chunk2824_96

private theorem chunk2824_100 : ((List.range' 100 2).map selected2824).sum=0 := by
  decide +kernel

private theorem paid2824_102 : (∑ i∈Ico 0 102,selected2824 i)=182059324931 :=
  @append_credit selected2824 0 100 2 182059324931 0 (by decide) paid2824_100 chunk2824_100

theorem refund2824 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2824≤((n+1)^2-1)^4) (higher : 2825≤J) :
    (182059324931:ℝ)*1380*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1380 m :=
  @refund_from_read n A 2824 2825 J 1380 855 182059324931 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2824 2825 1380 855 prefix2824
      change (∑ i∈Ico 0 102,selected2824 i) ≤ _ at bound
      rwa [paid2824_102] at bound)

#print axioms refund2824

end OppermannP2.D9Terminal.H701
