import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H714

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2856 (i : ℕ) : ℕ := #[318, 314, 310, 306, 302, 298, 294, 290, 286, 282, 278, 274, 270, 266, 262, 258, 254, 250, 246, 242, 238, 234, 230, 226, 222, 218, 214, 210, 206, 202, 198, 194, 190, 186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 89, 85, 81, 77, 73, 69, 65, 61, 57, 53, 49, 45, 41, 37, 33, 29, 25, 21, 17, 13, 9, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2856 (i : ℕ) : ℕ := rowCredit 2856 2857 1406 (min 871 (prefix2856 i)) i

private theorem chunk2856_0 : ((List.range' 0 4).map selected2856).sum=30037789172 := by
  decide +kernel

private theorem paid2856_4 : (∑ i∈Ico 0 4,selected2856 i)=30037789172 :=
  @append_credit selected2856 0 0 4 0 30037789172 (by decide) (by simp only [Ico_self,sum_empty]) chunk2856_0

private theorem chunk2856_4 : ((List.range' 4 4).map selected2856).sum=26702333194 := by
  decide +kernel

private theorem paid2856_8 : (∑ i∈Ico 0 8,selected2856 i)=56740122366 :=
  @append_credit selected2856 0 4 4 30037789172 26702333194 (by decide) paid2856_4 chunk2856_4

private theorem chunk2856_8 : ((List.range' 8 4).map selected2856).sum=23608554475 := by
  decide +kernel

private theorem paid2856_12 : (∑ i∈Ico 0 12,selected2856 i)=80348676841 :=
  @append_credit selected2856 0 8 4 56740122366 23608554475 (by decide) paid2856_8 chunk2856_8

private theorem chunk2856_12 : ((List.range' 12 4).map selected2856).sum=20744574355 := by
  decide +kernel

private theorem paid2856_16 : (∑ i∈Ico 0 16,selected2856 i)=101093251196 :=
  @append_credit selected2856 0 12 4 80348676841 20744574355 (by decide) paid2856_12 chunk2856_12

private theorem chunk2856_16 : ((List.range' 16 4).map selected2856).sum=18101319439 := by
  decide +kernel

private theorem paid2856_20 : (∑ i∈Ico 0 20,selected2856 i)=119194570635 :=
  @append_credit selected2856 0 16 4 101093251196 18101319439 (by decide) paid2856_16 chunk2856_16

private theorem chunk2856_20 : ((List.range' 20 4).map selected2856).sum=15669775126 := by
  decide +kernel

private theorem paid2856_24 : (∑ i∈Ico 0 24,selected2856 i)=134864345761 :=
  @append_credit selected2856 0 20 4 119194570635 15669775126 (by decide) paid2856_20 chunk2856_20

private theorem chunk2856_24 : ((List.range' 24 4).map selected2856).sum=13440449488 := by
  decide +kernel

private theorem paid2856_28 : (∑ i∈Ico 0 28,selected2856 i)=148304795249 :=
  @append_credit selected2856 0 24 4 134864345761 13440449488 (by decide) paid2856_24 chunk2856_24

private theorem chunk2856_28 : ((List.range' 28 4).map selected2856).sum=11405907641 := by
  decide +kernel

private theorem paid2856_32 : (∑ i∈Ico 0 32,selected2856 i)=159710702890 :=
  @append_credit selected2856 0 28 4 148304795249 11405907641 (by decide) paid2856_28 chunk2856_28

private theorem chunk2856_32 : ((List.range' 32 4).map selected2856).sum=9558919666 := by
  decide +kernel

private theorem paid2856_36 : (∑ i∈Ico 0 36,selected2856 i)=169269622556 :=
  @append_credit selected2856 0 32 4 159710702890 9558919666 (by decide) paid2856_32 chunk2856_32

private theorem chunk2856_36 : ((List.range' 36 4).map selected2856).sum=7892320180 := by
  decide +kernel

private theorem paid2856_40 : (∑ i∈Ico 0 40,selected2856 i)=177161942736 :=
  @append_credit selected2856 0 36 4 169269622556 7892320180 (by decide) paid2856_36 chunk2856_36

private theorem chunk2856_40 : ((List.range' 40 4).map selected2856).sum=6399951658 := by
  decide +kernel

private theorem paid2856_44 : (∑ i∈Ico 0 44,selected2856 i)=183561894394 :=
  @append_credit selected2856 0 40 4 177161942736 6399951658 (by decide) paid2856_40 chunk2856_40

private theorem chunk2856_44 : ((List.range' 44 4).map selected2856).sum=5076204130 := by
  decide +kernel

private theorem paid2856_48 : (∑ i∈Ico 0 48,selected2856 i)=188638098524 :=
  @append_credit selected2856 0 44 4 183561894394 5076204130 (by decide) paid2856_44 chunk2856_44

private theorem chunk2856_48 : ((List.range' 48 4).map selected2856).sum=3915737255 := by
  decide +kernel

private theorem paid2856_52 : (∑ i∈Ico 0 52,selected2856 i)=192553835779 :=
  @append_credit selected2856 0 48 4 188638098524 3915737255 (by decide) paid2856_48 chunk2856_48

private theorem chunk2856_52 : ((List.range' 52 4).map selected2856).sum=2913762245 := by
  decide +kernel

private theorem paid2856_56 : (∑ i∈Ico 0 56,selected2856 i)=195467598024 :=
  @append_credit selected2856 0 52 4 192553835779 2913762245 (by decide) paid2856_52 chunk2856_52

private theorem chunk2856_56 : ((List.range' 56 4).map selected2856).sum=2065998277 := by
  decide +kernel

private theorem paid2856_60 : (∑ i∈Ico 0 60,selected2856 i)=197533596301 :=
  @append_credit selected2856 0 56 4 195467598024 2065998277 (by decide) paid2856_56 chunk2856_56

private theorem chunk2856_60 : ((List.range' 60 4).map selected2856).sum=1368513994 := by
  decide +kernel

private theorem paid2856_64 : (∑ i∈Ico 0 64,selected2856 i)=198902110295 :=
  @append_credit selected2856 0 60 4 197533596301 1368513994 (by decide) paid2856_60 chunk2856_60

private theorem chunk2856_64 : ((List.range' 64 4).map selected2856).sum=817825684 := by
  decide +kernel

private theorem paid2856_68 : (∑ i∈Ico 0 68,selected2856 i)=199719935979 :=
  @append_credit selected2856 0 64 4 198902110295 817825684 (by decide) paid2856_64 chunk2856_64

private theorem chunk2856_68 : ((List.range' 68 4).map selected2856).sum=410859905 := by
  decide +kernel

private theorem paid2856_72 : (∑ i∈Ico 0 72,selected2856 i)=200130795884 :=
  @append_credit selected2856 0 68 4 199719935979 410859905 (by decide) paid2856_68 chunk2856_68

private theorem chunk2856_72 : ((List.range' 72 4).map selected2856).sum=144953555 := by
  decide +kernel

private theorem paid2856_76 : (∑ i∈Ico 0 76,selected2856 i)=200275749439 :=
  @append_credit selected2856 0 72 4 200130795884 144953555 (by decide) paid2856_72 chunk2856_72

private theorem chunk2856_76 : ((List.range' 76 4).map selected2856).sum=17830322 := by
  decide +kernel

private theorem paid2856_80 : (∑ i∈Ico 0 80,selected2856 i)=200293579761 :=
  @append_credit selected2856 0 76 4 200275749439 17830322 (by decide) paid2856_76 chunk2856_76

private theorem chunk2856_80 : ((List.range' 80 4).map selected2856).sum=0 := by
  decide +kernel

private theorem paid2856_84 : (∑ i∈Ico 0 84,selected2856 i)=200293579761 :=
  @append_credit selected2856 0 80 4 200293579761 0 (by decide) paid2856_80 chunk2856_80

private theorem chunk2856_84 : ((List.range' 84 4).map selected2856).sum=0 := by
  decide +kernel

private theorem paid2856_88 : (∑ i∈Ico 0 88,selected2856 i)=200293579761 :=
  @append_credit selected2856 0 84 4 200293579761 0 (by decide) paid2856_84 chunk2856_84

private theorem chunk2856_88 : ((List.range' 88 4).map selected2856).sum=0 := by
  decide +kernel

private theorem paid2856_92 : (∑ i∈Ico 0 92,selected2856 i)=200293579761 :=
  @append_credit selected2856 0 88 4 200293579761 0 (by decide) paid2856_88 chunk2856_88

private theorem chunk2856_92 : ((List.range' 92 4).map selected2856).sum=0 := by
  decide +kernel

private theorem paid2856_96 : (∑ i∈Ico 0 96,selected2856 i)=200293579761 :=
  @append_credit selected2856 0 92 4 200293579761 0 (by decide) paid2856_92 chunk2856_92

private theorem chunk2856_96 : ((List.range' 96 4).map selected2856).sum=0 := by
  decide +kernel

private theorem paid2856_100 : (∑ i∈Ico 0 100,selected2856 i)=200293579761 :=
  @append_credit selected2856 0 96 4 200293579761 0 (by decide) paid2856_96 chunk2856_96

private theorem chunk2856_100 : ((List.range' 100 2).map selected2856).sum=0 := by
  decide +kernel

private theorem paid2856_102 : (∑ i∈Ico 0 102,selected2856 i)=200293579761 :=
  @append_credit selected2856 0 100 2 200293579761 0 (by decide) paid2856_100 chunk2856_100

theorem refund2856 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2856≤((n+1)^2-1)^4) (higher : 2857≤J) :
    (200293579761:ℝ)*1406*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1406 m :=
  @refund_from_read n A 2856 2857 J 1406 871 200293579761 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2856 2857 1406 871 prefix2856
      change (∑ i∈Ico 0 102,selected2856 i) ≤ _ at bound
      rwa [paid2856_102] at bound)

#print axioms refund2856

private def prefix2876 (i : ℕ) : ℕ := #[328, 324, 320, 316, 312, 308, 304, 300, 296, 292, 288, 284, 280, 276, 272, 268, 264, 260, 256, 252, 248, 244, 240, 236, 232, 228, 224, 220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 99, 95, 91, 87, 83, 79, 75, 71, 67, 63, 59, 55, 51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 11, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2876 (i : ℕ) : ℕ := rowCredit 2876 2877 1406 (min 881 (prefix2876 i)) i

private theorem chunk2876_0 : ((List.range' 0 4).map selected2876).sum=31936311917 := by
  decide +kernel

private theorem paid2876_4 : (∑ i∈Ico 0 4,selected2876 i)=31936311917 :=
  @append_credit selected2876 0 0 4 0 31936311917 (by decide) (by simp only [Ico_self,sum_empty]) chunk2876_0

private theorem chunk2876_4 : ((List.range' 4 4).map selected2876).sum=28483248670 := by
  decide +kernel

private theorem paid2876_8 : (∑ i∈Ico 0 8,selected2876 i)=60419560587 :=
  @append_credit selected2876 0 4 4 31936311917 28483248670 (by decide) paid2876_4 chunk2876_4

private theorem chunk2876_8 : ((List.range' 8 4).map selected2876).sum=25275315165 := by
  decide +kernel

private theorem paid2876_12 : (∑ i∈Ico 0 12,selected2876 i)=85694875752 :=
  @append_credit selected2876 0 8 4 60419560587 25275315165 (by decide) paid2876_8 chunk2876_8

private theorem chunk2876_12 : ((List.range' 12 4).map selected2876).sum=22300336760 := by
  decide +kernel

private theorem paid2876_16 : (∑ i∈Ico 0 16,selected2876 i)=107995212512 :=
  @append_credit selected2876 0 12 4 85694875752 22300336760 (by decide) paid2876_12 chunk2876_12

private theorem chunk2876_16 : ((List.range' 16 4).map selected2876).sum=19549092806 := by
  decide +kernel

private theorem paid2876_20 : (∑ i∈Ico 0 20,selected2876 i)=127544305318 :=
  @append_credit selected2876 0 16 4 107995212512 19549092806 (by decide) paid2876_16 chunk2876_16

private theorem chunk2876_20 : ((List.range' 20 4).map selected2876).sum=17012394796 := by
  decide +kernel

private theorem paid2876_24 : (∑ i∈Ico 0 24,selected2876 i)=144556700114 :=
  @append_credit selected2876 0 20 4 127544305318 17012394796 (by decide) paid2876_20 chunk2876_20

private theorem chunk2876_24 : ((List.range' 24 4).map selected2876).sum=14680482910 := by
  decide +kernel

private theorem paid2876_28 : (∑ i∈Ico 0 28,selected2876 i)=159237183024 :=
  @append_credit selected2876 0 24 4 144556700114 14680482910 (by decide) paid2876_24 chunk2876_24

private theorem chunk2876_28 : ((List.range' 28 4).map selected2876).sum=12545776267 := by
  decide +kernel

private theorem paid2876_32 : (∑ i∈Ico 0 32,selected2876 i)=171782959291 :=
  @append_credit selected2876 0 28 4 159237183024 12545776267 (by decide) paid2876_28 chunk2876_28

private theorem chunk2876_32 : ((List.range' 32 4).map selected2876).sum=10600879993 := by
  decide +kernel

private theorem paid2876_36 : (∑ i∈Ico 0 36,selected2876 i)=182383839284 :=
  @append_credit selected2876 0 32 4 171782959291 10600879993 (by decide) paid2876_32 chunk2876_32

private theorem chunk2876_36 : ((List.range' 36 4).map selected2876).sum=8838412412 := by
  decide +kernel

private theorem paid2876_40 : (∑ i∈Ico 0 40,selected2876 i)=191222251696 :=
  @append_credit selected2876 0 36 4 182383839284 8838412412 (by decide) paid2876_36 chunk2876_36

private theorem chunk2876_40 : ((List.range' 40 4).map selected2876).sum=7252047996 := by
  decide +kernel

private theorem paid2876_44 : (∑ i∈Ico 0 44,selected2876 i)=198474299692 :=
  @append_credit selected2876 0 40 4 191222251696 7252047996 (by decide) paid2876_40 chunk2876_40

private theorem chunk2876_44 : ((List.range' 44 4).map selected2876).sum=5836021541 := by
  decide +kernel

private theorem paid2876_48 : (∑ i∈Ico 0 48,selected2876 i)=204310321233 :=
  @append_credit selected2876 0 44 4 198474299692 5836021541 (by decide) paid2876_44 chunk2876_44

private theorem chunk2876_48 : ((List.range' 48 4).map selected2876).sum=4584811963 := by
  decide +kernel

private theorem paid2876_52 : (∑ i∈Ico 0 52,selected2876 i)=208895133196 :=
  @append_credit selected2876 0 48 4 204310321233 4584811963 (by decide) paid2876_48 chunk2876_48

private theorem chunk2876_52 : ((List.range' 52 4).map selected2876).sum=3493458291 := by
  decide +kernel

private theorem paid2876_56 : (∑ i∈Ico 0 56,selected2876 i)=212388591487 :=
  @append_credit selected2876 0 52 4 208895133196 3493458291 (by decide) paid2876_52 chunk2876_52

private theorem chunk2876_56 : ((List.range' 56 4).map selected2876).sum=2557519994 := by
  decide +kernel

private theorem paid2876_60 : (∑ i∈Ico 0 60,selected2876 i)=214946111481 :=
  @append_credit selected2876 0 56 4 212388591487 2557519994 (by decide) paid2876_56 chunk2876_56

private theorem chunk2876_60 : ((List.range' 60 4).map selected2876).sum=1772888832 := by
  decide +kernel

private theorem paid2876_64 : (∑ i∈Ico 0 64,selected2876 i)=216719000313 :=
  @append_credit selected2876 0 60 4 214946111481 1772888832 (by decide) paid2876_60 chunk2876_60

private theorem chunk2876_64 : ((List.range' 64 4).map selected2876).sum=1135909454 := by
  decide +kernel

private theorem paid2876_68 : (∑ i∈Ico 0 68,selected2876 i)=217854909767 :=
  @append_credit selected2876 0 64 4 216719000313 1135909454 (by decide) paid2876_64 chunk2876_64

private theorem chunk2876_68 : ((List.range' 68 4).map selected2876).sum=643331271 := by
  decide +kernel

private theorem paid2876_72 : (∑ i∈Ico 0 72,selected2876 i)=218498241038 :=
  @append_credit selected2876 0 68 4 217854909767 643331271 (by decide) paid2876_68 chunk2876_68

private theorem chunk2876_72 : ((List.range' 72 4).map selected2876).sum=292314388 := by
  decide +kernel

private theorem paid2876_76 : (∑ i∈Ico 0 76,selected2876 i)=218790555426 :=
  @append_credit selected2876 0 72 4 218498241038 292314388 (by decide) paid2876_72 chunk2876_72

private theorem chunk2876_76 : ((List.range' 76 4).map selected2876).sum=80391646 := by
  decide +kernel

private theorem paid2876_80 : (∑ i∈Ico 0 80,selected2876 i)=218870947072 :=
  @append_credit selected2876 0 76 4 218790555426 80391646 (by decide) paid2876_76 chunk2876_76

private theorem chunk2876_80 : ((List.range' 80 4).map selected2876).sum=3617727 := by
  decide +kernel

private theorem paid2876_84 : (∑ i∈Ico 0 84,selected2876 i)=218874564799 :=
  @append_credit selected2876 0 80 4 218870947072 3617727 (by decide) paid2876_80 chunk2876_80

private theorem chunk2876_84 : ((List.range' 84 4).map selected2876).sum=0 := by
  decide +kernel

private theorem paid2876_88 : (∑ i∈Ico 0 88,selected2876 i)=218874564799 :=
  @append_credit selected2876 0 84 4 218874564799 0 (by decide) paid2876_84 chunk2876_84

private theorem chunk2876_88 : ((List.range' 88 4).map selected2876).sum=0 := by
  decide +kernel

private theorem paid2876_92 : (∑ i∈Ico 0 92,selected2876 i)=218874564799 :=
  @append_credit selected2876 0 88 4 218874564799 0 (by decide) paid2876_88 chunk2876_88

private theorem chunk2876_92 : ((List.range' 92 4).map selected2876).sum=0 := by
  decide +kernel

private theorem paid2876_96 : (∑ i∈Ico 0 96,selected2876 i)=218874564799 :=
  @append_credit selected2876 0 92 4 218874564799 0 (by decide) paid2876_92 chunk2876_92

private theorem chunk2876_96 : ((List.range' 96 4).map selected2876).sum=0 := by
  decide +kernel

private theorem paid2876_100 : (∑ i∈Ico 0 100,selected2876 i)=218874564799 :=
  @append_credit selected2876 0 96 4 218874564799 0 (by decide) paid2876_96 chunk2876_96

private theorem chunk2876_100 : ((List.range' 100 2).map selected2876).sum=0 := by
  decide +kernel

private theorem paid2876_102 : (∑ i∈Ico 0 102,selected2876 i)=218874564799 :=
  @append_credit selected2876 0 100 2 218874564799 0 (by decide) paid2876_100 chunk2876_100

theorem refund2876 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2876≤((n+1)^2-1)^4) (higher : 2877≤J) :
    (218874564799:ℝ)*1406*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1406 m :=
  @refund_from_read n A 2876 2877 J 1406 881 218874564799 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2876 2877 1406 881 prefix2876
      change (∑ i∈Ico 0 102,selected2876 i) ≤ _ at bound
      rwa [paid2876_102] at bound)

#print axioms refund2876

end OppermannP2.D9Terminal.H714
