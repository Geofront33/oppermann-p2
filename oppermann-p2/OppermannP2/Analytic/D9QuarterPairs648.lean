import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H648

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def prefix2592 (i : ℕ) : ℕ := #[186, 182, 178, 174, 170, 166, 162, 158, 154, 150, 146, 142, 138, 134, 130, 126, 122, 118, 114, 110, 106, 102, 98, 94, 90, 86, 82, 78, 74, 70, 66, 62, 58, 54, 50, 46, 42, 38, 34, 30, 26, 22, 18, 14, 10, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2592 (i : ℕ) : ℕ := rowCredit 2592 2593 1265 (min 739 (prefix2592 i)) i

private theorem chunk2592_0 : ((List.range' 0 4).map selected2592).sum=13855584005 := by
  decide +kernel

private theorem paid2592_4 : (∑ i∈Ico 0 4,selected2592 i)=13855584005 :=
  @append_credit selected2592 0 0 4 0 13855584005 (by decide) (by simp only [Ico_self,sum_empty]) chunk2592_0

private theorem chunk2592_4 : ((List.range' 4 4).map selected2592).sum=11380584913 := by
  decide +kernel

private theorem paid2592_8 : (∑ i∈Ico 0 8,selected2592 i)=25236168918 :=
  @append_credit selected2592 0 4 4 13855584005 11380584913 (by decide) paid2592_4 chunk2592_4

private theorem chunk2592_8 : ((List.range' 8 4).map selected2592).sum=9173911726 := by
  decide +kernel

private theorem paid2592_12 : (∑ i∈Ico 0 12,selected2592 i)=34410080644 :=
  @append_credit selected2592 0 8 4 25236168918 9173911726 (by decide) paid2592_8 chunk2592_8

private theorem chunk2592_12 : ((List.range' 12 4).map selected2592).sum=7225137105 := by
  decide +kernel

private theorem paid2592_16 : (∑ i∈Ico 0 16,selected2592 i)=41635217749 :=
  @append_credit selected2592 0 12 4 34410080644 7225137105 (by decide) paid2592_12 chunk2592_12

private theorem chunk2592_16 : ((List.range' 16 4).map selected2592).sum=5525556761 := by
  decide +kernel

private theorem paid2592_20 : (∑ i∈Ico 0 20,selected2592 i)=47160774510 :=
  @append_credit selected2592 0 16 4 41635217749 5525556761 (by decide) paid2592_16 chunk2592_16

private theorem chunk2592_20 : ((List.range' 20 4).map selected2592).sum=4066962117 := by
  decide +kernel

private theorem paid2592_24 : (∑ i∈Ico 0 24,selected2592 i)=51227736627 :=
  @append_credit selected2592 0 20 4 47160774510 4066962117 (by decide) paid2592_20 chunk2592_20

private theorem chunk2592_24 : ((List.range' 24 4).map selected2592).sum=2841688467 := by
  decide +kernel

private theorem paid2592_28 : (∑ i∈Ico 0 28,selected2592 i)=54069425094 :=
  @append_credit selected2592 0 24 4 51227736627 2841688467 (by decide) paid2592_24 chunk2592_24

private theorem chunk2592_28 : ((List.range' 28 4).map selected2592).sum=1843273628 := by
  decide +kernel

private theorem paid2592_32 : (∑ i∈Ico 0 32,selected2592 i)=55912698722 :=
  @append_credit selected2592 0 28 4 54069425094 1843273628 (by decide) paid2592_28 chunk2592_28

private theorem chunk2592_32 : ((List.range' 32 4).map selected2592).sum=1065851473 := by
  decide +kernel

private theorem paid2592_36 : (∑ i∈Ico 0 36,selected2592 i)=56978550195 :=
  @append_credit selected2592 0 32 4 55912698722 1065851473 (by decide) paid2592_32 chunk2592_32

private theorem chunk2592_36 : ((List.range' 36 4).map selected2592).sum=504255322 := by
  decide +kernel

private theorem paid2592_40 : (∑ i∈Ico 0 40,selected2592 i)=57482805517 :=
  @append_credit selected2592 0 36 4 56978550195 504255322 (by decide) paid2592_36 chunk2592_36

private theorem chunk2592_40 : ((List.range' 40 4).map selected2592).sum=154129601 := by
  decide +kernel

private theorem paid2592_44 : (∑ i∈Ico 0 44,selected2592 i)=57636935118 :=
  @append_credit selected2592 0 40 4 57482805517 154129601 (by decide) paid2592_40 chunk2592_40

private theorem chunk2592_44 : ((List.range' 44 4).map selected2592).sum=10955136 := by
  decide +kernel

private theorem paid2592_48 : (∑ i∈Ico 0 48,selected2592 i)=57647890254 :=
  @append_credit selected2592 0 44 4 57636935118 10955136 (by decide) paid2592_44 chunk2592_44

private theorem chunk2592_48 : ((List.range' 48 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_52 : (∑ i∈Ico 0 52,selected2592 i)=57647890254 :=
  @append_credit selected2592 0 48 4 57647890254 0 (by decide) paid2592_48 chunk2592_48

private theorem chunk2592_52 : ((List.range' 52 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_56 : (∑ i∈Ico 0 56,selected2592 i)=57647890254 :=
  @append_credit selected2592 0 52 4 57647890254 0 (by decide) paid2592_52 chunk2592_52

private theorem chunk2592_56 : ((List.range' 56 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_60 : (∑ i∈Ico 0 60,selected2592 i)=57647890254 :=
  @append_credit selected2592 0 56 4 57647890254 0 (by decide) paid2592_56 chunk2592_56

private theorem chunk2592_60 : ((List.range' 60 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_64 : (∑ i∈Ico 0 64,selected2592 i)=57647890254 :=
  @append_credit selected2592 0 60 4 57647890254 0 (by decide) paid2592_60 chunk2592_60

private theorem chunk2592_64 : ((List.range' 64 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_68 : (∑ i∈Ico 0 68,selected2592 i)=57647890254 :=
  @append_credit selected2592 0 64 4 57647890254 0 (by decide) paid2592_64 chunk2592_64

private theorem chunk2592_68 : ((List.range' 68 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_72 : (∑ i∈Ico 0 72,selected2592 i)=57647890254 :=
  @append_credit selected2592 0 68 4 57647890254 0 (by decide) paid2592_68 chunk2592_68

private theorem chunk2592_72 : ((List.range' 72 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_76 : (∑ i∈Ico 0 76,selected2592 i)=57647890254 :=
  @append_credit selected2592 0 72 4 57647890254 0 (by decide) paid2592_72 chunk2592_72

private theorem chunk2592_76 : ((List.range' 76 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_80 : (∑ i∈Ico 0 80,selected2592 i)=57647890254 :=
  @append_credit selected2592 0 76 4 57647890254 0 (by decide) paid2592_76 chunk2592_76

private theorem chunk2592_80 : ((List.range' 80 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_84 : (∑ i∈Ico 0 84,selected2592 i)=57647890254 :=
  @append_credit selected2592 0 80 4 57647890254 0 (by decide) paid2592_80 chunk2592_80

private theorem chunk2592_84 : ((List.range' 84 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_88 : (∑ i∈Ico 0 88,selected2592 i)=57647890254 :=
  @append_credit selected2592 0 84 4 57647890254 0 (by decide) paid2592_84 chunk2592_84

private theorem chunk2592_88 : ((List.range' 88 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_92 : (∑ i∈Ico 0 92,selected2592 i)=57647890254 :=
  @append_credit selected2592 0 88 4 57647890254 0 (by decide) paid2592_88 chunk2592_88

private theorem chunk2592_92 : ((List.range' 92 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_96 : (∑ i∈Ico 0 96,selected2592 i)=57647890254 :=
  @append_credit selected2592 0 92 4 57647890254 0 (by decide) paid2592_92 chunk2592_92

private theorem chunk2592_96 : ((List.range' 96 4).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_100 : (∑ i∈Ico 0 100,selected2592 i)=57647890254 :=
  @append_credit selected2592 0 96 4 57647890254 0 (by decide) paid2592_96 chunk2592_96

private theorem chunk2592_100 : ((List.range' 100 2).map selected2592).sum=0 := by
  decide +kernel

private theorem paid2592_102 : (∑ i∈Ico 0 102,selected2592 i)=57647890254 :=
  @append_credit selected2592 0 100 2 57647890254 0 (by decide) paid2592_100 chunk2592_100

theorem refund2592 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2592≤((n+1)^2-1)^4) (higher : 2593≤J) :
    (57647890254:ℝ)*1265*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1265 m :=
  @refund_from_read n A 2592 2593 J 1265 739 57647890254 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2592 2593 1265 739 prefix2592
      change (∑ i∈Ico 0 102,selected2592 i) ≤ _ at bound
      rwa [paid2592_102] at bound)

#print axioms refund2592

private def prefix2596 (i : ℕ) : ℕ := #[188, 184, 180, 176, 172, 168, 164, 160, 156, 152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92, 88, 84, 80, 76, 72, 68, 64, 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

private def selected2596 (i : ℕ) : ℕ := rowCredit 2596 2597 1265 (min 741 (prefix2596 i)) i

private theorem chunk2596_0 : ((List.range' 0 4).map selected2596).sum=14157016939 := by
  decide +kernel

private theorem paid2596_4 : (∑ i∈Ico 0 4,selected2596 i)=14157016939 :=
  @append_credit selected2596 0 0 4 0 14157016939 (by decide) (by simp only [Ico_self,sum_empty]) chunk2596_0

private theorem chunk2596_4 : ((List.range' 4 4).map selected2596).sum=11652923870 := by
  decide +kernel

private theorem paid2596_8 : (∑ i∈Ico 0 8,selected2596 i)=25809940809 :=
  @append_credit selected2596 0 4 4 14157016939 11652923870 (by decide) paid2596_4 chunk2596_4

private theorem chunk2596_8 : ((List.range' 8 4).map selected2596).sum=9417804000 := by
  decide +kernel

private theorem paid2596_12 : (∑ i∈Ico 0 12,selected2596 i)=35227744809 :=
  @append_credit selected2596 0 8 4 25809940809 9417804000 (by decide) paid2596_8 chunk2596_8

private theorem chunk2596_12 : ((List.range' 12 4).map selected2596).sum=7441155683 := by
  decide +kernel

private theorem paid2596_16 : (∑ i∈Ico 0 16,selected2596 i)=42668900492 :=
  @append_credit selected2596 0 12 4 35227744809 7441155683 (by decide) paid2596_12 chunk2596_12

private theorem chunk2596_16 : ((List.range' 16 4).map selected2596).sum=5714222082 := by
  decide +kernel

private theorem paid2596_20 : (∑ i∈Ico 0 20,selected2596 i)=48383122574 :=
  @append_credit selected2596 0 16 4 42668900492 5714222082 (by decide) paid2596_16 chunk2596_16

private theorem chunk2596_20 : ((List.range' 20 4).map selected2596).sum=4228735710 := by
  decide +kernel

private theorem paid2596_24 : (∑ i∈Ico 0 24,selected2596 i)=52611858284 :=
  @append_credit selected2596 0 20 4 48383122574 4228735710 (by decide) paid2596_20 chunk2596_20

private theorem chunk2596_24 : ((List.range' 24 4).map selected2596).sum=2976960887 := by
  decide +kernel

private theorem paid2596_28 : (∑ i∈Ico 0 28,selected2596 i)=55588819171 :=
  @append_credit selected2596 0 24 4 52611858284 2976960887 (by decide) paid2596_24 chunk2596_24

private theorem chunk2596_28 : ((List.range' 28 4).map selected2596).sum=1952378905 := by
  decide +kernel

private theorem paid2596_32 : (∑ i∈Ico 0 32,selected2596 i)=57541198076 :=
  @append_credit selected2596 0 28 4 55588819171 1952378905 (by decide) paid2596_28 chunk2596_28

private theorem chunk2596_32 : ((List.range' 32 4).map selected2596).sum=1149061648 := by
  decide +kernel

private theorem paid2596_36 : (∑ i∈Ico 0 36,selected2596 i)=58690259724 :=
  @append_credit selected2596 0 32 4 57541198076 1149061648 (by decide) paid2596_32 chunk2596_32

private theorem chunk2596_36 : ((List.range' 36 4).map selected2596).sum=561774537 := by
  decide +kernel

private theorem paid2596_40 : (∑ i∈Ico 0 40,selected2596 i)=59252034261 :=
  @append_credit selected2596 0 36 4 58690259724 561774537 (by decide) paid2596_36 chunk2596_36

private theorem chunk2596_40 : ((List.range' 40 4).map selected2596).sum=186097132 := by
  decide +kernel

private theorem paid2596_44 : (∑ i∈Ico 0 44,selected2596 i)=59438131393 :=
  @append_credit selected2596 0 40 4 59252034261 186097132 (by decide) paid2596_40 chunk2596_40

private theorem chunk2596_44 : ((List.range' 44 4).map selected2596).sum=18208268 := by
  decide +kernel

private theorem paid2596_48 : (∑ i∈Ico 0 48,selected2596 i)=59456339661 :=
  @append_credit selected2596 0 44 4 59438131393 18208268 (by decide) paid2596_44 chunk2596_44

private theorem chunk2596_48 : ((List.range' 48 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_52 : (∑ i∈Ico 0 52,selected2596 i)=59456339661 :=
  @append_credit selected2596 0 48 4 59456339661 0 (by decide) paid2596_48 chunk2596_48

private theorem chunk2596_52 : ((List.range' 52 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_56 : (∑ i∈Ico 0 56,selected2596 i)=59456339661 :=
  @append_credit selected2596 0 52 4 59456339661 0 (by decide) paid2596_52 chunk2596_52

private theorem chunk2596_56 : ((List.range' 56 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_60 : (∑ i∈Ico 0 60,selected2596 i)=59456339661 :=
  @append_credit selected2596 0 56 4 59456339661 0 (by decide) paid2596_56 chunk2596_56

private theorem chunk2596_60 : ((List.range' 60 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_64 : (∑ i∈Ico 0 64,selected2596 i)=59456339661 :=
  @append_credit selected2596 0 60 4 59456339661 0 (by decide) paid2596_60 chunk2596_60

private theorem chunk2596_64 : ((List.range' 64 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_68 : (∑ i∈Ico 0 68,selected2596 i)=59456339661 :=
  @append_credit selected2596 0 64 4 59456339661 0 (by decide) paid2596_64 chunk2596_64

private theorem chunk2596_68 : ((List.range' 68 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_72 : (∑ i∈Ico 0 72,selected2596 i)=59456339661 :=
  @append_credit selected2596 0 68 4 59456339661 0 (by decide) paid2596_68 chunk2596_68

private theorem chunk2596_72 : ((List.range' 72 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_76 : (∑ i∈Ico 0 76,selected2596 i)=59456339661 :=
  @append_credit selected2596 0 72 4 59456339661 0 (by decide) paid2596_72 chunk2596_72

private theorem chunk2596_76 : ((List.range' 76 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_80 : (∑ i∈Ico 0 80,selected2596 i)=59456339661 :=
  @append_credit selected2596 0 76 4 59456339661 0 (by decide) paid2596_76 chunk2596_76

private theorem chunk2596_80 : ((List.range' 80 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_84 : (∑ i∈Ico 0 84,selected2596 i)=59456339661 :=
  @append_credit selected2596 0 80 4 59456339661 0 (by decide) paid2596_80 chunk2596_80

private theorem chunk2596_84 : ((List.range' 84 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_88 : (∑ i∈Ico 0 88,selected2596 i)=59456339661 :=
  @append_credit selected2596 0 84 4 59456339661 0 (by decide) paid2596_84 chunk2596_84

private theorem chunk2596_88 : ((List.range' 88 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_92 : (∑ i∈Ico 0 92,selected2596 i)=59456339661 :=
  @append_credit selected2596 0 88 4 59456339661 0 (by decide) paid2596_88 chunk2596_88

private theorem chunk2596_92 : ((List.range' 92 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_96 : (∑ i∈Ico 0 96,selected2596 i)=59456339661 :=
  @append_credit selected2596 0 92 4 59456339661 0 (by decide) paid2596_92 chunk2596_92

private theorem chunk2596_96 : ((List.range' 96 4).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_100 : (∑ i∈Ico 0 100,selected2596 i)=59456339661 :=
  @append_credit selected2596 0 96 4 59456339661 0 (by decide) paid2596_96 chunk2596_96

private theorem chunk2596_100 : ((List.range' 100 2).map selected2596).sum=0 := by
  decide +kernel

private theorem paid2596_102 : (∑ i∈Ico 0 102,selected2596 i)=59456339661 :=
  @append_credit selected2596 0 100 2 59456339661 0 (by decide) paid2596_100 chunk2596_100

theorem refund2596 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^2596≤((n+1)^2-1)^4) (higher : 2597≤J) :
    (59456339661:ℝ)*1265*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) 1265 m :=
  @refund_from_read n A 2596 2597 J 1265 741 59456339661 hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le 2596 2597 1265 741 prefix2596
      change (∑ i∈Ico 0 102,selected2596 i) ≤ _ at bound
      rwa [paid2596_102] at bound)

#print axioms refund2596

end OppermannP2.D9Terminal.H648
