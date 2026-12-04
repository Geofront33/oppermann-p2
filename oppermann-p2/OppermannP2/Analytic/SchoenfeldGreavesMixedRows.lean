import OppermannP2.Analytic.SchoenfeldGreavesMixedGroups
import OppermannP2.HalfGreavesMixed128
import OppermannP2.HalfGreavesMixed64

/-! Use the existing checked mixed columns and margins with independent
reciprocal mass estimates on the prime groups. -/

namespace OppermannP2.HalfGreaves.MixedFamily

open FullExact (packetCount PacketMargin)
open MixedPhysical (GroupCertificates)
open SchoenfeldUpstream (MixedReciprocalError mixed_groups_to_3200 mixed_groups_to_3264)

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

attribute [local irreducible] MixedPhysical.cost checkColumn

namespace Family128

private theorem margin (i : Fin 6) : PacketMargin (profile.row i)
    (MixedPhysical.cost (profile.row i) .eight (bounds i)) := by
  fin_cases i
  · exact MixedPhysical.Row38.positive
  · exact MixedRow39.positive
  · exact MixedRow40.positive
  · exact MixedRow41.positive
  · exact MixedRow42.positive
  · exact MixedRow43.positive

private theorem holds_of_groups (prefixError : MarkPrefixBound) (i : Fin 6)
    (groups : GroupCertificates (profile.extra i)) {n : ℕ}
    (rowInput : InFiniteScore (profile.row i).lo (profile.row i).hi n) : HoldsAt n := by
  apply row_of_columns_of_groups prefixError i groups _ (margin i) rowInput
  intro c hc
  have cap : packetCount (profile.row i) ≤ 340 := by fin_cases i <;> decide
  have registered := through340 ⟨c,hc.trans_le cap⟩
  change check (0+c) = true at registered
  simpa only [Nat.zero_add,check] using registered

private theorem first_five_cap (i : Fin 5) : profile.extra ⟨i.val,i.isLt.trans (by decide)⟩ ≤ 6 := by
  fin_cases i <;> decide

/-- Rows 38–42 use only the six analytic blocks ending at score 3200. -/
theorem holds_through_12416 (prefixError : MarkPrefixBound) {n : ℕ}
    (score : InFiniteScore 11776 12416 n) : HoldsAt n := by
  apply score_chain («width»:=128) (size:=5) (by decide) score
  intro i hi rowInput
  let j : Fin 6 := ⟨i,by omega⟩
  have cap : profile.extra j ≤ 6 := first_five_cap ⟨i,hi⟩
  exact holds_of_groups prefixError j (mixed_groups_to_3200 cap) rowInput

/-- Row 43 adds one analytic block, from scores 3200 through 3264. -/
theorem row43_of_last_block (prefixError : MarkPrefixBound) (last : MixedReciprocalError 3200 3264)
    {n : ℕ} (score : InFiniteScore 12416 12544 n) : HoldsAt n :=
  holds_of_groups prefixError ⟨5,by decide⟩ (mixed_groups_to_3264 (by decide) last) score

theorem holds_of_last_block (prefixError : MarkPrefixBound) (last : MixedReciprocalError 3200 3264)
    {n : ℕ} (score : InFiniteScore 11776 12544 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^12416
  · exact holds_through_12416 prefixError ⟨score.1,earlier⟩
  · exact row43_of_last_block prefixError last ⟨(lt_of_not_ge earlier).le,score.2⟩

end Family128

namespace Family64

private theorem profile_fits (i : Fin 8) : profile.extra i ≤ 6 ∧ packetCount (profile.row i) ≤ 356 := by
  fin_cases i <;> decide

private theorem margin (i : Fin 8) : PacketMargin (profile.row i)
    (MixedPhysical.cost (profile.row i) .eight (bounds i)) := by
  fin_cases i
  · exact MixedRow44.positive
  · exact MixedRow45.positive
  · exact MixedRow46.positive
  · exact MixedRow47.positive
  · exact MixedRow48.positive
  · exact MixedRow49.positive
  · exact MixedRow50.positive
  · exact MixedRow51.positive

theorem holds_of_prefix (prefixError : MarkPrefixBound) {n : ℕ}
    (score : InFiniteScore 12544 13056 n) : HoldsAt n := by
  apply score_chain («width»:=64) (size:=8) (by decide) score
  intro i hi rowInput
  let j : Fin 8 := ⟨i,hi⟩
  obtain ⟨extra,cap⟩ := profile_fits j
  apply row_of_columns_of_groups prefixError j (mixed_groups_to_3200 extra) _ (margin j) rowInput
  intro c hc
  have registered := through356 ⟨c,hc.trans_le cap⟩
  change check (0+c) = true at registered
  simpa only [Nat.zero_add,check] using registered

end Family64

#print axioms Family128.holds_through_12416
#print axioms Family128.holds_of_last_block
#print axioms Family64.holds_of_prefix

end OppermannP2.HalfGreaves.MixedFamily
