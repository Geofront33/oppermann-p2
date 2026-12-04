import OppermannP2.HalfTerminalQuadraticPackedStage
import OppermannP2.HalfTerminalQuadraticPackedHard
import OppermannP2.HalfTerminalQuadraticStepCheck
import OppermannP2.HalfTerminalQuadraticPackedReadout

/-! The last eligible stage supplies the least offer when the residual stays above the new weight. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2.FiniteSieve
open LegendreP2.Joint.Direct25 (term)
open private stepAt from OppermannP2.HalfTerminalQuadraticPackedHard
open private foldMin_le_member from OppermannP2.HalfTerminalQuadraticStepCheck
open private hardAtTop from OppermannP2.HalfTerminalQuadraticPilot

set_option Elab.async false

private theorem scan_pos_le (Q s : ℕ) (g : Group) (t : Table) (layers : ℕ) :
    (scan Q g t true s layers).2 ≤ t.pos s := by
  induction layers with
  | zero => rfl
  | succ layers ih =>
    unfold scan
    split
    · exact (min_le_left _ _).trans ih
    · exact ih

private theorem hard_pos_le {Q top s : ℕ} (g : Group) (t : Table) (live : s ≤ top) :
    (step Q top g t).pos s ≤ t.pos s := by
  rw [(stepAt Q top g t live).1]
  unfold best
  split
  · rfl
  · exact scan_pos_le Q s g t _

private theorem firstOffer_eq (old : TerminalWords) (base : Table) (initial : Bool)
    {Q previousWeight s : ℕ} {g : Group}
    (room : ((g.score-944:ℕ):ℤ) ≤ channelResidual s 0) :
    old.compactTruncated base initial true Q previousWeight s 0 0 g=old.marks 0 s true := by
  have correction : old.correction Q s 0 0 g=0 := by
    unfold TerminalWords.correction
    split
    · simp only [zero_add,Nat.cast_one,one_mul,max_eq_left (sub_nonpos.mpr room),zero_mul]
    · rfl
  simp [TerminalWords.compactTruncated,term,TerminalWords.compactChild,LegendreP2.FiniteSieve.flip,correction]

theorem TerminalWords.compactAdvance_rawOffer_le (old : TerminalWords) (base : Table) (initial : Bool)
    {Q level previousWeight s span : ℕ} {g : Group}
    (live : s ≤ terminalHigh) (room : ((g.score-944:ℕ):ℤ) ≤ channelResidual s 0) :
    rawOffer (old.compactAdvance base initial Q level previousWeight g) s span ≤ rawOffer old s span := by
  have eligible : truncationAvailable g s 0 0 true := by
    refine ⟨Nat.zero_le _,Or.inl (by decide),?_⟩
    intro _ tooSmall
    simp only [Nat.zero_add,Nat.cast_one,one_mul] at tooSmall
    exact False.elim ((not_lt_of_ge room) tooSmall)
  have mark : (old.compactAdvance base initial Q level previousWeight g).marks 0 s true ≤
      old.marks 0 s true := by
    simp only [TerminalWords.compactAdvance,nextMark,TerminalWords.compactOffers]
    apply foldMin_le_member
    refine List.mem_append.mpr (Or.inl (List.mem_filterMap.mpr ⟨0,by simp,?_⟩))
    rw [ite_eq_left eligible,firstOffer_eq old base initial room]
  have hard : (old.compactAdvance base initial Q level previousWeight g).hard.pos s ≤ old.hard.pos s :=
    hard_pos_le g old.hard live
  exact add_le_add mark (mul_le_mul_of_nonneg_left hard (Int.natCast_nonneg span))

theorem TerminalWords.advance_rawOffer_le (old : TerminalWords) (base : Table) (initial : Bool)
    {Q level previousWeight M s span : ℕ} {g : Group}
    (live : s ≤ terminalHigh) (room : ((g.score-944:ℕ):ℤ) ≤ channelResidual s 0) :
    rawOffer (old.advance base initial Q level previousWeight M g) s span ≤ rawOffer old s span := by
  have eligible : truncationAvailable g s 0 0 true := by
    refine ⟨Nat.zero_le _,Or.inl (by decide),?_⟩
    intro _ tooSmall
    simp only [Nat.zero_add,Nat.cast_one,one_mul] at tooSmall
    exact False.elim ((not_lt_of_ge room) tooSmall)
  have correction : old.correction Q s 0 0 g=0 := by
    unfold TerminalWords.correction
    split
    · simp only [zero_add,Nat.cast_one,one_mul,max_eq_left (sub_nonpos.mpr room),zero_mul]
    · rfl
  have previous : old.truncated base initial true Q previousWeight s 0 0 g (old.correction Q s 0 0 g)=
      old.marks 0 s true := by
    simp [TerminalWords.truncated,term,TerminalWords.childAt,LegendreP2.FiniteSieve.flip,correction]
  have mark : (old.advance base initial Q level previousWeight M g).marks 0 s true ≤ old.marks 0 s true := by
    simp only [TerminalWords.advance,nextMark,localMark]
    apply foldMin_le_member
    exact List.mem_append_left _ (List.mem_map.mpr
      ⟨0,List.mem_filter.mpr ⟨by simp,decide_eq_true eligible⟩,previous⟩)
  have ordinary : best Q terminalHigh g old.hard true s ≤ old.hard.pos s := by
    rw [←(stepAt Q terminalHigh g old.hard live).1]
    exact hard_pos_le g old.hard live
  have hard : (old.advance base initial Q level previousWeight M g).hard.pos s ≤ old.hard.pos s := by
    rw [TerminalWords.advance,(terminalHardAfter_at Q M g old.hard live).1]
    unfold hardAt hardAtTop
    dsimp only
    have first : (if s+g.score ≤ terminalHigh then
        min (best Q terminalHigh g old.hard true s)
          (occupiedPrice Q M g (old.hard.pos s) (old.hard.neg (s+g.score)))
        else best Q terminalHigh g old.hard true s) ≤ old.hard.pos s := by
      split
      · exact (min_le_left _ _).trans ordinary
      · exact ordinary
    split
    · exact (min_le_left _ _).trans first
    · exact first
  exact add_le_add mark (mul_le_mul_of_nonneg_left hard (Int.natCast_nonneg span))

theorem rawOffer_of_later_stage {saved : ℕ → TerminalWords} {s span first last : ℕ}
    (order : first ≤ last)
    (steps : ∀ j, first ≤ j → j < last → rawOffer (saved (j+1)) s span ≤ rawOffer (saved j) s span) :
    rawOffer (saved last) s span ≤ rawOffer (saved first) s span := by
  induction last, order using Nat.le_induction with
  | base => rfl
  | succ j lower ih =>
    exact (steps j lower (by omega)).trans (ih (fun k start stop => steps k start (by omega)))

#print axioms TerminalWords.compactAdvance_rawOffer_le
#print axioms TerminalWords.advance_rawOffer_le
#print axioms rawOffer_of_later_stage

end OppermannP2.HalfTerminalQuadratic
