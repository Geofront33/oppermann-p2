import SpacedQuoteArchive

namespace PromotedCutoff.SpacedQuoteProfile

open OppermannP2 HalfTerminalQuadratic Shared

def BanksSound (spacing : ℕ) (frames : ℕ → TerminalWords)
    (banks : List (ℕ → ℕ → List Profile)) : Prop :=
  ∀ bank ∈ banks, BankSound spacing bank frames

theorem BanksSound.nil {spacing : ℕ} {frames : ℕ → TerminalWords} :
    BanksSound spacing frames [] := by
  intro bank member
  exact (List.not_mem_nil member).elim

theorem BanksSound.cons {spacing : ℕ} {frames : ℕ → TerminalWords}
    {bank : ℕ → ℕ → List Profile} {banks : List (ℕ → ℕ → List Profile)}
    (head : BankSound spacing bank frames) (tail : BanksSound spacing frames banks) :
    BanksSound spacing frames (bank :: banks) := by
  intro queried member
  rcases List.mem_cons.mp member with same | inTail
  · exact same.symm ▸ head
  · exact tail queried inTail

/-- Choosing one bank by a stage-dependent index preserves the quote
guarantee. An index outside the array selects the empty bank. -/
theorem BanksSound.choose {spacing : ℕ} {frames : ℕ → TerminalWords}
    {banks : Array (ℕ → ℕ → List Profile)} (certified : BanksSound spacing frames banks.toList)
    (index : ℕ → ℕ) :
    BankSound spacing (fun stage group => (banks[index stage]?.getD (fun _ _ => [])) stage group)
      frames := by
  intro stage group r member slot live chosen
  change r ∈ (banks[index stage]?.getD (fun _ _ => [])) stage group at member
  by_cases fits : index stage < banks.size
  · rw [Array.getElem?_eq_getElem fits, Option.getD_some] at member
    exact @certified _ (Array.getElem_mem_toList fits) stage group r member slot live chosen
  · have outside := Array.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt fits)
    rw [outside, Option.getD_none] at member
    exact (List.not_mem_nil member).elim

end PromotedCutoff.SpacedQuoteProfile
