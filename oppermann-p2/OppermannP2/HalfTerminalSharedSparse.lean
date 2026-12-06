import OppermannP2.HalfTerminalSharedWitness

/-! To certify the marked recurrence, retain the entries that are read by
a selected offer. The other entries can use the hard-sieve fallback. -/

namespace OppermannP2.HalfTerminalQuadratic.Shared

open LegendreP2 LegendreP2.FiniteSieve

def completeMarks (trim : ℕ) (g : Group) (base : Table) (stored : TerminalWords)
    (kept : ℕ → ℕ → Bool → Bool) : TerminalWords :=
  ⟨stored.hard, fun m s up =>
    if kept m s up then stored.marks m s up
    else fallback stored.hard base s (g.score-2*trim) (Rebate.residual trim s m) up⟩

theorem completeMarks_at {trim m s : ℕ} {g : Group} {base : Table}
    {stored : TerminalWords} {kept : ℕ → ℕ → Bool → Bool} {up : Bool}
    (present : kept m s up = true) :
    (completeMarks trim g base stored kept).marks m s up = stored.marks m s up := by
  simp only [completeMarks, present, ite_true]

theorem completeMarks_witnesses {trim Q level cap M : ℕ} {initial : Bool} {g : Group}
    {base : Table} {old stored : TerminalWords} {kept : ℕ → ℕ → Bool → Bool}
    {route : ℕ → ℕ → Bool → UInt8}
    (checked : ∀ {s m up}, m < 3 → (m+1)*g.score ≤ s → s ≤ terminalHigh →
      kept m s up = true →
      checkMark trim Q level cap M s m old (completeMarks trim g base stored kept)
        base initial up g (route m s up) = true) :
    ∀ {s m up}, m < 3 → (m+1)*g.score ≤ s → s ≤ terminalHigh →
      ∃ offer : MarkOffer, offer.checked trim Q level cap M s m old
        (completeMarks trim g base stored kept) base initial up g := by
  intro s m up small live fits
  cases present : kept m s up
  · exact ⟨.fallback, by simp [MarkOffer.checked, completeMarks, present]⟩
  · have accepted := checked small live fits present
    unfold checkMark at accepted
    split at accepted
    next => contradiction
    next offer _ => exact ⟨offer, of_decide_eq_true accepted⟩

#print axioms completeMarks_at
#print axioms completeMarks_witnesses

end OppermannP2.HalfTerminalQuadratic.Shared
