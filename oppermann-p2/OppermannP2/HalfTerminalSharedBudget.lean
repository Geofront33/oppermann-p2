import OppermannP2.HalfTerminalSharedRow

/-! The finite score cover and the directed margin are checked on a short
list of row budgets before supplying the physical and prime-mass bounds. -/

namespace OppermannP2.HalfTerminalQuadratic.Shared

open LegendreP2 LegendreP2.FiniteSieve HalfJoint

structure Budget where
  lo : ℕ
  hi : ℕ
  base : ℕ
  debit : ℕ

def Budget.positive (b : Budget) : Prop :=
  b.debit + squareWords b.lo b.hi 13 (b.hi-480) Grid.Q < grossWord b.base b.hi (b.hi-480)

instance (b : Budget) : Decidable b.positive := by unfold Budget.positive; infer_instance

def Budget.valid (b : Budget) : Prop :=
  4992 ≤ b.lo ∧ b.lo ≤ b.hi ∧ b.hi ≤ b.lo+128 ∧ b.hi ≤ 31296 ∧ b.positive

instance (b : Budget) : Decidable b.valid := by unfold Budget.valid; infer_instance

def covers : List Budget → ℕ → ℕ → Bool
  | [], start, stop => decide (start = stop)
  | b :: tail, start, stop => decide (b.valid ∧ b.lo = start) && covers tail b.hi stop

theorem hit_budget {bs : List Budget} {start stop n : ℕ}
    (scan : covers bs start stop = true) (band : InFiniteScore start stop n)
    (nonempty : bs ≠ []) :
    ∃ b ∈ bs, b.valid ∧ InFiniteScore b.lo b.hi n := by
  induction bs generalizing start with
  | nil => exact (nonempty rfl).elim
  | cons b tail ih =>
    obtain ⟨first, following⟩ := Bool.and_eq_true_iff.mp scan
    obtain ⟨valid, eq⟩ := of_decide_eq_true first
    by_cases close : (n+1)^128 ≤ 2^b.hi
    · exact ⟨b, List.mem_cons_self, valid, eq ▸ band.1, close⟩
    · have more : tail ≠ [] := by
        rintro rfl
        have finish : b.hi = stop := of_decide_eq_true following
        exact close (finish.symm ▸ band.2)
      obtain ⟨c, member, ready, scored⟩ := ih following ⟨(lt_of_not_ge close).le, band.2⟩ more
      exact ⟨c, List.mem_cons_of_mem _ member, ready, scored⟩

theorem holdsAt_of_budget_cover {bs : List Budget} {n : ℕ}
    (scan : covers bs 4992 31296 = true) (band : InFiniteScore 4992 31296 n)
    (physical : ∀ b ∈ bs, b.valid → InFiniteScore b.lo b.hi n → HoldsAt n) : HoldsAt n := by
  have nonempty : bs ≠ [] := by
    rintro rfl
    simp [covers] at scan
  obtain ⟨b, member, valid, scored⟩ := hit_budget scan band nonempty
  exact physical b member valid scored

#print axioms hit_budget
#print axioms holdsAt_of_budget_cover

end OppermannP2.HalfTerminalQuadratic.Shared
