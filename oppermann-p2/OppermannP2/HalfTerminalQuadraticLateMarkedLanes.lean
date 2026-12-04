import OppermannP2.HalfTerminalQuadraticOrdinaryPackedColumns

/-! Late marked truncations never use the translated higher residuals. -/

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

open RebatedPackedRuns (Context)

theorem late_truncation_lane {level m s degree : ℕ} (late : terminalHigh < 5*level)
    (live : (m+1)*level ≤ s) (room : s+degree*level ≤ terminalHigh) : m+degree < 4 := by
  have count : (m+degree+1)*level ≤ terminalHigh := by
    rw [show m+degree+1=m+1+degree by omega,Nat.add_mul]
    exact (Nat.add_le_add_right live _).trans room
  by_contra! beyond
  exact late.not_ge ((Nat.mul_le_mul_right level (show 5 ≤ m+degree+1 by omega)).trans count)

/-- Every legal truncation reads only the four recorded marked residuals at a late score. -/
theorem checkRuns_late_lanes {ctx : Context} {n m first : ℕ} {up : Bool} {runs : List Piece}
    (late : terminalHigh < 5*ctx.group.score) (live : (m+1)*ctx.group.score ≤ first)
    (accepted : checkRuns ctx n m up first runs=true)
    {piece : Piece} (present : piece ∈ runs) {degree : ℕ}
    (chosen : piece.recipe = .truncation degree) : m+degree<4 := by
  induction runs generalizing first with
  | nil => simp at present
  | cons head rest ih =>
    obtain ⟨headCheck,tailCheck⟩ := Bool.and_eq_true_iff.mp accepted
    obtain ⟨order,valid⟩ := of_decide_eq_true headCheck
    rcases List.mem_cons.mp present with rfl | later
    · rw [chosen] at valid
      exact late_truncation_lane late (live.trans (show first ≤ piece.stop-1 by omega)) valid.2.2.1
    · exact ih (live.trans order.le) tailCheck later

#print axioms checkRuns_late_lanes

end OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns
