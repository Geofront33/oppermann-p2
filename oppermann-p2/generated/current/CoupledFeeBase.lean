import AuditPromotedSeed

/-! Read the ordinary base word for any funded row from the checked seed. -/

namespace OppermannP2.CoupledFee

open HalfTerminalQuadratic.Shared
open LegendreP2.FiniteSieve.SimdWords (digit)

def availableBase (lo : ℕ) : ℕ :=
  digit PromotedCutoff.exported.b (33536-(lo-1))

theorem base_of_available {lo base : ℕ} (word : base ≤ availableBase lo) :
    (base:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(lo-1)) := by
  rw [←PromotedCutoff.actual_seed]
  change (base:ℤ) ≤ -(-(availableBase lo:ℤ))
  rw [neg_neg]
  exact_mod_cast word

#print axioms base_of_available

end OppermannP2.CoupledFee
