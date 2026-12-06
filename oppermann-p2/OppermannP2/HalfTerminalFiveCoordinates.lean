import Mathlib.Data.Int.Basic

namespace OppermannP2.HalfTerminalFive

def referenceAddress (lo k : ℕ) : ℕ := 33536-lo+(k+1)

def referenceResidual (address : ℕ) : ℤ := (33121:ℤ)-(address:ℤ)

/-- At a fixed address and width, this is the first lower anchor where the
checkpoint is old enough to quote and its two earlier factors fit. -/
def firstQuoteAnchor (level address span : ℕ) : ℕ :=
  max (33537+level-address) (2*level-(span+416))

theorem firstQuoteAnchor_iff {anchor height k level : ℕ}
    (fit : anchor ≤ 33536) (ordered : anchor ≤ height) (positive : 416 ≤ height) :
    firstQuoteAnchor level (referenceAddress anchor k) (height-anchor) ≤ anchor ↔
      level ≤ k ∧ 2*level+(height-416) ≤ 2*height := by
  rw [firstQuoteAnchor, max_le_iff]
  unfold referenceAddress
  omega

end OppermannP2.HalfTerminalFive
