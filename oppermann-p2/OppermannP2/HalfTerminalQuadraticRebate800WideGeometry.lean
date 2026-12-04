import OppermannP2.HalfTerminalQuadraticRebate800WideRows

/-! Shared row coverage, cached gross reads, and physical quote geometry. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800WideRows

open HalfJoint LegendreP2.FiniteSieve

structure Row where
  lo : ℕ
  hi : ℕ
  debit : ℕ

private def coversThrough (last : ℕ) (first : ℕ) : List Row → Bool
  | [] => first == last
  | r :: rest => (first == r.lo) && decide (r.lo ≤ r.hi) && coversThrough last r.hi rest

private theorem cover_of_check {n first last : ℕ} {rs : List Row}
    (good : coversThrough last first rs = true)
    (band : InFiniteScore first last n) (nonempty : rs ≠ []) :
    ∃ r ∈ rs, InFiniteScore r.lo r.hi n := by
  induction rs generalizing first with
  | nil => exact (nonempty rfl).elim
  | cons r rest ih =>
    simp only [coversThrough, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at good
    obtain ⟨⟨rfl, ordered⟩, following⟩ := good
    by_cases endFit : (n+1)^128 ≤ 2^r.hi
    · exact ⟨r, List.mem_cons_self, band.1, endFit⟩
    have tailBand : InFiniteScore r.hi last n := ⟨(le_of_not_ge endFit), band.2⟩
    by_cases empty : rest = []
    · subst rest
      simp only [coversThrough, beq_iff_eq] at following
      exact (endFit (following.symm ▸ band.2)).elim
    obtain ⟨next, used, covers⟩ := ih following tailBand empty
    exact ⟨next, List.mem_cons_of_mem _ used, covers⟩

private noncomputable def cachedBase (lo : ℕ) : ℕ :=
  (-HardReplay.cachedPages.table.neg (33536-lo)).toNat

private theorem cachedBase_eq (lo : ℕ) : cachedBase lo = baseWord lo := by
  unfold cachedBase
  rw [(HardReplay.page_read HardReplay.pages_checked ((Nat.sub_le _ _).trans (by decide))).2]
  simp [Simd.wordTable, Simd.words, baseWord]

set_option exponentiation.threshold 45000 in
/-- The geometric conditions for reading the physical sieve do not depend on the row width. -/
theorem wide_inputs {n lo hi : ℕ} (lower : 29504 ≤ lo) (band : InFiniteScore lo hi n) :
    2^60 ≤ n := by
  by_contra! small
  have left := (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) lower).trans band.1
  have right := Nat.pow_le_pow_left (Nat.succ_le_of_lt small) 128
  rw [←pow_mul] at right
  have gap : (2:ℕ)^(60*128) < 2^29504 := Nat.pow_lt_pow_right (by decide) (by decide)
  exact (not_lt_of_ge (left.trans right)) gap

def WideRead (n A lo hi k fee : ℕ) : Prop :=
  ∃ slot offset words, slot ≤ Rebate800Schedule.count ∧
    Rebate800Schedule.level (Rebate800Schedule.recordedStage slot) ≤ k ∧
    feeAddress lo k offset ≤ terminalHigh ∧ Rebate800Schedule.State n A lo slot words ∧
    rawOffer words (feeAddress lo k offset) (hi-lo+offset) ≤ ((hi-400)*fee:ℕ)

end OppermannP2.HalfTerminalQuadratic.Rebate800WideRows
