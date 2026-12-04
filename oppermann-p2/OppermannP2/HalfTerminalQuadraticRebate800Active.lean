import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryHard

/-! Check occupation of the early unit-width bank in one traversal. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial

open LegendreP2 FiniteSieve
open Rebate800Schedule (group active)
open Greaves.Bank (span)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 45000

private def occupiedEarly : List ℕ :=
  (SimdReciprocal.allBins.filter fun b => decide (1600 ≤ b.score ∧ b.score < 2816 ∧ 0 < b.count)).map
    ReciprocalBin.score

private theorem occupiedEarly_checked : occupiedEarly = List.range' 1600 1216 := by decide +kernel

private theorem span_pos {a b : ℕ} (all : List ReciprocalBin) {w : ReciprocalBin}
    (member : w ∈ all) (selected : a ≤ w.score ∧ w.score < b) (pos : 0 < w.count) :
    0 < (span a b all).1 := by
  induction all with
  | nil => simp at member
  | cons bin rest ih =>
    cases parts : span a b rest with
    | mk count mass =>
      rcases List.mem_cons.mp member with eq | found
      · subst bin
        simp only [span, parts, ite_eq_left selected]
        exact pos.trans_le (Nat.le_add_left _ _)
      · have h := ih found
        simp only [parts] at h
        by_cases included : a ≤ bin.score ∧ bin.score < b
        · simp only [span, parts, ite_eq_left included]
          exact h.trans_le (Nat.le_add_right _ _)
        · simpa only [span, parts, ite_eq_right included] using h

private theorem early_nonempty {j : ℕ} (early : j < 1216) : 0 < (group j).size := by
  have member : 1600+j ∈ occupiedEarly := by
    rw [occupiedEarly_checked, List.mem_range'_1]
    omega
  obtain ⟨w, found, eq⟩ := List.mem_map.mp member
  have ⟨bin, kept⟩ := List.mem_filter.mp found
  obtain ⟨_, _, positive⟩ := of_decide_eq_true kept
  have certified := span_pos SimdReciprocal.allBins bin (a:=1600+j) (b:=1600+j+1) (by rw [eq]; omega) positive
  rw [exact_group early]
  exact certified

private theorem narrow_nonempty : ∀ j : Fin 96, 0 < (NarrowReplay.middleGroup j.val).size := by
  decide +kernel

theorem ordinary_active (j : ℕ) : active j := by
  cases j with
  | zero => exact Or.inl rfl
  | succ j =>
    apply Or.inr
    change 0 < (group j).size
    by_cases early : j < 1216
    · exact early_nonempty early
    by_cases bank : j < 1312
    · have m := narrow_nonempty ⟨j-1216, by omega⟩
      simpa only [Rebate800Schedule.group, ite_eq_left bank, CompressedSchedule.group,
        ite_eq_right early] using m
    · simp [Rebate800Schedule.group, bank, Implicit.group]

#print axioms ordinary_active

end OppermannP2.HalfTerminalQuadratic.Rebate800Initial
