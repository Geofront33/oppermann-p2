import OppermannP2.HalfTerminalQuadraticRebate800EndpointAffine

/-! Consecutive checked row intervals cover an entire head score column. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800RightEndpoints

open Rebate800Schedule (headSlot recordedStage)

def checkCoverAt (guard score : ℕ) : ℕ → List EndpointBand → Bool
  | start, [] => start == 544
  | start, band :: rest =>
    decide (band.first.val = start ∧ start ≤ band.last.val ∧ band.Accepted score guard) &&
      checkCoverAt guard score (band.last.val + 1) rest

abbrev checkCover := checkCoverAt 667

theorem exists_band_of_cover {score start : ℕ} {guard : ℕ} {bands : List EndpointBand} {i : Fin 544}
    (lo : start ≤ i.val) (checked : checkCoverAt guard score start bands = true) :
    ∃ band ∈ bands, band.first.val ≤ i.val ∧ i.val ≤ band.last.val ∧ band.Accepted score guard := by
  induction bands generalizing start with
  | nil =>
    have stop : start = 544 := by simpa only [checkCoverAt, beq_iff_eq] using checked
    omega
  | cons band rest later =>
    have part : (band.first.val = start ∧ start ≤ band.last.val ∧ band.Accepted score guard) ∧
        checkCoverAt guard score (band.last.val + 1) rest = true := by
      simpa only [checkCoverAt, Bool.and_eq_true_iff, decide_eq_true_eq] using checked
    obtain ⟨⟨first, _, accepted⟩, remaining⟩ := part
    by_cases inside : i.val ≤ band.last.val
    · exact ⟨band, List.mem_cons_self, first.le.trans lo, inside, accepted⟩
    · obtain ⟨next, used, belongs⟩ := later (by omega) remaining
      exact ⟨next, List.mem_cons_of_mem band used, belongs⟩

theorem headBands_of_checked_covers {guard : ℕ} {saved : ℕ → TerminalWords} {bands : ℕ → List EndpointBand}
    (checked : ∀ k, 1600 ≤ k → k < 8193 → checkCoverAt guard k 0 (bands k) = true)
    (physical : ∀ k, 1600 ≤ k → k < 8193 → ∀ band ∈ bands k,
      band.point.Agrees (saved (recordedStage (headSlot k)))) : HeadBandsAt guard saved := by
  intro i k first last _
  obtain ⟨band, used, lo, hi, accepted⟩ := exists_band_of_cover (i:=i) (Nat.zero_le _) (checked k first last)
  exact ⟨band, lo, hi, accepted, physical k first last band used⟩

#print axioms exists_band_of_cover
#print axioms headBands_of_checked_covers

end OppermannP2.HalfTerminalQuadratic.Rebate800RightEndpoints
