import OppermannP2.Analytic.ScoreSieveKeyCode
import Batteries.Tactic.OpenPrivate

/-! The head and pivot of a selected word are recognized by two cutoffs
on the existing monotone Euler key. -/

namespace OppermannP2.HeadTailRankCuts

open Finset EulerScoreLaw ScoreSieveKeyCode
open private key_monotone code_cast from OppermannP2.Analytic.ScoreSieveKeyCode

noncomputable section

/-- On the actual support of the Euler score law, ordering the key
orders both of its components. -/
theorem score_order {terminal : ℕ → ℤ} {p q : ℕ} {w v : ℝ}
    (primeP : p.Prime) (primeQ : q.Prime)
    (hp : (terminal p,w) ∈ law p) (hq : (terminal q,v) ∈ law q)
    (hw : 0 < w) (hv : 0 < v) (order : code terminal p ≤ code terminal q) :
    charge p ≤ charge q ∧ terminal p ≤ terminal q := by
  rcases le_total p q with forward | backward
  · exact key_monotone primeP forward hp hq hw hv
  · obtain ⟨a,b⟩ := key_monotone primeQ backward hq hp hv hw
    have codeP := code_cast hp
    have codeQ := code_cast hq
    omega

/-- A downward-closed test on finite support is a strict upper
cut on its ordered key, including when keys are repeated. -/
theorem cutoff_of_downward {α : Type*} (P : Finset α) (key : α → ℕ) {D : ℕ}
    (keys : ∀ p ∈ P, key p < D) (valid : α → Prop)
    (downward : ∀ p ∈ P, ∀ q ∈ P, key p ≤ key q → valid q → valid p) :
    ∃ cut ≤ D, ∀ p ∈ P, valid p ↔ key p < cut := by
  classical
  let bad := (P.filter fun p => ¬valid p).image key
  by_cases found : bad.Nonempty
  · let cut := bad.min' found
    have cut_mem : cut ∈ bad := min'_mem bad found
    obtain ⟨q,hq,reading⟩ := mem_image.mp cut_mem
    obtain ⟨inP,invalid⟩ := mem_filter.mp hq
    refine ⟨cut, reading ▸ (keys q inP).le, ?_⟩
    intro p hp
    constructor
    · intro good
      by_contra! compare
      exact invalid (downward q inP p hp (reading ▸ compare) good)
    · intro before
      by_contra failure
      have belongs : key p ∈ bad := mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,failure⟩,rfl⟩
      exact (not_lt_of_ge (min'_le bad _ belongs)) before
  · refine ⟨D, le_rfl, fun p hp => ⟨fun _ => keys p hp, fun _ => ?_⟩⟩
    by_contra failure
    exact found ⟨key p,mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,failure⟩,rfl⟩⟩

/-- For a fixed column, the test at the head and the test for the
middle word both fit one upper cutoff on the head key. A middle
rank of zero is the existing empty-test convention. -/
theorem head_cut (P : Finset ℕ) {terminal : ℕ → ℤ} {D : ℕ}
    (primes : ∀ p ∈ P, p.Prime) (keys : ∀ p ∈ P, code terminal p < D)
    (choices : ∀ p ∈ P, ∃ w > 0, (terminal p,w) ∈ law p)
    (checked : Bool) (middleRank : ℕ) (level : ℤ) :
    ∃ cut ≤ D, ∀ p ∈ P,
      ((checked = true → terminal p < level) ∧
        (middleRank ≠ 0 → charge p + (middleRank : ℤ) ≤ level)) ↔ code terminal p < cut := by
  apply cutoff_of_downward P _ keys
  intro p hp q hq below pass
  obtain ⟨w, hw, hpLaw⟩ := choices p hp
  obtain ⟨v, hv, hqLaw⟩ := choices q hq
  obtain ⟨charge_le, terminal_le⟩ := score_order
    (primes p hp) (primes q hq) hpLaw hqLaw hw hv below
  refine ⟨fun h => terminal_le.trans_lt (pass.1 h), fun h => ?_⟩
  have tested := pass.2 h
  omega

/-- The last factor put on the short axis meets one lower key cut:
putting it back on the column would exceed the column cap. -/
theorem pivot_cut (P : Finset ℕ) {terminal : ℕ → ℤ} {D : ℕ}
    (primes : ∀ p ∈ P, p.Prime) (keys : ∀ p ∈ P, code terminal p < D)
    (choices : ∀ p ∈ P, ∃ w > 0, (terminal p,w) ∈ law p)
    (columnCap : ℤ) :
    ∃ cut ≤ D, ∀ p ∈ P, columnCap < charge p ↔ cut ≤ code terminal p := by
  obtain ⟨cut, fits, read⟩ := cutoff_of_downward P _ keys (fun p => charge p ≤ columnCap) (by
    intro p hp q hq below pass
    obtain ⟨w, hw, hpLaw⟩ := choices p hp
    obtain ⟨v, hv, hqLaw⟩ := choices q hq
    exact (score_order (primes p hp) (primes q hq) hpLaw hqLaw hw hv below).1.trans pass)
  refine ⟨cut, fits, fun p hp => ?_⟩
  simpa only [not_le, not_lt] using not_congr (read p hp)

#print axioms score_order
#print axioms cutoff_of_downward
#print axioms head_cut
#print axioms pivot_cut

end
end OppermannP2.HeadTailRankCuts
