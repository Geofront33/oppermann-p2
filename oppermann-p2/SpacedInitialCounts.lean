import AdaptiveInitial
import FullLow
import EarlyCoverage

namespace OppermannP2.HalfTerminalFive

open LegendreP2 FiniteSieve

set_option exponentiation.threshold 45000

private theorem count_of_witnesses {n divisor : ℕ}
    (fits : 2*halfRadius n ≤ divisor) (witnesses : HoldsAt n) : TentCountAt divisor n := by
  classical
  have onSide {a b : ℕ} (witness : ∃ m : ℕ, a < m ∧ m < b ∧ IsP2 m) :
      2*halfRadius n ≤ divisor*((Finset.Ioo a b).filter IsP2).card := by
    obtain ⟨m, left, right, p2⟩ := witness
    have member := Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨left, right⟩, p2⟩
    have nonempty : 1 ≤ ((Finset.Ioo a b).filter IsP2).card :=
      Finset.card_pos.mpr ⟨m, member⟩
    exact fits.trans (by simpa using Nat.mul_le_mul_left divisor nonempty)
  exact ⟨onSide witnesses.1, onSide witnesses.2⟩

/-- Direct witnesses and both low sieve cutoffs give one count throughout
the initial range before the marked replay is needed. -/
theorem counts_before_transition {n : ℕ} (start : 2 ≤ n)
    (upper : (n+1)^128 ≤ 2^4992) : TentCountAt 32000 n := by
  by_cases small : (n+1)^128 ≤ 2^1792
  · have short : n+1 ≤ (2:ℕ)^14 := by
      by_contra! longer
      have strict := Nat.pow_lt_pow_left longer (by decide : 128 ≠ 0)
      rw [←pow_mul] at strict
      exact (not_lt_of_ge small) strict
    have within : n ≤ 16383 := by norm_num at short; omega
    have fits : 2*halfRadius n ≤ 32000 := by
      unfold halfRadius
      omega
    exact count_of_witnesses fits (AdaptiveInitial.through16383 start within)
  by_cases low : (n+1)^128 ≤ 2^3328
  · exact tentCountAt_mono (by decide : 4000 ≤ 32000)
      (LowCoverage.counts ⟨(lt_of_not_ge small).le, low⟩)
  exact EarlyCoverage.counts ⟨(lt_of_not_ge low).le, upper⟩

#print axioms counts_before_transition

end OppermannP2.HalfTerminalFive
