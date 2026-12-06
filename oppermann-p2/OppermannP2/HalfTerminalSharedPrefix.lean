import OppermannP2.HalfTerminalSharedHitLimit
import OppermannP2.HalfTerminalSharedStep
import OppermannP2.HalfTerminalFiveRefinedLayout

/-! Replay one prefix of the shared sieve for every row simultaneously.
The row and half-window occur only in the soundness theorem. -/

namespace OppermannP2.HalfTerminalQuadratic.Shared

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open LegendreP2.Greaves (score)
open OppermannP2.HalfTerminalFive
open HalfTerminalFive.RefinedImplicit (layoutGroup layout_group_score layout_certifies)
open HalfJoint.ImplicitGroups (MassEdgeBound)
open private lt_edge from LegendreP2.JointWindow

abbrev basePrimes : Finset ℕ := (8192:ℕ).primesBelow

def level (i : ℕ) : ℕ := if i = 0 then 0 else Layout.level i

noncomputable def selected : ℕ → Finset ℕ
  | 0 => ∅
  | i+1 => selected i ∪ Layout.block i

noncomputable def prices : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | i+1 => fun p => if p ∈ Layout.block i then ((layoutGroup i).score-960:ℕ) else prices i p

theorem base_with_selected (i : ℕ) : basePrimes ∪ selected i = Layout.prior i := by
  induction i with
  | zero => rw [selected, union_empty, Layout.prior, Layout.endpoint_zero]
  | succ i ih => rw [selected, ← union_assoc, ih, Layout.prior_union]

private theorem stage_order (i : ℕ) : level i ≤ (layoutGroup i).score := by
  rw [layout_group_score]
  by_cases hi : i = 0
  · simp [level, hi]
  · rw [level, ite_eq_right hi]
    exact Layout.level_grow i

private theorem block_cutoff {i p : ℕ} (member : p ∈ Layout.block i) : 8192 ≤ p := by
  rw [← Layout.endpoint_zero]
  exact (Layout.endpoint_mono (Nat.zero_le i)).trans (Joint.Packed.Family.in_band.mp member).1

private theorem prime_score_lt {p u : ℕ} (prime : p.Prime) (notTwo : p ≠ 2)
    (bound : p^128 ≤ 2^u) : score p < u := by
  have strict : p^128 < 2^u := by
    apply lt_of_le_of_ne bound
    intro equal
    have divides := dvd_pow_self p (by decide : 128 ≠ 0)
    rw [equal] at divides
    exact notTwo ((Nat.dvd_prime Nat.prime_two).mp
      (prime.dvd_of_dvd_pow divides) |>.resolve_left prime.ne_one)
  exact (lt_edge prime _).mpr ((BuchstabTwoCut.score_lt_edge prime).mp
    ((Nat.log2_lt (pow_ne_zero 128 prime.ne_zero)).mpr strict))

private theorem prices_stored (mass : MassEdgeBound) (i : ℕ) : ∀ p ∈ selected i,
    p.Prime ∧ score p < level i ∧ score p-960 ≤ prices i p ∧
      (0:ℝ) ≤ prices i p ∧ prices i p ≤ ((level i-960:ℕ):ℝ) := by
  induction i with
  | zero =>
    intro p hp
    exact (Finset.notMem_empty p hp).elim
  | succ i ih =>
    intro p hp
    have next : level (i+1) = (layoutGroup i).score := by simp [level, layout_group_score]
    have disjoint := Layout.prior_disjoint i
    rw [← base_with_selected i] at disjoint
    rcases mem_union.mp (show p ∈ selected i ∪ Layout.block i from hp) with before | added
    · have absent := disjoint_left.mp disjoint (mem_union_right _ before)
      obtain ⟨prime, strict, mark, positive, upper⟩ := ih p before
      simp only [prices, ite_eq_right absent, next]
      exact ⟨prime, strict.trans_le (by exact_mod_cast stage_order i), mark, positive,
        upper.trans (by exact_mod_cast Nat.sub_le_sub_right (stage_order i) 960)⟩
    · have cert := layout_certifies mass i
      have prime := cert.primes p added
      have notTwo : p ≠ 2 := by have lower := block_cutoff added; omega
      have strict := prime_score_lt prime notTwo (cert.scored p added)
      have room : 960 ≤ (layoutGroup i).score := by
        rw [layout_group_score]
        exact (by decide : 960 ≤ Layout.level 0).trans (Layout.level_mono (Nat.zero_le _))
      simp only [prices, ite_eq_left added, next]
      exact ⟨prime, strict, by rw [Nat.cast_sub room]; exact sub_le_sub_right strict.le _,
        Nat.cast_nonneg _, le_rfl⟩

theorem marks (mass : MassEdgeBound) (i : ℕ) : ∀ p ∈ selected i,
    p.Prime ∧ score p < level i ∧ score p-(2*480:ℕ) ≤ prices i p := by
  intro p hp
  obtain ⟨prime, small, mark, _, _⟩ := prices_stored mass i p hp
  exact ⟨prime, small, mark⟩

private theorem Sound.newWeights {trim Q n A lower level : ℕ} {initial : Bool}
    {base P : Finset ℕ} {old new : ℕ → ℝ} {words : TerminalWords}
    (prior : Sound trim Q n A lower level initial base P old words)
    (agrees : ∀ p ∈ P, new p = old p) : Sound trim Q n A lower level initial base P new words := by
  have same (a : ℝ) : jointWeight n A base P new a = jointWeight n A base P old a := by
    funext x
    have sums : ∑ p ∈ Joint.hits P x, new p = ∑ p ∈ Joint.hits P x, old p :=
      sum_congr rfl (fun p hp => agrees p ((mem_filter.mp hp).1))
    simp only [jointWeight, Joint.actual, Joint.singleWeight, sums]
  refine ⟨prior.hard, ?_, prior.empty_of_initial⟩
  intro d s m cell small live up
  rw [same]
  exact prior.marked cell small live up

def replay (hard : Table) : ℕ → TerminalWords
  | 0 => Rebate.seed 480 hard
  | i+1 => materialize ((layoutGroup i).score)
      (advance 480 Grid.Q (level i) (level i-960) 37 (replay hard i) hard (decide (i=0)) (layoutGroup i))

theorem replay_sound {n A lo hi : ℕ} (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A = n^2 ∨ A = n*(n+1)) (mass : MassEdgeBound) (hard : Table)
    (seed : ∀ {d s}, TerminalCell (lo-1) basePrimes d s →
      hardMass Grid.Q n A d basePrimes ≤ hard.pos s ∧ -hardMass Grid.Q n A d basePrimes ≤ hard.neg s)
    (i : ℕ) : Sound 480 Grid.Q n A (lo-1) (level i) (decide (i=0)) basePrimes
      (selected i) (prices i) (replay hard i) := by
  induction i with
  | zero => exact seed_sound _ hard seed
  | succ i prior =>
    have next : level (i+1) = (layoutGroup i).score := by simp [level, layout_group_score]
    have dis : Disjoint (basePrimes ∪ selected i) (Layout.block i) := by
      rw [base_with_selected]
      exact Layout.prior_disjoint i
    have primes : ∀ p ∈ basePrimes ∪ selected i, p.Prime := by
      intro p hp
      rw [base_with_selected] at hp
      exact (Nat.mem_primesBelow.mp hp).2
    have agrees : ∀ p ∈ selected i, prices (i+1) p = prices i p := by
      intro p hp
      exact ite_eq_right (disjoint_left.mp dis (mem_union_right _ hp))
    have cap : ∀ p ∈ selected i, 0 ≤ prices (i+1) p ∧ prices (i+1) p ≤ ((level i-960:ℕ):ℝ) := by
      intro p hp
      rw [agrees p hp]
      exact (prices_stored mass i p hp).2.2.2
    have blockMark : ∀ p ∈ Layout.block i, prices (i+1) p = (((layoutGroup i).score-2*480:ℕ):ℝ) := by
      intro p hp
      exact ite_eq_left hp
    have cert := layout_certifies mass i
    have bound := advance_sound (trim:=480) (M:=37) (by decide) (prior.newWeights agrees) cert (by decide)
      dis primes (stage_order i) cap (Nat.sub_le_sub_right (stage_order i) _) blockMark
      (fun _ hm => hits_le band scope side hm cert.primes (fun _ => block_cutoff)) hard (fun c => (seed c).1)
    simpa only [replay, selected, next, Nat.add_one_ne_zero, decide_false] using bound.materialized

#print axioms marks
#print axioms replay_sound

end OppermannP2.HalfTerminalQuadratic.Shared
