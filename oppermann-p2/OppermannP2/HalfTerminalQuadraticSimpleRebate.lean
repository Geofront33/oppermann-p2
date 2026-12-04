import OppermannP2.HalfTerminalQuadraticRebatedAdvance

/-! A directed transition can retain only selected marked candidates and use
the ordinary hard sieve. Both choices weaken an already verified bound. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open private fold_min_bound from OppermannP2.HalfTerminalQuadraticWords

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000
attribute [local irreducible] step

def advanceWithOffers (trim : ℕ) (g : Group) (base nextHard : Table)
    (offers : ℕ → ℕ → Bool → List ℤ) : TerminalWords :=
  ⟨nextHard, nextMark trim
    (fun m s up => (offers m s up).foldl min (fallbackAt trim base nextHard s m (g.score - 2*trim) up)) nextHard⟩

private theorem fold_min_le_start (offers : List ℤ) (start : ℤ) : offers.foldl min start ≤ start := by
  induction offers generalizing start with
  | nil => exact le_rfl
  | cons head tail ih => exact (ih (min start head)).trans (min_le_left ..)

private theorem fold_min_le {start word : ℤ} {offers : List ℤ} (used : word ∈ start :: offers) :
    offers.foldl min start ≤ word := by
  induction offers generalizing start with
  | nil => exact (List.mem_singleton.mp used).symm.le
  | cons head tail ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp used with rfl | next
    · exact (fold_min_le_start _ _).trans (min_le_left ..)
    · rcases List.mem_cons.mp next with rfl | member
      · exact (fold_min_le_start _ _).trans (min_le_right ..)
      · exact ih (List.mem_cons_of_mem _ member)

theorem advanceWithOffers_sound {trim Q n A lo level previousWeight M : ℕ} {g : Group}
    {initial : Bool} {base P : Finset ℕ} {w : ℕ → ℝ} {old : TerminalWords} {baseWords nextHard : Table}
    {offers : ℕ → ℕ → Bool → List ℤ}
    (prior : Sound trim Q n A lo g.score false base P w
      (advance trim old baseWords initial Q level previousWeight M g))
    (hardSound : ∀ {d s}, TerminalCell lo (base∪P) d s →
      hardMass Q n A d (base∪P) ≤ nextHard.pos s ∧ -hardMass Q n A d (base∪P) ≤ nextHard.neg s)
    (baseBound : ∀ {d s}, TerminalCell lo base d s → hardMass Q n A d base ≤ baseWords.pos s)
    (weights : ∀ p∈P, 0 ≤ w p ∧ w p ≤ (g.score-2*trim:ℕ))
    (selected : ∀ m s up, ∀ word ∈ offers m s up,
      word ∈ truncationOffers trim old baseWords initial up Q previousWeight s m g ++
        occupancyOffers trim old initial up Q level s m M g) :
    Sound trim Q n A lo g.score false base P w (advanceWithOffers trim g baseWords nextHard offers) := by
  constructor
  · exact fun cell => hardSound cell
  · intro d s m cell channel activeChoice up
    have active := activeChoice.resolve_left (by decide : ¬ false = true)
    let actual (j : ℕ) := signed Q n A d (jointWeight n A base P w (residual trim s j)) up
    let oldHard := terminalHardAfter Q M g old.hard
    let oldOffers (j t : ℕ) (sign : Bool) :=
      localMark trim old baseWords oldHard initial sign Q level previousWeight t j M g
    let newOffers (j t : ℕ) (sign : Bool) :=
      (offers j t sign).foldl min (fallbackAt trim baseWords nextHard t j (g.score-2*trim) sign)
    obtain ⟨positive, negative⟩ := hardSound cell
    have localBound (j : ℕ) (fit : j < 4) (live : (j+1)*g.score ≤ s) :
        actual j ≤ (newOffers j s up : ℝ) := by
      have ordered : nextMark trim oldOffers oldHard j s up ≤ oldOffers j s up := by
        cases j
        · exact le_rfl
        · rw [nextMark.eq_2]
          exact min_le_left _ _
      have oldBound : actual j ≤ (oldOffers j s up : ℝ) :=
        (prior.marked cell fit (Or.inr live) up).trans (by exact_mod_cast ordered)
      have fallback := fallbackAt_sound (trim:=trim) (up:=up) (m:=j) w baseWords nextHard weights
        (baseBound cell.previous) positive negative
      unfold newOffers
      apply fold_min_bound _ _ _ fallback
      intro word used
      have bound : oldOffers j s up ≤ word :=
        fold_min_le (List.mem_cons_of_mem _ (selected j s up word used))
      exact oldBound.trans (by exact_mod_cast bound)
    clear activeChoice
    change actual m ≤ (nextMark trim newOffers nextHard m s up : ℝ)
    induction m with
    | zero => exact localBound 0 channel active
    | succ j ih =>
      rw [nextMark.eq_2, Int.cast_min]
      have earlier : (j+1)*g.score ≤ s :=
        (Nat.mul_le_mul_right g.score (Nat.le_succ (j+1))).trans active
      exact le_min (localBound (j+1) channel active)
        (neighborAt_sound w nextHard _ (ih (by omega) earlier) positive negative)

private def unchargedTruncations (trim : ℕ) (old : TerminalWords) (base : Table) (initial up : Bool)
    (Q previousWeight s m : ℕ) (g : Group) : List ℤ :=
  ((List.range (stageDegree g s+1)).filter (fun j => decide (truncationAvailable trim g s m j up) &&
    decide (¬(j < g.size ∧ residual trim s m < ((j+1:ℕ):ℤ)*(g.score-2*trim:ℕ))))).map
    (fun j => truncated trim old base initial up Q previousWeight s m j g (correction trim old Q s m j g))

private def quadraticTwoOffers (trim : ℕ) (old : TerminalWords) (initial up : Bool)
    (Q level s m M : ℕ) (g : Group) : List ℤ :=
  let b := g.score - 2*trim
  if up = true ∧ (b : ℤ) ≤ residual trim s m ∧ 2 ≤ stageDegree g s then
    [quadratic trim old initial Q 2 level s m (residual trim s m).toNat b M g]
  else []

def ordinaryHard (Q top : ℕ) (g : Group) (previous : Table) : Table :=
  ⟨fun s => best Q top g previous true s, fun s => best Q top g previous false s⟩

theorem ordinaryHard_at (Q top : ℕ) (g : Group) (previous : Table) {s : ℕ} (live : s ≤ top) :
    (step Q top g previous).pos s = (ordinaryHard Q top g previous).pos s ∧
      (step Q top g previous).neg s = (ordinaryHard Q top g previous).neg s := by
  have slot : s < top + 1 := Nat.lt_succ_of_le live
  simp only [step, ordinaryHard, Array.getElem?_eq_getElem, Array.size_ofFn, slot,
    Array.getElem_ofFn, Option.getD_some, and_self]

def advanceOrdinaryTwo (trim : ℕ) (old : TerminalWords) (base : Table) (initial : Bool)
    (Q level previousWeight M : ℕ) (g : Group) : TerminalWords :=
  advanceWithOffers trim g base (ordinaryHard Q terminalHigh g old.hard) (fun m s up =>
    unchargedTruncations trim old base initial up Q previousWeight s m g ++
    quadraticTwoOffers trim old initial up Q level s m M g)

theorem advanceOrdinaryTwo_sound {trim Q n A lo level previousWeight M : ℕ} {g : Group}
    {initial : Bool} {base P : Finset ℕ} {w : ℕ → ℝ} {old : TerminalWords} {baseWords : Table}
    (prior : Sound trim Q n A lo g.score false base P w
      (advance trim old baseWords initial Q level previousWeight M g))
    (hardSound : ∀ {d s}, TerminalCell lo (base∪P) d s →
      hardMass Q n A d (base∪P) ≤ (step Q terminalHigh g old.hard).pos s ∧
        -hardMass Q n A d (base∪P) ≤ (step Q terminalHigh g old.hard).neg s)
    (baseBound : ∀ {d s}, TerminalCell lo base d s → hardMass Q n A d base ≤ baseWords.pos s)
    (weights : ∀ p∈P, 0 ≤ w p ∧ w p ≤ (g.score-2*trim:ℕ)) :
    Sound trim Q n A lo g.score false base P w
      (advanceOrdinaryTwo trim old baseWords initial Q level previousWeight M g) := by
  unfold advanceOrdinaryTwo
  have localHard {d s : ℕ} (cell : TerminalCell lo (base∪P) d s) :
      hardMass Q n A d (base∪P) ≤ (ordinaryHard Q terminalHigh g old.hard).pos s ∧
      -hardMass Q n A d (base∪P) ≤ (ordinaryHard Q terminalHigh g old.hard).neg s := by
    obtain ⟨pos, neg⟩ := ordinaryHard_at Q terminalHigh g old.hard cell.live
    simpa only [pos, neg] using hardSound cell
  apply advanceWithOffers_sound prior localHard baseBound weights
  intro m s up word used
  rcases List.mem_append.mp used with truncated | corner
  · obtain ⟨j, allowed, rfl⟩ := List.mem_map.mp truncated
    have pair := List.mem_filter.mp allowed
    have legal := (Bool.and_eq_true_iff.mp pair.2).1
    exact List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨pair.1,legal⟩,rfl⟩)
  · dsimp only [quadraticTwoOffers] at corner
    split at corner
    · rename_i valid
      rw [List.mem_singleton] at corner
      have allowed : up=true ∧ ((g.score - 2*trim : ℕ) : ℤ) ≤ residual trim s m := ⟨valid.1,valid.2.1⟩
      refine List.mem_append_right _ ?_
      simp only [occupancyOffers, ite_eq_left allowed, ite_eq_left valid.2.2]
      exact List.mem_append_right _ (by simp [corner])
    · simp at corner

#print axioms advanceWithOffers_sound
#print axioms advanceOrdinaryTwo_sound

end OppermannP2.HalfTerminalQuadratic.Rebate
