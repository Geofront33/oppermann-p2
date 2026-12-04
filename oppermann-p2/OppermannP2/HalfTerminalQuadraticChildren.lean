import OppermannP2.HalfTerminalQuadraticState
import OppermannP2.HalfTerminalQuadraticOffers

/-! Read Bonferroni children whose residual index exceeds the four stored channels. -/

namespace OppermannP2.HalfTerminalQuadratic

open LegendreP2.FiniteSieve HalfJoint
open LegendreP2.Joint (linear)

def TerminalWords.childAt (t : TerminalWords) (baseWords : Table)
    (initial : Bool) (previousWeight s m : ℕ) (up : Bool) : ℤ :=
  if m<4 then t.marks m s up else
    let a := channelResidual s 3
    let target := channelResidual s m
    let drift := target-a
    let moved := t.marks 3 s up+linear (if up then drift else -drift) (t.hard.pos s) (t.hard.neg s)
    if up=true ∧ initial=false then
      let full := (previousWeight:ℤ)*baseWords.pos s
      let atFull := full+linear (target-previousWeight) (t.hard.pos s) (t.hard.neg s)
      let first := min moved atFull
      let scaled := if 0<a then min first (ceilZ (target*t.marks 3 s true) a.toNat) else first
      if a<target ∧ target<previousWeight then
        min scaled (interpolatedWord a previousWeight target (t.marks 3 s true) full)
      else scaled
    else moved

theorem TerminalWords.childAt_sound {Q n A d lower level s m previousWeight : ℕ}
    {initial up : Bool} {base P : Finset ℕ} {w : ℕ→ℝ} {t : TerminalWords}
    (prior : t.Sound Q n A lower level initial base P w)
    (cell : TerminalCell lower (base∪P) d s)
    (reachable : initial=true ∨ (m+1)*level ≤ s)
    (weights : ∀ p∈P,0≤w p ∧ w p≤previousWeight) (baseWords : Table)
    (baseBound : hardMass Q n A d base ≤ baseWords.pos s) :
    signed Q n A d (jointWeight n A base P w (channelResidual s m)) up ≤
      t.childAt baseWords initial previousWeight s m up := by
  unfold TerminalWords.childAt
  split
  next small => exact prior.marked cell small reachable up
  next high =>
    have early : initial=true ∨ (3+1)*level ≤ s := reachable.imp_right (fun fit =>
      (Nat.mul_le_mul_right level (by omega : 3+1 ≤ m+1)).trans fit)
    have previous := prior.marked cell (m:=3) (by decide) early up
    obtain ⟨positive,negative⟩ := prior.hard cell
    have moved := signed_at_translated_word (target:=channelResidual s m) w up previous positive negative
    by_cases extrapolate : up=true ∧ initial=false
    · rw [ite_eq_left extrapolate]
      obtain ⟨rfl,rfl⟩ := extrapolate
      let a := channelResidual s 3
      let target := channelResidual s m
      let full := (previousWeight:ℤ)*baseWords.pos s
      let F (r : ℤ) := signed Q n A d (jointWeight n A base P w r) true
      let shifted := t.marks 3 s true+linear (target-a) (t.hard.pos s) (t.hard.neg s)
      let fromFull := full+linear (target-previousWeight) (t.hard.pos s) (t.hard.neg s)
      let first := min shifted fromFull
      let scaled := if 0<a then min first (ceilZ (target*t.marks 3 s true) a.toNat) else first
      have last : F previousWeight ≤ full := by
        have wb : ∀ p∈P,0≤w p ∧ w p≤((previousWeight:ℤ):ℝ) := by simpa using weights
        have bound := (marked_fallback_words (a:=(previousWeight:ℤ)) (b:=(previousWeight:ℤ))
          w (by positivity) wb baseBound positive negative).1
        simpa [F,full,sub_self,linear] using bound
      have atFull := signed_at_translated_word (anchor:=(previousWeight:ℤ)) (target:=target)
        w true last positive negative
      have belowFirst : F target ≤ (first:ℝ) := by
        change F target ≤ (min shifted fromFull:ℤ)
        rw [Int.cast_min]
        exact le_min moved atFull
      have atScaled : F target ≤ (scaled:ℝ) := by
        unfold scaled
        split
        next p =>
          rw [Int.cast_min]
          have order : a≤target := by unfold a target channelResidual; omega
          exact le_min belowFirst (marked_scale_word w p order (fun q hq => (weights q hq).1) previous)
        next => exact belowFirst
      change F target ≤ ((if a<target ∧ target<previousWeight then
        min scaled (interpolatedWord a previousWeight target (t.marks 3 s true) full)
        else scaled):ℤ)
      split
      next between =>
        rw [Int.cast_min]
        exact le_min atScaled (signed_between_words w true
          (between.1.trans between.2) between.1.le between.2.le previous last)
      next => exact atScaled
    · rw [ite_eq_right extrapolate]
      exact moved

#print axioms TerminalWords.childAt_sound

end OppermannP2.HalfTerminalQuadratic
