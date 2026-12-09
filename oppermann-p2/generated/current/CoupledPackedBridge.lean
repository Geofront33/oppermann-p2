import CoupledRoute
import WordKernel

/-! Scalar readback for an accepted packed stage. A rounded root already
has the requested anchor, so its stored word is an admissible offer. -/

namespace OppermannP2.CoupledLattice.Packed

open LegendreP2 FiniteSieve SimdWords Simd.Cache
open Joint.Packed (view)
open HalfTerminalQuadratic CoupledSingleton

private theorem ceil_twice (x : ℤ) : ceilZ (2*x) 2 = x := by
  unfold ceilZ
  omega

private theorem price_one (g : Group) (initial one two : ℤ) :
    price Grid.Q 1 g initial one two = initial + addterm Grid.Q g one 1 + addterm Grid.Q g two 2 := by
  simp only [price, Nat.one_add, Nat.one_mul, ceil_twice]

theorem round32_self {s : ℕ} (kept : kept32 s) (live : s ≤ terminalHigh) : round32 s = s := by
  unfold kept32 at kept
  rcases kept with multiple | last
  · have aligned : 32*((s+31)/32) = s := by omega
    simp only [round32, aligned, min_eq_right live]
  · exact le_antisymm ((round32_valid s live).2.1.trans_eq last.symm) (round32_valid s live).1

private theorem stored_root (f : Frame) (center prev : ℤ) (up : Bool) {s : ℕ}
    (kept : kept32 s) (live : s ≤ terminalHigh) :
    f.read round32 center prev up s (anchor center s) ≤ f.mark.atSign up s := by
  unfold Frame.read
  rw [round32_self kept live, sub_self]
  cases up <;> simp [Joint.linear]

def LinearAt (length i : ℕ) (hard : Words) (coeff : Coefficients)
    (positive negative residual : ℤ) : Prop :=
  ∀ word, linear (make length) hard coeff = some word →
    view word i = Joint.linear residual positive negative

theorem linearAt_of_digits {length i : ℕ} {hard : Words} {coeff : Coefficients}
    {positive negative residual : ℤ} (hi : i < length)
    (pos : (digit hard.up i:ℤ) = positive) (neg : -(digit hard.neg i:ℤ) = negative)
    (cp : planeCoeff coeff.pos i = residual.toNat)
    (cn : planeCoeff coeff.neg i = (-residual).toNat) :
    LinearAt length i hard coeff positive negative residual := by
  intro word checked
  have arithmetic := linear_view_success checked hi
  rw [arithmetic, cp, cn, Int.natCast_mul, Int.natCast_mul, pos]
  by_cases nonnegative : 0≤residual
  · rw [Joint.linear, ite_eq_left nonnegative, Int.toNat_of_nonneg nonnegative,
      Int.toNat_eq_zero.mpr (by omega : -residual ≤ 0)]
    simp [mul_comm]
  · have left : residual.toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    have right := Int.toNat_of_nonneg (show 0≤-residual by omega)
    rw [Joint.linear, ite_eq_right nonnegative, left, Int.natCast_zero, mul_zero, zero_sub, right, ←neg]
    ring

theorem quoteUp_read {length i s : ℕ} {f : Frame} {center prev target : ℤ}
    {input : Side} {stored word : ℕ} (hi : i < length)
    (checked : quoteUp (make length) stored input = some word)
    (marked : view stored i = f.mark.pos (round32 s)) (tel : (digit input.telescope i:ℤ) = f.atCap s)
    (drift : LinearAt length i input.hard input.drift (f.hard.pos s) (f.hard.neg s)
      (target-anchor center (round32 s)))
    (fallback : LinearAt length i input.hard input.fallback (f.hard.pos s) (f.hard.neg s) (target-prev)) :
    view word i = f.read round32 center prev true s target := by
  simp only [quoteUp, bind, Option.bind_eq_some_iff] at checked
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hm⟩ := checked
  rw [minimum_view hm hi, signedAdd_view hb hi, unsigned_add_view hd, drift a ha, fallback c hc,
    marked, tel, add_comm (Joint.linear (target-prev) (f.hard.pos s) (f.hard.neg s)), Frame.read, Frame.fallback]
  rfl

theorem quoteNeg_read {length i s : ℕ} {f : Frame} {center prev target : ℤ}
    {input : Side} {stored word : ℕ} (hi : i < length)
    (checked : quoteNeg (make length) stored input = some word)
    (marked : view stored i = f.mark.neg (round32 s))
    (drift : LinearAt length i input.hard input.drift (f.hard.pos s) (f.hard.neg s)
      (-(target-anchor center (round32 s))))
    (fallback : LinearAt length i input.hard input.fallback (f.hard.pos s) (f.hard.neg s) (-target)) :
    view word i = f.read round32 center prev false s target := by
  simp only [quoteNeg, bind, Option.bind_eq_some_iff] at checked
  obtain ⟨a, ha, b, hb, c, hc, hm⟩ := checked
  rw [minimum_view hm hi, signedAdd_view hb hi, drift a ha, fallback c hc, marked, Frame.read, Frame.fallback]
  rfl

/-- The live packed lanes need only the hard, coefficient, telescope and
shift readbacks at their actual addresses. The stored root may be larger
than the fallback at the same address. -/
structure LaneReadback (length i s : ℕ) (center prev cap : ℤ) (g : Group)
    (f : Frame) (input : StepInput) (prior : Words) : Prop where
  first : (i < input.firstLive) ↔ 1≤g.size ∧ s+g.score≤terminalHigh
  second : (i < input.secondLive) ↔ 2≤g.size ∧ s+2*g.score≤terminalHigh
  oldUp : view prior.up i = f.mark.pos s
  oldNeg : view prior.neg i = f.mark.neg s
  nextTel : (digit input.nextTel i:ℤ) = f.atCap s+(cap-prev)*f.hard.pos s
  up : LinearAt length i input.nextHard input.nextUp
    ((FiniteSieve.step Grid.Q terminalHigh g f.hard).pos s)
    ((FiniteSieve.step Grid.Q terminalHigh g f.hard).neg s) (anchor center s-cap)
  neg : LinearAt length i input.nextHard input.nextNeg
    ((FiniteSieve.step Grid.Q terminalHigh g f.hard).pos s)
    ((FiniteSieve.step Grid.Q terminalHigh g f.hard).neg s) (-anchor center s)
  firstRead : i < input.firstLive → ∀ word,
    quoteUp (make length) (shiftMark length input.firstMove prior.up) input.linear = some word →
    view word i = f.read round32 center prev true (s+g.score) (lowerWord (anchor center s) cap)
  subtractRead : i < input.secondLive → ∀ word,
    quoteNeg (make length) (shiftMark length input.firstMove prior.neg) input.subtract = some word →
    view word i = f.read round32 center prev false (s+g.score) (anchor center s-cap)
  secondRead : i < input.secondLive → ∀ word,
    quoteUp (make length) (shiftMark length input.secondMove prior.up) input.quadratic = some word →
    view word i = f.read round32 center prev true (s+2*g.score) (affineWord (anchor center s) cap)

theorem stage_readback {length i s : ℕ} {center prev cap : ℤ} {g : Group}
    {f : Frame} {input : StepInput} {prior after : Words} (hi : i<length) (kept : kept32 s)
    (live : s≤terminalHigh) (d : LaneReadback length i s center prev cap g f input prior)
    (lo₁ : input.firstLow = g.low 1) (hi₁ : input.firstHigh = g.high 1)
    (lo₂ : input.secondLow = g.low 2) (hi₂ : input.secondHigh = g.high 2)
    (checked : step length (make length) input prior = some after) :
    let frame := f.advance round32 Grid.Q center prev cap g
    frame.mark.pos s ≤ view after.up i ∧ frame.mark.neg s ≤ view after.neg i := by
  unfold step at checked
  split at checked
  · contradiction
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at checked
  obtain ⟨ou, hou, fu, hfu, fn, hfn, qp, hqp, tp, htp, lin, hlin, neg, hneg,
    qm, hqm, tm, htm, qs, hqs, ts, hts, join, hjoin, quad, hquad, up, hup, rfl⟩ := checked
  rw [lo₁, hi₁] at htp htm
  rw [lo₂, hi₂] at hts
  have fallUp := unsigned_add_view (i:=i) hfu
  rw [d.up ou hou, d.nextTel, add_comm] at fallUp
  have fallNeg := d.neg fn hfn
  constructor
  · rw [blend_view, Frame.advance]
    simp only [twoLayerWord, ite_true]
    by_cases visible : i < input.secondLive
    · rw [ite_eq_left visible, ite_eq_left (d.second.mp visible), minimum_view hup hi, fallUp,
        signedAdd_view hquad hi, signedAdd_view hjoin hi, d.oldUp, scale_view g 1 htm hi,
        scale_view g 2 hts hi, d.subtractRead visible qm hqm, d.secondRead visible qs hqs, price_one]
      exact min_le_min_left _ (add_le_add (add_le_add (stored_root f center prev true kept live) le_rfl) le_rfl)
    · rw [ite_eq_right visible, ite_eq_right (mt d.second.mpr visible), fallUp]
  · rw [blend_view, Frame.advance]
    simp only [twoLayerWord, Bool.false_eq_true, ite_false]
    by_cases visible : i < input.firstLive
    · rw [ite_eq_left visible, ite_eq_left (d.first.mp visible), minimum_view hneg hi, fallNeg,
        signedAdd_view hlin hi, d.oldNeg, scale_view g 1 htp hi, d.firstRead visible qp hqp]
      exact min_le_min_left _ (add_le_add (stored_root f center prev false kept live) le_rfl)
    · rw [ite_eq_right visible, ite_eq_right (mt d.first.mpr visible), fallNeg]

#print axioms stage_readback

open CoupledSingleton.Route

private theorem refines_of_signs {next supplied : Frame}
    (hard : ∀ s ≤ terminalHigh, next.hard.pos s ≤ supplied.hard.pos s ∧ next.hard.neg s ≤ supplied.hard.neg s)
    (atCap : ∀ s ≤ terminalHigh, next.atCap s ≤ supplied.atCap s)
    (marks : ∀ s ≤ terminalHigh, kept32 s →
      next.mark.pos s ≤ supplied.mark.pos s ∧ next.mark.neg s ≤ supplied.mark.neg s) : Refines next supplied := by
  refine ⟨hard, atCap, ?_⟩
  intro s live kept up
  cases up
  · exact (marks s live kept).2
  · exact (marks s live kept).1

theorem refines_stage {length : ℕ} {f supplied : Frame} {input : StepInput} {prior after : Words}
    {center prev cap : ℤ} {g : Group}
    (next : Frame) (written : next = f.advance round32 Grid.Q center prev cap g)
    (checked : step length (make length) input prior = some after)
    (first : input.firstLow = g.low 1 ∧ input.firstHigh = g.high 1)
    (second : input.secondLow = g.low 2 ∧ input.secondHigh = g.high 2)
    (hard : ∀ s ≤ terminalHigh, next.hard.pos s ≤ supplied.hard.pos s ∧ next.hard.neg s ≤ supplied.hard.neg s)
    (atCap : ∀ s ≤ terminalHigh, next.atCap s ≤ supplied.atCap s)
    (marks : ∀ s ≤ terminalHigh, kept32 s → ∃ i < length,
      LaneReadback length i s center prev cap g f input prior ∧
        view after.up i ≤ supplied.mark.pos s ∧ view after.neg i ≤ supplied.mark.neg s) :
    Refines next supplied := by
  apply refines_of_signs hard atCap
  intro s live kept
  obtain ⟨i, hi, reads, upper, lower⟩ := marks s live kept
  have proof : (f.advance round32 Grid.Q center prev cap g).mark.pos s ≤ view after.up i ∧
      (f.advance round32 Grid.Q center prev cap g).mark.neg s ≤ view after.neg i :=
    stage_readback hi kept live reads first.1 first.2 second.1 second.2 checked
  simpa only [written] using And.intro (proof.1.trans upper) (proof.2.trans lower)

#print axioms refines_stage

end OppermannP2.CoupledLattice.Packed
