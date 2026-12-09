import RebasedMarked

/-! The same checked recurrence serves the shared fee schedules with zero
or positive trim. A supplied state needs only the live addresses that the
physical estimates can read. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebased

open Finset LegendreP2
open HalfJoint
open HalfJoint.ImplicitGroups (MassEdgeBound)
open HalfTerminalFive
open HalfTerminalFive.RefinedImplicit (layoutGroup layout_certifies)
open HalfTerminalQuadratic.Shared
open CoupledSingleton (Frame)
open private congr_actual from CoupledRoute
open private next_level stage_le agrees from OppermannP2.HalfTerminalSharedRestart

noncomputable section

abbrev base := Layout.prior 128
abbrev selected := Restart.selected 128
abbrev weight (trim : ℕ) := Restart.price 128 trim
abbrev group (i : ℕ) := layoutGroup (128+i)

def center (reference trim : ℕ) : ℤ := (reference:ℤ)+2-trim

def stageCap (trim i : ℕ) : ℤ := ((Restart.level 128 i-2*trim:ℕ):ℤ)

theorem stageCap_le (trim i : ℕ) : stageCap trim i ≤ stageCap trim (i+1) := by
  unfold stageCap
  rw [next_level]
  exact_mod_cast Nat.sub_le_sub_right (stage_le 128 i) _

def stage (reference trim : ℕ) (f : Frame) (i : ℕ) : Frame :=
  advance f Grid.Q reference terminalHigh (center reference trim)
    (stageCap trim i) (stageCap trim (i+1)) (group i)

structure Refines (reference : ℕ) (computed supplied : Frame) : Prop where
  hard : ∀ s ≤ reference+511, computed.hard.pos s ≤ supplied.hard.pos s ∧
    computed.hard.neg s ≤ supplied.hard.neg s
  carry : ∀ s ≤ reference+511, computed.atCap s ≤ supplied.atCap s
  marked : ∀ s ≤ reference+511, kept32 reference s → ∀ u,
    computed.mark.atSign u s ≤ supplied.mark.atSign u s

theorem Refines.sound {reference : ℕ} {computed supplied : Frame} (outer : Refines reference computed supplied)
    {n A lower : ℕ} {b : ℤ} {P : Finset ℕ} {w : ℕ→ℝ} {anchor : ℤ}
    (inner : markedSound computed (kept32 reference) Grid.Q n A reference lower anchor b base P w) :
    markedSound supplied (kept32 reference) Grid.Q n A reference lower anchor b base P w := by
  intro d s cell
  obtain ⟨⟨pos,neg⟩,cap,mark⟩ := inner cell
  have ⟨positive,negative⟩ := outer.hard s cell.live
  refine ⟨⟨pos.trans (by exact_mod_cast positive),neg.trans (by exact_mod_cast negative)⟩,
    cap.trans (by exact_mod_cast outer.carry s cell.live),?_⟩
  intro u lane
  exact (mark u lane).trans (by exact_mod_cast outer.marked s cell.live lane u)

private theorem reweight {frame : Frame} {n A reference lower : ℕ} {b : ℤ} {anchor : ℤ}
    {P : Finset ℕ} {f g : ℕ→ℝ}
    (prior : markedSound frame (kept32 reference) Grid.Q n A reference lower anchor b base P f)
    (same : ∀ p∈P, f p=g p) :
    markedSound frame (kept32 reference) Grid.Q n A reference lower anchor b base P g := by
  have weights (a : ℝ) : jointWeight n A base P f a=jointWeight n A base P g a := by
    funext m
    unfold jointWeight
    rw [congr_actual same]
  intro d s cell
  obtain ⟨hard,cap,mark⟩ := prior cell
  exact ⟨hard,weights _ ▸ cap,fun u kept => weights _ ▸ mark u kept⟩

abbrev StageSound (reference trim n A lower i : ℕ) (f : Frame) : Prop :=
  markedSound f (kept32 reference) Grid.Q n A reference lower (center reference trim)
    (stageCap trim i) base (selected i) (weight trim i)

theorem stage_sound {i n A reference lower trim : ℕ} (scale : 2*trim ≤ Layout.level 128)
    (mass : MassEdgeBound) (rank : 2*(group i).score ≤ terminalHigh)
    {f : Frame} (old : StageSound reference trim n A lower i f) :
    StageSound reference trim n A lower (i+1) (stage reference trim f i) := by
  have dis : Disjoint (base∪selected i) (Layout.block (128+i)) := by
    rw [Restart.prior_eq]
    exact Layout.prior_disjoint _
  have primes : ∀ p∈base∪selected i,p.Prime := by
    rw [Restart.prior_eq,Layout.prior]
    exact fun _ hp => (Nat.mem_primesBelow.mp hp).2
  have prior : markedSound f (kept32 reference) Grid.Q n A reference lower
      (center reference trim) (stageCap trim i) base (selected i) (weight trim (i+1)) :=
    reweight old (fun _ hp => (agrees hp).symm)
  have weights (p : ℕ) (hp : p∈selected i) :
      0 ≤ weight trim (i+1) p ∧ weight trim (i+1) p ≤ stageCap trim i := by
    unfold weight
    rw [agrees hp]
    simpa only [stageCap,Int.cast_natCast] using (Restart.marks scale mass p hp).2.2.2
  have changeCap (p : ℕ) (hp : p∈Layout.block (128+i)) :
      weight trim (i+1) p=stageCap trim (i+1) := by
    simp only [stageCap,next_level,Restart.price,ite_eq_left hp,Int.cast_natCast]
  intro d s cell
  exact advance_sound (by decide) (Int.natCast_nonneg _) (stageCap_le trim i)
    (layout_certifies mass (128+i)) rank dis primes weights changeCap prior cell

structure VerifiedReplay (reference trim : ℕ) (seed : FiniteSieve.Table)
    (frames : ℕ→Frame) (last : ℕ) : Prop where
  initial : Refines reference (Frame.seed seed (center reference trim)) (frames 0)
  rank : ∀ i<last, 2*(group i).score ≤ terminalHigh
  transition : ∀ i<last, Refines reference (stage reference trim (frames i) i) (frames (i+1))

theorem VerifiedReplay.sound {reference trim last n A lower : ℕ} {seed : FiniteSieve.Table}
    {frames : ℕ→Frame} (checked : VerifiedReplay reference trim seed frames last)
    (scale : 2*trim ≤ Layout.level 128) (mass : MassEdgeBound)
    (seedBound : OrdinarySound Grid.Q n A reference lower base seed) {i : ℕ} (live : i ≤ last) :
    StageSound reference trim n A lower i (frames i) := by
  induction i with
  | zero =>
    have zero : stageCap trim 0=0 := by simp [stageCap,Restart.level]
    change markedSound (frames 0) _ _ _ _ _ _ _ (stageCap trim 0) _ _ _
    rw [zero]
    exact checked.initial.sound (seed_sound seed (center reference trim) (w:=weight trim 0) seedBound)
  | succ i ih =>
    have before := Nat.lt_of_succ_le live
    intro d s cell
    exact (checked.transition i before).sound
      (stage_sound scale mass (checked.rank i before) (ih before.le)) cell

theorem base_eq : base=(2^14:ℕ).primesBelow := by
  rw [base,Layout.prior,Restart.endpoint128]

#print axioms stage_sound
#print axioms VerifiedReplay.sound

end
end OppermannP2.HalfTerminalQuadratic.Rebased
