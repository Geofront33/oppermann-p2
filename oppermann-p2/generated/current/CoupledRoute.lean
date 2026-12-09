import CoupledSingleton
import OppermannP2.HalfTerminalSharedRestart

/-! The sparse two-layer recurrence on the actual spacing-six prime layout. -/

namespace OppermannP2.CoupledSingleton.Route

open Finset LegendreP2 LegendreP2.Joint
open LegendreP2.FiniteSieve (Table)
open HalfJoint HalfTerminalQuadratic HalfTerminalQuadratic.Shared HalfTerminalFive
open HalfTerminalFive.RefinedImplicit (layoutGroup layout_certifies)
open HalfJoint.ImplicitGroups (MassEdgeBound)
open private next_level stage_le agrees from OppermannP2.HalfTerminalSharedRestart

noncomputable section

def cap (i : ℕ) : ℤ := ((Restart.level 128 i-800:ℕ):ℤ)

def center : ℤ := 33138

abbrev selectedAt := Restart.selected 128

abbrev priceAt := Restart.price 128 400

abbrev base := Layout.prior 128

def step (i : ℕ) (f : Frame) : Frame :=
  f.advance round32 Grid.Q center (cap i) (cap (i+1)) (layoutGroup (128+i))

/-- A checkpoint may round outwards. Only marked addresses on the
lattice require a certificate, while both hard columns and the prefix
carry are valid at every address. -/
structure Refines (computed supplied : Frame) : Prop where
  hard : ∀ s≤terminalHigh,
    computed.hard.pos s ≤ supplied.hard.pos s ∧ computed.hard.neg s ≤ supplied.hard.neg s
  atCap : ∀ s≤terminalHigh, computed.atCap s ≤ supplied.atCap s
  mark : ∀ s≤terminalHigh, kept32 s → ∀ up,
    computed.mark.atSign up s ≤ supplied.mark.atSign up s

theorem Refines.sound {computed supplied : Frame} (outer : Refines computed supplied)
    {n A lower : ℕ} {cap : ℤ} {P : Finset ℕ} {w : ℕ→ℝ}
    (inner : computed.Sound kept32 Grid.Q n A lower center cap base P w) :
    supplied.Sound kept32 Grid.Q n A lower center cap base P w := by
  intro d s cell
  obtain ⟨⟨pos,neg⟩, atCap, marks⟩ := inner cell
  have ⟨forward, reverse⟩ := outer.hard s cell.live
  refine ⟨⟨pos.trans (by exact_mod_cast forward), neg.trans (by exact_mod_cast reverse)⟩,
    atCap.trans (by exact_mod_cast outer.atCap s cell.live), ?_⟩
  intro up kept
  exact (marks up kept).trans (by exact_mod_cast outer.mark s cell.live kept up)

private theorem congr_actual {P : Finset ℕ} {f g : ℕ→ℝ}
    (same : ∀ p∈P, f p=g p) (m : ℕ) (a : ℝ) : actual P f m a=actual P g m a := by
  unfold actual value singleWeight
  split
  · congr 1
    apply sum_congr rfl
    intro p hp
    exact same p (mem_filter.mp hp).1
  · rfl

theorem reweight {frame : Frame} {n A lower : ℕ} {b : ℤ} {P : Finset ℕ} {f g : ℕ→ℝ}
    (prior : frame.Sound kept32 Grid.Q n A lower center b base P f)
    (same : ∀ p∈P, f p=g p) : frame.Sound kept32 Grid.Q n A lower center b base P g := by
  have weights (a : ℝ) : jointWeight n A base P f a=jointWeight n A base P g a := by
    funext m
    unfold jointWeight
    rw [congr_actual same]
  intro d s cell
  obtain ⟨hard,cap,mark⟩ := prior cell
  exact ⟨hard, weights _ ▸ cap, fun up kept => weights _ ▸ mark up kept⟩

theorem step_sound {i n A lower : ℕ} (mass : MassEdgeBound) {f : Frame}
    (old : f.Sound kept32 Grid.Q n A lower center (cap i) base (selectedAt i) (priceAt i)) :
    (step i f).Sound kept32 Grid.Q n A lower center (cap (i+1)) base
      (selectedAt (i+1)) (priceAt (i+1)) := by
  have dis : Disjoint (base∪selectedAt i) (Layout.block (128+i)) := by
    rw [Restart.prior_eq]
    exact Layout.prior_disjoint _
  have primes : ∀ p∈base∪selectedAt i,p.Prime := by
    rw [Restart.prior_eq, Layout.prior]
    exact fun _ hp => (Nat.mem_primesBelow.mp hp).2
  have prior : f.Sound kept32 Grid.Q n A lower center (cap i) base (selectedAt i) (priceAt (i+1)) :=
    reweight old (fun _ hp => (agrees hp).symm)
  have weights : ∀ p∈selectedAt i,0≤priceAt (i+1) p ∧ priceAt (i+1) p ≤ cap i := by
    intro p hp
    rw [show priceAt (i+1) p = priceAt i p from agrees hp]
    simpa only [cap, Int.cast_natCast] using (Restart.marks (by decide) mass p hp).2.2.2
  have fresh : ∀ p∈Layout.block (128+i),priceAt (i+1) p=cap (i+1) := by
    intro p hp
    rw [cap,next_level]
    simp only [priceAt, Restart.price, ite_eq_left hp, Int.cast_natCast]
  have increasing : cap i≤cap (i+1) := by
    unfold cap
    rw [next_level]
    exact_mod_cast Nat.sub_le_sub_right (stage_le 128 i) 800
  change (f.advance round32 Grid.Q center (cap i) (cap (i+1)) (layoutGroup (128+i))).Sound
    kept32 Grid.Q n A lower center (cap (i+1)) base (selectedAt i ∪ Layout.block (128+i)) (priceAt (i+1))
  exact Frame.advance_sound round32_valid (by decide)
    (Int.natCast_nonneg _) increasing (layout_certifies mass (128+i)) dis primes weights fresh prior

structure Replay (seed : Table) (frames : ℕ→Frame) (last : ℕ) : Prop where
  start : Refines (Frame.seed seed center) (frames 0)
  advance : ∀ i<last, Refines (step i (frames i)) (frames (i+1))

theorem Replay.sound {seed : Table} {frames : ℕ→Frame} {last n A lower : ℕ}
    (cert : Replay seed frames last) (mass : MassEdgeBound)
    (seedBound : ∀ {d s}, TerminalCell lower base d s →
      hardMass Grid.Q n A d base ≤ seed.pos s ∧ -hardMass Grid.Q n A d base ≤ seed.neg s)
    (i : ℕ) (live : i≤last) :
    (frames i).Sound kept32 Grid.Q n A lower center (cap i) base (selectedAt i) (priceAt i) := by
  induction i with
  | zero =>
    change (frames 0).Sound kept32 Grid.Q n A lower center 0 base ∅ (priceAt 0)
    exact cert.start.sound (Frame.seed_sound _ _ _ seedBound)
  | succ i previous =>
    exact (cert.advance i (Nat.lt_of_succ_le live)).sound
      (step_sound mass (previous (Nat.le_of_succ_le live)))

#print axioms Replay.sound

end
end OppermannP2.CoupledSingleton.Route
