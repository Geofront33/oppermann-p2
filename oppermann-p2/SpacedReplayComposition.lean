import SpacedReceipts

namespace PromotedCutoff.SpacedReplay

open OppermannP2 HalfTerminalQuadratic Shared HalfJoint HalfTerminalFive
open LegendreP2 FiniteSieve
open LegendreP2.Joint (hits)
open SieveMass (halfInterval)
open EarlyMarkedQuotes SpacedReceipts
open HalfJoint.ImplicitGroups (MassEdgeBound)

abbrev HitBound (n A : ℕ) : Prop :=
  ∀ i x, x ∈ halfInterval n A → (hits (Layout.block (128+i)) x).card ≤ 34

abbrev SeedBound (n A lower : ℕ) : Prop :=
  ∀ {d s}, TerminalCell lower (Layout.prior 128) d s →
    hardMass Grid.Q n A d (Layout.prior 128) ≤ seed.pos s ∧
    -hardMass Grid.Q n A d (Layout.prior 128) ≤ seed.neg s

abbrev Sound := Restart.StateSound 128 400

/-- A block exports the checked states throughout its interval and a
transfer to a specified endpoint. Both use the same initial state. -/
structure CheckedBlock (first last : ℕ) (startWords endWords : TerminalWords)
    (frames : ℕ → TerminalWords) : Prop where
  inside : ∀ {n A lower stage}, MassEdgeBound → HitBound n A → SeedBound n A lower →
    Sound n A lower first startWords →
    first ≤ stage → stage ≤ last → Sound n A lower stage (frames stage)
  endpoint : ∀ {n A lower}, MassEdgeBound → HitBound n A → SeedBound n A lower →
    Sound n A lower first startWords → Sound n A lower last endWords

def joinedFrames (seam : ℕ) (left right : ℕ → TerminalWords) (stage : ℕ) : TerminalWords :=
  if stage ≤ seam then left stage else right stage

theorem joinedFrames_left {seam stage : ℕ} {left right : ℕ → TerminalWords}
    (before : stage ≤ seam) : joinedFrames seam left right stage = left stage :=
  ite_eq_left before

theorem joinedFrames_right {seam stage : ℕ} {left right : ℕ → TerminalWords}
    (later : seam < stage) : joinedFrames seam left right stage = right stage :=
  ite_eq_right (not_le_of_gt later)

theorem CheckedBlock.join {first seam last : ℕ}
    {startWords seamWords endWords : TerminalWords} {left right : ℕ → TerminalWords}
    (before : CheckedBlock first seam startWords seamWords left)
    (following : CheckedBlock seam last seamWords endWords right) :
    CheckedBlock first last startWords endWords (joinedFrames seam left right) where
  inside {n A lower stage} mass hits seed started lo hi := by
    by_cases earlier : stage ≤ seam
    · rw [joinedFrames_left earlier]
      exact before.inside mass hits seed started lo earlier
    · have later := lt_of_not_ge earlier
      rw [joinedFrames_right later]
      exact following.inside mass hits seed (before.endpoint mass hits seed started) later.le hi
  endpoint mass hits seed started :=
    following.endpoint mass hits seed (before.endpoint mass hits seed started)

/-- Join an already verified initial part to a block that begins at its
final state. A row can then use any stage in the resulting interval. -/
theorem CheckedBlock.extend {first last : ℕ} {startWords endWords : TerminalWords}
    {prefixFrames frames : ℕ → TerminalWords}
    (block : CheckedBlock first last startWords endWords frames)
    (initial : StateFamily prefixFrames first (fun _ => True))
    (agrees : prefixFrames first = startWords) :
    StateFamily (joinedFrames first prefixFrames frames) last (fun _ => True) := by
  intro n A lower stage upper _ hits seed
  by_cases before : stage ≤ first
  · rw [joinedFrames_left before]
    exact initial before trivial hits seed
  · have later := lt_of_not_ge before
    have started : Sound n A lower first startWords :=
      agrees ▸ initial le_rfl trivial hits seed
    rw [joinedFrames_right later]
    exact block.inside verified_joint_mass_edge hits seed started later.le upper

#print axioms CheckedBlock.join
#print axioms CheckedBlock.extend

end PromotedCutoff.SpacedReplay
