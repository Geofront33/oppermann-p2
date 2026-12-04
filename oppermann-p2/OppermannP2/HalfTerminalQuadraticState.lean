import OppermannP2.HalfTerminalQuadraticStage
import OppermannP2.HalfTerminalQuadraticWords

/-! The invariants checked at a terminal replay checkpoint. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2.FiniteSieve HalfJoint
open LegendreP2.Joint (linear linear_ge)

structure TerminalWords where
  hard : Table
  marks : ℕ→ℕ→Bool→ℤ

structure TerminalWords.Sound (Q n A lower level : ℕ) (initial : Bool)
    (base P : Finset ℕ) (w : ℕ→ℝ) (t : TerminalWords) : Prop where
  hard : ∀ {d s}, TerminalCell lower (base∪P) d s →
    hardMass Q n A d (base∪P) ≤ t.hard.pos s ∧ -hardMass Q n A d (base∪P) ≤ t.hard.neg s
  marked : ∀ {d s m}, TerminalCell lower (base∪P) d s → m<4 →
    (initial=true ∨ (m+1)*level ≤ s) → ∀ up,
    signed Q n A d (jointWeight n A base P w (channelResidual s m)) up ≤ t.marks m s up

def TerminalWords.seed (hard : Table) : TerminalWords where
  hard := hard
  marks m s up := linear (if up then channelResidual s m else -channelResidual s m) (hard.pos s) (hard.neg s)

theorem TerminalWords.seed_sound {Q n A lower : ℕ} {base : Finset ℕ} (w : ℕ→ℝ) (hard : Table)
    (emptyBound : ∀ {d s}, TerminalCell lower base d s →
      hardMass Q n A d base ≤ hard.pos s ∧ -hardMass Q n A d base ≤ hard.neg s) :
    (TerminalWords.seed hard).Sound Q n A lower 0 true base ∅ w := by
  refine ⟨fun c => by simpa [TerminalWords.seed] using emptyBound (by simpa using c),?_⟩
  intro d s m c _ _ up
  have ⟨positive,negative⟩ := emptyBound (d:=d) (s:=s) (by simpa using c)
  rw [signed_eq_hard,signed_empty]
  cases up
  · simpa only [TerminalWords.seed, sign,Bool.false_eq_true,ite_false,neg_one_mul,
      ←neg_mul,Int.cast_neg] using linear_ge (c:=-(channelResidual s m)) positive negative
  · simpa only [TerminalWords.seed,sign,ite_true,one_mul] using
      linear_ge (c:=channelResidual s m) positive negative

def TerminalWords.lastChannel (initial : Bool) (level s : ℕ) : ℕ :=
  if initial then 3 else min 3 (s/level-1)

def TerminalWords.read (t : TerminalWords) (initial : Bool) (level s target : ℕ) (up : Bool) : ℤ :=
  signedWordAt t.hard t.marks s (TerminalWords.lastChannel initial level s) target up

theorem TerminalWords.read_sound {Q n A lower level d s target : ℕ} {initial up : Bool}
    {base P : Finset ℕ} {w : ℕ→ℝ} {t : TerminalWords} {cap : ℝ}
    (sound : t.Sound Q n A lower level initial base P w)
    (reachable : initial=true ∨ 0<level ∧ level ≤ s)
    (cell : TerminalCell lower (base∪P) d s) (cap_nonnegative : 0 ≤ cap)
    (weights : ∀ p∈P,0 ≤ w p ∧ w p ≤ cap) :
    signed Q n A d (jointWeight n A base P w target) up ≤ t.read initial level s target up := by
  obtain ⟨positive,negative⟩ := sound.hard cell
  apply signedWordAt_sound w target up t.hard t.marks cap_nonnegative weights positive negative
  intro m available
  have small : TerminalWords.lastChannel initial level s ≤ 3 := by
    unfold TerminalWords.lastChannel
    split <;> first | exact le_rfl | exact min_le_left _ _
  apply sound.marked cell (by omega) _ up
  rcases reachable with first | ⟨levelPositive, levelFits⟩
  · exact Or.inl first
  by_cases first : initial=true
  · exact Or.inl first
  apply Or.inr
  have quotientPositive : 1 ≤ s/level :=
    (Nat.le_div_iff_mul_le levelPositive).mpr (by simpa only [Nat.one_mul] using levelFits)
  apply (Nat.le_div_iff_mul_le levelPositive).mp
  rw [TerminalWords.lastChannel,ite_eq_right first] at available
  have atMost := available.trans (min_le_right 3 (s/level-1))
  omega

#print axioms TerminalWords.seed_sound
#print axioms TerminalWords.read_sound

end OppermannP2.HalfTerminalQuadratic
