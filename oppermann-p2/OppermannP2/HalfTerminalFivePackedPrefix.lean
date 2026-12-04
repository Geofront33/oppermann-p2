import OppermannP2.HalfTerminalFivePacked
import OppermannP2.HalfTerminalFivePrefix
import OppermannP2.HalfTerminalFiveLayout

/-! Interpret a checked packed checkpoint as a physical prefix of prime groups. -/

namespace OppermannP2.HalfTerminalFive

open Finset LegendreP2 LegendreP2.FiniteSieve LegendreP2.FiniteSieve.Packed
open LegendreP2.FiniteSieve.SimdWords
open LegendreP2.Joint (linear)
open LegendreP2.Joint.Packed (view)
open LegendreP2.Joint.Terminal.Machine (unitValue cachedExpr cachedExpr_eq fastShared_get)
open HalfJoint.ImplicitGroups (MassEdgeBound)
open HalfTerminalQuadratic (terminalHigh TerminalCell)
open Program (count)

set_option maxRecDepth 13000
set_option Elab.async false

theorem PackedState.Agrees.sound {pack : PackedState} {words : State} {n A lo level : ℕ}
    {base marked : Finset ℕ} {weight : ℕ → ℝ}
    (agrees : pack.Agrees words) (valid : words.Sound n A lo base marked weight level) :
    pack.read.Sound n A lo base marked weight level := by
  constructor
  · intro d s cell
    obtain ⟨pos,neg⟩ := agrees.hard s cell.live
    rw [show pack.read.hard.pos s=(Simd.wordTable Simd.words pack.hard).pos s from rfl,
      show pack.read.hard.neg s=(Simd.wordTable Simd.words pack.hard).neg s from rfl,←pos,←neg]
    exact valid.hard cell
  · intro d s cell live up
    rw [agrees.center up s cell.live]
    exact valid.center cell live up
  · intro d s cell live
    rw [agrees.rightNeg s cell.live]
    exact valid.rightNeg cell live

def PackedState.seed (markMasks : Simd.Cache.Masks) (coordinate : ℕ) (base : Pair) : Option PackedState := do
  let input := registers coordinate base base base ⟨0,0⟩ ⟨0,0⟩ 0 0 0 0
  let pos ← cachedExpr markMasks input (.hard (Program.res 0) 2 3 0)
  let neg ← cachedExpr markMasks input (.hard (.sub (.num 0) (Program.res 0)) 2 3 0)
  let right ← cachedExpr markMasks input (.hard (.sub (.num 0) (Program.res 1)) 2 3 0)
  return ⟨base,⟨keepMark pos,keepMark neg⟩,keepMark right⟩

theorem PackedState.seed_agrees {coordinate : ℕ} {base : Pair} {out : PackedState}
    (coords : ∀ s, s ≤ terminalHigh → view coordinate s=s)
    (checked : PackedState.seed (Simd.Cache.make count) coordinate base=some out) :
    out.Agrees (State.seed (Simd.wordTable Simd.words base)) := by
  simp only [PackedState.seed,cachedExpr_eq,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at checked
  obtain ⟨p,ph,n,nh,r,rh,rfl⟩ := checked
  let input := registers coordinate base base base ⟨0,0⟩ ⟨0,0⟩ 0 0 0 0
  let eval := fun s (fits : s ≤ terminalHigh) e z
      (h : Joint.Terminal.Machine.fastShared count input e=some z) =>
    fastShared_get input e (by decide) (fits.trans_lt (by decide : terminalHigh<count)) (coords s fits) h
  constructor
  · exact fun _ _ => ⟨rfl,rfl⟩
  · intro up s fits
    cases up
    · refine (keepMark_view n fits).trans ((eval s fits _ _ nh).trans ?_)
      simp [unitValue,Program.res,referenceResidual,State.seed,input,
        registers,Simd.wordTable,Simd.words]
    · refine (keepMark_view p fits).trans ((eval s fits _ _ ph).trans ?_)
      simp [unitValue,Program.res,referenceResidual,State.seed,input,
        registers,Simd.wordTable,Simd.words]
  · intro s fits
    refine (keepMark_view r fits).trans ((eval s fits _ _ rh).trans ?_)
    simp [unitValue,Program.res,referenceResidual,State.seed,input,registers,Simd.wordTable,Simd.words]
    rw [show (s:ℤ)-33953=-832+((s:ℤ)-33121) by omega]

def stageLevel : ℕ → ℕ
  | 0 => 0
  | i+1 => (Layout.group i).score

private theorem stageLevel_le (i : ℕ) : stageLevel i ≤ (Layout.group i).score := by
  cases i
  · exact Nat.zero_le _
  · change (Layout.group _).score ≤ (Layout.group _).score
    rw [Layout.group_score,Layout.group_score]
    exact Layout.level_grow _

private theorem stage_rebate (i : ℕ) : 832 ≤ (Layout.group i).score := by
  rw [Layout.group_score]
  exact (by decide : 832 ≤ Layout.level 0).trans (Layout.level_mono (Nat.zero_le _))

noncomputable def selected : ℕ → Finset ℕ
  | 0 => ∅
  | i+1 => selected i∪Layout.block i

noncomputable def prices : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | i+1 => fun p => if p∈Layout.block i then ((Layout.group i).score:ℝ)-832 else prices i p

noncomputable def physicalPrefix (i : ℕ) (pack : PackedState) : Prefix :=
  ⟨stageLevel i,selected i,prices i,pack.read⟩

theorem base_with_selected (i : ℕ) : basePrimes∪selected i=Layout.prior i := by
  induction i with
  | zero => rw [selected,union_empty,Layout.prior,Layout.endpoint_zero]
  | succ i ih => rw [selected,←union_assoc,ih,Layout.prior_union]

theorem packed_seed_sound {n A lo coordinate : ℕ} {base : Pair} {pack : PackedState}
    (coords : ∀ s, s ≤ terminalHigh → view coordinate s=s)
    (known : ∀ {d s}, TerminalCell lo basePrimes d s →
      HalfJoint.hardMass Grid.Q n A d basePrimes ≤ (Simd.wordTable Simd.words base).pos s ∧
        -HalfJoint.hardMass Grid.Q n A d basePrimes ≤ (Simd.wordTable Simd.words base).neg s)
    (checked : PackedState.seed (Simd.Cache.make count) coordinate base=some pack) :
    (physicalPrefix 0 pack).Sound n A lo := by
  have good := Prefix.seed_sound known
  exact ⟨(PackedState.seed_agrees coords checked).sound good.physical,good.origin,good.prices⟩

theorem packed_advance_sound {n A lo i coordinate : ℕ} {base : Pair} {old after : PackedState}
    (coords : ∀ s, s ≤ terminalHigh → view coordinate s=s)
    (mass : MassEdgeBound)
    (known : ∀ {d s}, TerminalCell lo basePrimes d s →
      HalfJoint.hardMass Grid.Q n A d basePrimes ≤ (Simd.wordTable Simd.words base).pos s)
    (valid : (physicalPrefix i old).Sound n A lo)
    (checked : old.advance (Simd.Cache.make (terminalHigh+1)) (Simd.Cache.make count) coordinate base
      (decide (stageLevel i=0)) ((stageLevel i-832:ℕ):ℤ) (Layout.group i)=some after) :
    (physicalPrefix (i+1) after).Sound n A lo := by
  have disjoint : Disjoint (basePrimes∪selected i) (Layout.block i) := by
    rw [base_with_selected]
    exact Layout.prior_disjoint i
  have next := Prefix.advance_sound valid (stageLevel_le i) (stage_rebate i) disjoint known
    (Layout.group_certificate mass i)
  have aligned := PackedState.advance_agrees (stage_rebate i) (Int.natCast_nonneg _) coords checked
  exact ⟨aligned.sound next.physical,next.origin,next.prices⟩

#print axioms PackedState.Agrees.sound
#print axioms packed_seed_sound
#print axioms packed_advance_sound

end OppermannP2.HalfTerminalFive
