module

public import LegendreP2.JointTerminalFastExpr

@[expose] public section

namespace LegendreP2.Joint.Terminal.Machine
open FiniteSieve SimdWords
open LegendreP2.Joint.Packed (Expr view)

deriving instance DecidableEq for Expr

def competing (candidate old : Expr) : Option Expr :=
  match candidate with
  | .least current alternative => if current=old then some alternative else none
  | _ => none

private theorem competing_spec {candidate old alternative : Expr} (h : competing candidate old=some alternative) :
    candidate=.least old alternative := by
  cases candidate <;> simp only [competing] at h <;> try contradiction
  split at h
  · rename_i eq
    cases eq
    cases h
    rfl
  · contradiction

private theorem mixed (cut left right x : ℕ) :
    view (mix cut left right) x=if x<cut then view left x else view right x := by
  unfold view;rw [mix_get];split <;>rfl

/-- Reuse the old column when the cutoff compares its minimum with a new
candidate on one side and keeps that same old column on the other. -/
def fastShared (K : ℕ) (regs : ℕ→ℕ) : Expr→Option ℕ
  | .left cut left right => do
    if let some other:=competing left right then
      let old←fastShared K regs right
      let new←fastEval K regs other
      let best←guardedMin K old new
      return mix cut best old
    if let some other:=competing right left then
      let old←fastShared K regs left
      let new←fastEval K regs other
      let best←guardedMin K old new
      return mix cut old best
    return mix cut (←fastShared K regs left) (←fastShared K regs right)
  | e => fastEval K regs e

theorem fastShared_get {K x : ℕ} (regs : ℕ→ℕ) (e : Expr)
    (count : K≤34176) (hx : x<K) (coord : view (regs 20) x=x)
    {z : ℕ} (done : fastShared K regs e=some z) :
    view z x=unitValue (fun c i=>digit (regs c) i) K x e := by
  induction e generalizing z <;> first | exact fastEval_get regs _ count hx coord done | skip
  rename_i cut left right ihLeft ihRight
  cases hl : competing left right with
  | some other =>
    simp only [fastShared,hl,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at done
    obtain ⟨old,hold,new,hnew,best,hbest,rfl⟩:=done
    rw [mixed,Packed.minimum_get hbest hx,ihRight hold,fastEval_get regs _ count hx coord hnew]
    rw [competing_spec hl];rfl
  | none =>
    cases hr : competing right left with
    | some other =>
      simp only [fastShared,hl,hr,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at done
      obtain ⟨old,hold,new,hnew,best,hbest,rfl⟩:=done
      rw [mixed,Packed.minimum_get hbest hx,ihLeft hold,fastEval_get regs _ count hx coord hnew]
      rw [competing_spec hr];rfl
    | none =>
      simp only [fastShared,hl,hr,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at done
      obtain ⟨a,ha,b,hb,rfl⟩:=done
      rw [mixed,ihLeft ha,ihRight hb];rfl

end LegendreP2.Joint.Terminal.Machine
