module

public import LegendreP2.JointTerminalExpressions

@[expose] public section

namespace LegendreP2.Joint.Terminal.Machine
open FiniteSieve SimdWords
open LegendreP2.Joint.Packed (Expr bias view scalarTerm)

def constantHard (K : ℕ) (z : ℤ) (p n : ℕ) : Option ℕ := do
  if 0≤z then
    let a ← Packed.plainMul K p z.toNat
    Packed.offset K a 0
  else
    let a ← Packed.plainMul K n (-z).toNat
    Packed.offset K 0 a

private theorem constantHard_get {K x p n out : ℕ} {z : ℤ}
    (hx : x<K) (done : constantHard K z p n=some out) :
    view out x=linear z (digit p x) (-(digit n x:ℤ)) := by
  unfold constantHard at done
  split at done
  · rename_i pos
    simp only [bind,Option.bind_eq_some_iff] at done
    obtain ⟨a,ha,h⟩:=done
    rw [Packed.offset_get h hx,Packed.plainMul_get ha,linear,if_pos pos]
    simp [digit,Nat.cast_mul,Int.toNat_of_nonneg pos,mul_comm]
  · rename_i neg
    simp only [bind,Option.bind_eq_some_iff] at done
    obtain ⟨a,ha,h⟩:=done
    rw [Packed.offset_get h hx,Packed.plainMul_get ha,linear,if_neg neg]
    simp [digit,Int.toNat_of_nonneg (show 0≤ -z by omega)]
    ring

/-- Use one checked word multiplication for a constant hard-sieve coefficient. -/
def fastEval (K : ℕ) (regs : ℕ→ℕ) : Expr→Option ℕ
  | .num z => eval K regs (.num z)
  | .coord => eval K regs .coord
  | .get c d => eval K regs (.get c d)
  | .add a b => do Packed.add K (←fastEval K regs a) (←fastEval K regs b)
  | .sub a b => do Packed.offset K (←fastEval K regs a) (←fastEval K regs b)
  | .least a b => do guardedMin K (←fastEval K regs a) (←fastEval K regs b)
  | .term l h a => do Packed.scale K l h (←fastEval K regs a)
  | .hard a p n d =>
    match a with
    | .num z => constantHard K z (drop (regs p) d) (drop (regs n) d)
    | a => eval K regs (.hard a p n d)
  | .left k a b => do return mix k (←fastEval K regs a) (←fastEval K regs b)

theorem fastEval_get {K x : ℕ} (regs : ℕ→ℕ) (e : Expr)
    (count : K≤34176) (hx : x<K) (coord : view (regs 20) x=x)
    {z : ℕ} (done : fastEval K regs e=some z) :
    view z x=unitValue (fun c i=>digit (regs c) i) K x e := by
  induction e generalizing z with
  | num t => exact eval_get regs _ count hx coord done
  | coord => exact eval_get regs _ count hx coord done
  | get c d => exact eval_get regs _ count hx coord done
  | add a b ha hb =>
    simp only [fastEval,bind,Option.bind_eq_some_iff] at done
    obtain ⟨l,hl,r,hr,h⟩:=done
    rw [Packed.add_get h hx,ha hl,hb hr];rfl
  | sub a b ha hb =>
    simp only [fastEval,bind,Option.bind_eq_some_iff] at done
    obtain ⟨l,hl,r,hr,h⟩:=done
    rw [Packed.offset_get h hx]
    have p:=ha hl
    have n:=hb hr
    unfold view at p n
    simp only [unitValue]
    omega
  | least a b ha hb =>
    simp only [fastEval,bind,Option.bind_eq_some_iff] at done
    obtain ⟨l,hl,r,hr,h⟩:=done
    rw [Packed.minimum_get h hx,ha hl,hb hr];rfl
  | term l h a ha =>
    simp only [fastEval,bind,Option.bind_eq_some_iff] at done
    obtain ⟨s,hs,done⟩:=done
    let g : Group:=⟨1,0,fun _=>l,fun _=>h⟩
    rw [Packed.scale_get g 0 done hx,ha hs];rfl
  | hard a p n d _ =>
    cases a <;> first | exact eval_get regs _ count hx coord done | skip
    rename_i t
    rw [constantHard_get hx done,digit_drop,digit_drop,Nat.add_comm d x];rfl
  | left k a b ha hb =>
    simp only [fastEval,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at done
    obtain ⟨l,hl,r,hr,rfl⟩:=done
    simp only [view,mix_get,unitValue]
    by_cases h : x<k
    · simpa only [if_pos h,view] using ha hl
    · simpa only [if_neg h,view] using hb hr

end LegendreP2.Joint.Terminal.Machine
