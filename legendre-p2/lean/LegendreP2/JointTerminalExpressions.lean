module

public import LegendreP2.JointWordExpr
public meta import LegendreP2.SimdWords

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.Joint.Terminal.Machine
open FiniteSieve SimdWords
open LegendreP2.Joint.Packed (Expr bias view scalarTerm)

/-- Scalar interpretation with a unit-spaced score coordinate. -/
def unitValue (env : ℕ→ℕ→ℕ) (K x : ℕ) : Expr→ℤ
  | .num z=>z
  | .coord=>x
  | .get c d=>if x+d<K then (env c (x+d):ℤ)-bias else 0
  | .add a b=>unitValue env K x a+unitValue env K x b
  | .sub a b=>unitValue env K x a-unitValue env K x b
  | .least a b=>min (unitValue env K x a) (unitValue env K x b)
  | .term l h a=>scalarTerm l h (unitValue env K x a)
  | .hard a p n d=>linear (unitValue env K x a) (env p (x+d)) (-(env n (x+d):ℤ))
  | .left k a b=>if x<k then unitValue env K x a else unitValue env K x b

/-- Unit coordinates occupy register 20. The existing vector instructions
then apply to unit, four-point and implicit prime score groups alike. -/
def lower : Expr→Expr
  | .num z=>.num z
  | .coord=>.get 20 0
  | .get c d=>.get c d
  | .add a b=>.add (lower a) (lower b)
  | .sub a b=>.sub (lower a) (lower b)
  | .least a b=>.least (lower a) (lower b)
  | .term l h a=>.term l h (lower a)
  | .hard a p n d=>.hard (lower a) p n d
  | .left k a b=>.left k (lower a) (lower b)

private theorem lower_run (e : Expr) (K a b : ℕ) (regs : ℕ→ℕ) :
    (lower e).run K a regs=(lower e).run K b regs := by
  induction e <;> simp only [lower,Expr.run, *]

private theorem lower_value {env : ℕ→ℕ→ℕ} {K x : ℕ} (hx : x<K)
    (coord : (env 20 x:ℤ)-bias=x) (e : Expr) :
    (lower e).scalar env K x=unitValue env K x e := by
  induction e <;> simp only [lower,Expr.scalar,unitValue,Nat.add_zero,if_pos hx,if_true,coord, *]

def eval (K : ℕ) (regs : ℕ→ℕ) (e : Expr) := (lower e).run K 0 regs

theorem eval_get {K x : ℕ} (regs : ℕ→ℕ) (e : Expr)
    (count : K≤34176) (hx : x<K) (coord : view (regs 20) x=x)
    {z : ℕ} (done : eval K regs e=some z) :
    view z x=unitValue (fun c i=>digit (regs c) i) K x e := by
  let a:=splat K (bias+4*x)
  have h : view a x=(4*x:ℕ) := by
    rw [view,show a=splat K (bias+4*x) from rfl,digit_splat _ _ _ (by
      unfold bias radix width; omega),if_pos hx]
    push_cast;ring
  rw [eval,lower_run e K 0 a regs] at done
  exact ((lower e).run_get regs hx h done).trans (lower_value (env:=fun c i=>digit (regs c) i) hx coord e)

private def coordinateTree (start : ℕ) : ℕ→ℕ
  | 0=>bias+start
  | n+1=>
    let half:=2^n
    mix half (coordinateTree start n) ((coordinateTree (start+half) n) <<< (width*half))

private theorem coordinateDigit (start depth x : ℕ) (hx : x<2^depth) (limit : start+2^depth≤65536) :
    digit (coordinateTree start depth) x=bias+(start+x) := by
  induction depth generalizing start x with
  | zero=>
    have eq : x=0 := by simp at hx;omega
    subst x
    change digit (bias+start) 0=_
    rw [digit_zero,Nat.mod_eq_of_lt (by unfold bias radix width;omega)]
    simp
  | succ n ih=>
    rw [coordinateTree,mix_get]
    rw [pow_succ] at hx limit
    split_ifs with left
    · exact ih _ _ left (by omega)
    · have p : x=2^n+(x-2^n) := by omega
      set w:=coordinateTree (start+2^n) n
      have shift : digit (w <<< (width*2^n)) x=digit w (x-2^n) := by
        conv_lhs=>rw [p,←digit_drop]
        simp [drop,Nat.shiftLeft_shiftRight]
      rw [shift,ih _ _ (by omega) (by omega)]
      omega

open Lean Elab Term in
elab "terminalCoordinate%" : term => return mkNatLit (mix 34176 (coordinateTree 0 16) 0)

noncomputable def coords : ℕ := terminalCoordinate%

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 100000 in
private theorem coords_eq : coords=mix 34176 (coordinateTree 0 16) 0 := rfl

theorem coords_get {x : ℕ} (h : x<34176) : view coords x=x := by
  rw [view,coords_eq,mix_get,if_pos h,coordinateDigit 0 16 x (by omega) (by decide)]
  simp

end LegendreP2.Joint.Terminal.Machine
