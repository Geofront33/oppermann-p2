module

public import LegendreP2.JointCoordinates
public import LegendreP2.JointHardSound

@[expose] public section

namespace LegendreP2.Joint.Packed
open FiniteSieve SimdWords
open FiniteSieve.Packed (Pair)
open Greaves (First.Descriptor)

abbrev E : ℕ:=25600
abbrev stop : ℕ:=26239
abbrev Y : ℕ:=25328
abbrev rebate : ℕ:=672

def level (i : ℕ) : ℕ :=
  if i≤32 then 2048+16*i else if i≤40 then 2560+32*(i-32) else 2816+64*(i-40)

def group (i : ℕ) : FiniteSieve.Group :=
  if i<40 then (Greaves.First.cell (level i) (level (i+1))).group
  else Greaves.Analytic.group Grid.Q stop (level i) (level (i+1))

def constant (i : ℕ) : Expr := .num i
def intercept (m : ℕ) := Y+4+rebate*m
def residual (m : ℕ) : Expr := .sub (constant (intercept m)) .coord

def jointIndex (m : ℕ) (u : Bool) := 6+2*m+(if u then 0 else 1)

def previous (m : ℕ) (u : Bool) (j v : ℕ) : Expr :=
  let wide:=m+j
  let slot:=min 1 wide
  let shift:=j*(v/4)
  let stored:=Expr.get (jointIndex slot u) shift
  if wide≤1 then stored
  else .add stored (.hard (.num (if u then ((wide-1)*rebate:ℕ) else -(((wide-1)*rebate:ℕ):ℤ))) 2 3 shift)

def extra (a : Expr) (b v j : ℕ) : Expr :=
  .hard (.sub (constant ((j+1)*b)) a) (10+j) 12 ((j+1)*(v/4))

def prefix₁ (g : FiniteSieve.Group) (m : ℕ) (u : Bool) : Expr :=
  .add (.get (jointIndex m u) 0) (.term (g.low 1) (g.high 1) (previous m (!u) 1 g.score))

def offer (atMost : ℕ) (old choice : Expr) : Expr :=
  .left (atMost/4+1) (.least choice old) old

/-- Only orders 0, 1 and 2 are needed for the first five joint rows.
An unavailable correction excludes that candidate on its exact suffix. -/
def rule (g : FiniteSieve.Group) (m : ℕ) (u : Bool) : Expr :=
  let v:=g.score
  let b:=v-rebate
  let A:=intercept m
  let a:=residual m
  let zero:=Expr.get (jointIndex m u) 0
  let bound:=if u then Expr.add (.hard (constant b) 0 1 0) (.hard (.sub a (constant b)) 4 5 0)
    else Expr.hard (.sub (.num 0) a) 4 5 0
  let ans:=if u then
    let one:=offer (max (stop-v) (A-b)) bound (.add zero (extra a b v 0))
    offer (min (stop-2*v) (A-3*b)) one
      (.add (prefix₁ g m true) (.term (g.low 2) (g.high 2) (previous m true 2 v)))
    else offer (min (stop-v) (max (stop-2*v) (A-2*b))) bound
      (.add (prefix₁ g m false) (extra a b v 1))
  .left (((m+1)*v+3)/4) (.num 0) ans

structure State where
  hard : Pair
  up₀ : ℕ
  down₀ : ℕ
  up₁ : ℕ
  down₁ : ℕ
  deriving Repr

def State.word (s : State) (m : ℕ) (up : Bool) :=
  if m=0 then (if up then s.up₀ else s.down₀) else (if up then s.up₁ else s.down₁)

def startRegs (a : Pair) : ℕ→ℕ
  | 0=>a.a | 1=>a.b | _=>0

def start (base : Pair) : Option State := do
  let f (m : ℕ) (u : Bool) := (Expr.hard (if u then residual m else .sub (.num 0) (residual m)) 0 1 0).run count coords (startRegs base)
  return ⟨base,←f 0 true,←f 0 false,←f 1 true,←f 1 false⟩

def regs (base : Pair) (s : State) (after : Pair) (coef₁ coef₂ : ℕ) : ℕ→ℕ
  | 0=>base.a | 1=>base.b | 2=>s.hard.a | 3=>s.hard.b
  | 4=>after.a | 5=>after.b | 6=>s.up₀ | 7=>s.down₀
  | 8=>s.up₁ | 9=>s.down₁ | 10=>coef₁ | 11=>coef₂ | _=>0

def update (base : Pair) (s : State) (g : FiniteSieve.Group) : Option State := do
  let after←Simd.stage Simd.words (count-1) (Greaves.First.compressed g) s.hard
  let c₁←checkedMulDiv count s.hard.a (g.high 1) true
  let c₂←checkedMulDiv count s.hard.a (g.high 2) true
  let ctx:=regs base s after c₁ c₂
  let f (m : ℕ) (u : Bool) := (rule g m u).run count coords ctx
  return ⟨after,←f 0 true,←f 0 false,←f 1 true,←f 1 false⟩

def advance (base : Pair) (i : ℕ) : ℕ→State→Option State
  | 0,s=>some s
  | n+1,s=>do let v←advance base i n s;update base v (group (i+n))

end LegendreP2.Joint.Packed
