module

public import LegendreP2.JointStreamFlow

@[expose] public section

namespace LegendreP2.Joint.Packed.Family
open Finset FiniteSieve FiniteTriangle Greaves MarkBuckets Cutpoints BlockSieve SimdWords
open FiniteSieve.Packed (Pair)

/-- The master shape can vary independently of the partition of medium primes. -/
class Shape where
  extension : ℕ
  intercept : ℕ
  rebate : ℕ
  rebate_le : rebate≤2048
  grid_fits : 4096+extension≤8192

variable [Shape]

def E := SoftRows.start Shape.extension
def stop := E+639
def Y := Shape.intercept
def rebate := Shape.rebate
def count := SoftRows.bound Shape.extension+1

theorem count_pos : 0<count := Nat.zero_lt_succ _

theorem capacity : stop=4*(count-1)+3 := by
  unfold stop E count SoftRows.bound SoftRows.start First.start First.shortTop
  omega

omit [Shape] in
def coordinateTree (start : ℕ) : ℕ→ℕ
  | 0=>bias+4*start
  | n+1=>
    let half:=2^n
    mix half (coordinateTree start n) ((coordinateTree (start+half) n) <<< (width*half))

omit [Shape] in
private theorem coordinateDigit (start depth i : ℕ) (hi : i<2^depth) (limit : start+2^depth≤8192) :
    digit (coordinateTree start depth) i=bias+4*(start+i) := by
  induction depth generalizing start i with
  | zero =>
    have eq : i=0 := by simp at hi;omega
    subst i
    change digit (bias+4*start) 0=_
    rw [digit_zero,Nat.mod_eq_of_lt (by unfold bias radix width; omega)]
    simp
  | succ n ih =>
    rw [coordinateTree,mix_get]
    rw [pow_succ] at hi limit
    split_ifs with left
    · exact ih _ _ left (by omega)
    · have p : i=2^n+(i-2^n) := by omega
      set w:=coordinateTree (start+2^n) n
      have shift : digit (w <<< (width*2^n)) i=digit w (i-2^n) := by
        conv_lhs=>rw [p,←digit_drop]
        simp [drop,Nat.shiftLeft_shiftRight]
      rw [shift,ih _ _ (by omega) (by omega)]
      omega


def coords := mix count (coordinateTree 0 13) 0

theorem coords_get {i : ℕ} (hi : i<count) : view coords i=(4*i:ℕ) := by
  have lim:=Shape.grid_fits
  have hcount : count=4096+Shape.extension := by unfold count SoftRows.bound First.shortTop;omega
  rw [view,coords,mix_get,if_pos hi,coordinateDigit 0 13 i (by rw [hcount] at hi;omega) (by decide)]
  push_cast;ring

def intercept (m : ℕ) := Y+4+rebate*m
def residual (m : ℕ) : Expr := .sub (constant (intercept m)) .coord

def previous (m : ℕ) (u : Bool) (j v : ℕ) : Expr :=
  let wide:=m+j
  let slot:=min 1 wide
  let shift:=j*(v/4)
  let stored:=Expr.get (jointIndex slot u) shift
  if wide≤1 then stored
  else .add stored (.hard (.num (if u then ((wide-1)*rebate:ℕ) else -(((wide-1)*rebate:ℕ):ℤ))) 2 3 shift)

def prefix₁ (g : FiniteSieve.Group) (m : ℕ) (u : Bool) : Expr :=
  .add (.get (jointIndex m u) 0) (.term (g.low 1) (g.high 1) (previous m (!u) 1 g.score))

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

def start (base : Pair) : Option State := do
  let f (m : ℕ) (u : Bool) := (Expr.hard (if u then residual m else .sub (.num 0) (residual m)) 0 1 0).run count coords (startRegs base)
  return ⟨base,←f 0 true,←f 0 false,←f 1 true,←f 1 false⟩

def update (base : Pair) (s : State) (g : FiniteSieve.Group) : Option State := do
  let after←Simd.stage Simd.words (count-1) (Greaves.First.compressed g) s.hard
  let c₁←checkedMulDiv count s.hard.a (g.high 1) true
  let c₂←checkedMulDiv count s.hard.a (g.high 2) true
  let ctx:=regs base s after c₁ c₂
  let f (m : ℕ) (u : Bool) := (rule g m u).run count coords ctx
  return ⟨after,←f 0 true,←f 0 false,←f 1 true,←f 1 false⟩


end LegendreP2.Joint.Packed.Family
