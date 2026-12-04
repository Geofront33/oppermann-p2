module

public import LegendreP2.DyadicSmoothMesh
public import LegendreP2.DyadicPrimeMass

@[expose] public section

namespace LegendreP2.DyadicSmooth.Mesh
open Finset Real

/-- A rational upper bound for exp(-x), obtained by taking powers of two and
using the tangent bound on the remaining interval of length 0.694. -/
def expUpper (x : ℚ) : ℚ :=
  let k := ⌊x/(0.694:ℚ)⌋₊
  1 / ((2:ℚ)^k*(1+x-0.694*k))

theorem expUpper_sound {x : ℚ} (hx : 0≤x) : exp (-(x:ℝ)) ≤ (expUpper x : ℝ) := by
  let k := ⌊x/(0.694:ℚ)⌋₊
  have hk : (k:ℚ) ≤ x/0.694 := Nat.floor_le (by positivity)
  have low : (0.694:ℝ)*k ≤ x := by
    have h : (0.694:ℚ)*k ≤ x := by linarith [(le_div_iff₀ (by norm_num : (0:ℚ)<0.694)).mp hk]
    have r : (((0.694:ℚ)*k : ℚ):ℝ) ≤ (x:ℝ) := Rat.cast_le.mpr h
    norm_num at r ⊢
    exact r
  let r := (x:ℝ)-0.694*k
  have pos : 0≤r := sub_nonneg.mpr low
  have two : (2:ℝ) ≤ exp 0.694 := by
    rw [←log_le_iff_le_exp (by norm_num : (0:ℝ)<2)]
    linarith only [log_two_lt_d9]
  have den : (2:ℝ)^k*(1+r) ≤ exp (x:ℝ) := calc
    _ ≤ (exp 0.694)^k*exp r := mul_le_mul (pow_le_pow_left₀ (by norm_num) two _) (by linarith [add_one_le_exp r]) (by linarith) (by positivity)
    _ = _ := by rw [←exp_nat_mul,←exp_add]; congr 1; dsimp [r]; ring
  have denpos : 0<(2:ℝ)^k*(1+r) := by positivity
  have reciprocal := one_div_le_one_div_of_le denpos den
  rw [exp_neg,←one_div]
  refine reciprocal.trans_eq ?_
  unfold expUpper
  push_cast
  norm_num [r,k]
  ring

structure Config where
  Y : ℚ
  h : ℚ
  first : ℕ
  deriving Repr

def Config.W (g : Config) := 24*g.h
def Config.y (g : Config) (s : ℕ) := g.Y-s*g.h
def Config.t (g : Config) (i : ℕ) := (g.first+i)*g.h
def Config.n (g : Config) := 24-g.first

def Config.base (g : Config) (s : ℕ) := 0.622+32*expUpper (g.y s)
def Config.full (g : Config) := g.W+151.3/(g.W-1)^4+(g.W+1)*expUpper (g.W-1)
def Config.tail (g : Config) (i : ℕ) :=
  let t := g.t i
  g.W-t+151.3*(2/t^4+1/(3*t^3))

def envelope (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => f 0
  | i+1 => max (envelope f i) (f (i+1))

theorem le_envelope (f : ℕ → ℚ) (i : ℕ) : f i ≤ envelope f i := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact le_max_right ..

def cof (g : Config) (data : ℕ → ℕ → ℚ) (d s : ℕ) :=
  envelope (fun i => data d (s+g.first+i))

def weighted (g : Config) (c : ℕ → ℚ) :=
  c 0 * g.full + (∑ i∈range g.n, (c (i+1)-c i)*g.tail i)

def cell (g : Config) (data : ℕ → ℕ → ℚ) (d s : ℕ) : Bool :=
  if g.y s ≤ 0 ∨ g.base s ≤ data d s then true else
  match d with
  | 0 => false
  | j+1 =>
    let c := cof g data j s
    decide (g.W<g.y s ∧ 0≤c 0 ∧ weighted g c ≤ data d s*g.y s)

def checked (g : Config) (data : ℕ → ℕ → ℚ) :=
  (List.range 7).all fun d => (List.range (145-24*d)).all fun s => cell g data d s

end LegendreP2.DyadicSmooth.Mesh
