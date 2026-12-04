module

public import LegendreP2.DyadicPriceWords

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.PriceWords
open Real TentFourier
noncomputable section

def population (i : ℕ) (pos : 0 < i) : Bound (primeFraction i) :=
  (Bound.rat 1001 (690*i) (by positivity)).castValue (by unfold primeFraction;push_cast;ring)

def unit : Bound (1:ℝ) := (Bound.rat 1 1 (by decide)).castValue (by norm_num)

def phase (z : ℤ) (x : ℝ) (h : (z:ℝ)/128=x) : Bound (pow2 x) :=
  (Bound.pow z).castValue (congrArg pow2 h)

def length (j p : ℕ) : Bound (1+(2:ℝ)^j/(2:ℝ)^p) :=
  unit.sum ((Bound.pow (128*((j:ℤ)-p))).castValue (by
    unfold pow2;push_cast
    rw [show 128*((j:ℝ)-p)/128=j-p by ring,rpow_sub (by norm_num : 0<(2:ℝ))]
    simp only [Real.rpow_natCast]))

def pUpper (j : ℕ) (pos : 0<j) : Bound (primeUpper j) :=
  (Bound.rat 4 15 (by decide)).minimum (((unit.minimum
    ((Bound.rat 200 (69*j) (by positivity)).castValue (y := 200/(69*(j:ℝ))) (by push_cast;rfl))).scale 385 1000 (by decide)).castValue (by norm_num))

def pLower (j : ℕ) (pos : 0<j) : Bound (primeLower j) :=
  (Bound.rat 4 3 (by decide)).minimum
    ((phase (-16*(j:ℤ)) (-(j:ℝ)/8) (by push_cast;ring)).sum
      ((Bound.rat 1600 (207*j) (by positivity)).castValue (by push_cast;rfl)))

def directPowers (a i r : ℕ) : Bound
    (min ((2:ℝ)^(i+r)/pow2 ((a:ℝ)/4/2)) (100/99*((2:ℝ)^(i+r)/pow2 ((a:ℝ)/4/2))^2)) := by
  let z:ℤ:=128*((i:ℤ)+r)-16*a
  have main : (z:ℝ)/128=(i:ℝ)+r-(a:ℝ)/4/2 := by dsimp [z];push_cast;ring
  have val1 : pow2 ((z:ℝ)/128)=(2:ℝ)^(i+r)/pow2 ((a:ℝ)/4/2) := by
    rw [main];unfold pow2
    rw [Real.rpow_sub (by norm_num : 0<(2:ℝ)),←Nat.cast_add,Real.rpow_natCast]
  let l:=(Bound.pow z).castValue val1
  let s:=(Bound.pow (2*z)).castValue (show pow2 (((2*z:ℤ):ℝ)/128)=_ from calc
    _ = (pow2 ((z:ℝ)/128))^2 := by unfold pow2;rw [←Real.rpow_mul_natCast (by norm_num : 0≤(2:ℝ))];congr 1;push_cast;ring
    _ = _ := congrArg (·^2) val1)
  exact l.minimum (s.scale 100 99 (by decide))

def full {ρ : ℝ} (rho : Bound ρ) (a p t : ℕ) : Bound (completePrice p t ((a:ℝ)/4) ρ) := by
  let d:ℤ:=(p:ℤ)+t
  let x:=phase (128*d-64*p-16*a) ((2*((p:ℝ)+t)-p-(a:ℝ)/4)/2) (by dsimp [d];push_cast;ring)
  let y:=phase (128*d-64*t-12*a) ((8*((p:ℝ)+t)-4*t-3*((a:ℝ)/4))/8) (by dsimp [d];push_cast;ring)
  let z:=phase (128*d-20*a) ((8*((p:ℝ)+t)-5*((a:ℝ)/4))/8) (by dsimp [d];push_cast;ring)
  exact (((x.scale 255 100 (by decide)).sum (rho.sqrt.mul (y.scale 55 10 (by decide)))).sum
    (rho.sqrt.sqrt.mul (z.scale 2782 100 (by decide)))).castValue (by unfold completePrice fourth;ring)

def short {u v : ℝ} (up : Bound u) (dn : Bound v) (a p t j : ℕ) :
    Bound (√(truncatedPrice p t j ((a:ℝ)/4) u v)) := by
  let d:ℤ:=(p:ℤ)+t
  let x:=phase (128*d-64*j-16*a) ((2*((p:ℝ)+t)-j-(a:ℝ)/4)/2) (by dsimp [d];push_cast;ring)
  let y:=phase (128*d-64*t+32*j-32*p-12*a) ((8*((p:ℝ)+t)-4*t+2*j-2*p-3*((a:ℝ)/4))/8)
    (by dsimp [d];push_cast;ring)
  let z:=phase (128*d+32*p-32*j-20*a) ((8*((p:ℝ)+t)+2*p-2*j-5*((a:ℝ)/4))/8)
    (by dsimp [d];push_cast;ring)
  exact ((x.scale 255 100 (by decide)).hypot ((up.sqrt.mul y).scale 810 100 (by decide))
    ((dn.sqrt.mul z).scale 2620 100 (by decide))).castValue (by unfold truncatedPrice;congr 1;ring)

theorem short_eq {u v f m : ℝ} (f0 : 0≤f) (u0 : 0≤u) (v0 : 0≤v) :
    √(u*v)*(√f*√m)=√(f*u*v*m) := by
  rw [show f*u*v*m=(u*v)*(f*m) by ring,Real.sqrt_mul (mul_nonneg u0 v0),Real.sqrt_mul f0]

/-- A fixed-point upper bound for each of the five physical methods at
the actual quarter-height. The power exponents are integers on the 1/128 grid. -/
def readMethod {i r : ℕ} (pos : 0 < i) (a densityWord : ℕ) (m : Method i r) :
    Bound (m.bound ((a:ℝ)/4) (pow2 ((a:ℝ)/4/2)) (val densityWord)) := by
  let p:=population i pos
  let d:=Bound.literal densityWord
  cases m with
  | direct => exact (p.mul d).mul (directPowers a i r)
  | completeModulus =>
    exact (((p.mul d).sqrt).mul (full d a r i)).castValue (by unfold Method.bound;rw [mul_comm (primeFraction i)])
  | completePrime => exact (p.mul d).sqrt.mul (full p a i r)
  | truncateModulus x =>
    let j:=x.val+1
    let f:=length j r
    let s:=short (Bound.rat 4 15 (by decide)) (Bound.rat 4 3 (by decide)) a r i j
    exact ((p.mul d).sqrt.mul (f.sqrt.mul s)).castValue (short_eq f.nonneg p.nonneg d.nonneg)
  | truncatePrime x =>
    let j:=x.val+1
    let f:=length j i
    let s:=short (pUpper j (Nat.succ_pos _)) (pLower j (Nat.succ_pos _)) a i r j
    exact ((d.mul p).sqrt.mul (f.sqrt.mul s)).castValue (short_eq f.nonneg d.nonneg p.nonneg)

end
end LegendreP2.DyadicBlockMachine.PriceWords
