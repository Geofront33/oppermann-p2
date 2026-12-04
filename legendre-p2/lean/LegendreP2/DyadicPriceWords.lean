module

public import LegendreP2.DyadicMarkParameters
public import LegendreP2.Grid

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.PriceWords
open Real TentFourier
noncomputable section

def val (m : ℕ) : ℝ := (m:ℝ)/S
def times (m n : ℕ) := Elementary.up (m*n) S
def scaled (a m b : ℕ) := Elementary.up (a*m) b
def rational (a b : ℕ) := scaled a S b
def ceilRoot (m : ℕ) :=
  let r:=m.sqrt
  if r*r<m then r+1 else r
def root (m : ℕ) := ceilRoot (m*S)
def norm3 (a b c : ℕ) := ceilRoot (a^2+b^2+c^2)

theorem qp : 0<(S:ℝ) := by norm_num [S]
theorem zero_le_val (m : ℕ) : 0≤val m := div_nonneg (Nat.cast_nonneg _) qp.le

theorem val_add (a b : ℕ) : val (a+b)=val a+val b := by unfold val;push_cast;ring

theorem val_times (a b : ℕ) : val a*val b≤val (times a b) := by
  have h:=coeff_up (a*b) S (by decide)
  push_cast at h
  unfold val times;apply (le_div_iff₀ qp).mpr
  exact (by field_simp [qp.ne'] : (a:ℝ)/S*(b/S)*S=a*b/S).le.trans h

theorem val_scaled (a m : ℕ) {b : ℕ} (b0 : 0<b) :
    ((a:ℝ)/b)*val m≤ val (scaled a m b) := by
  have h:=coeff_up (a*m) b b0
  push_cast at h
  unfold val scaled;apply (le_div_iff₀ qp).mpr
  exact (by field_simp [qp.ne'] : (a:ℝ)/b*(m/S)*S=a*m/b).le.trans h

theorem val_rational (a : ℕ) {b : ℕ} (b0 : 0<b) : (a:ℝ)/b≤val (rational a b) := by
  simpa only [rational,val,div_self qp.ne',mul_one] using val_scaled a S b0

theorem ceilRoot_upper (m : ℕ) : m≤(ceilRoot m)^2 := by
  simp only [ceilRoot]
  split_ifs with h
  · exact (Nat.lt_succ_sqrt' m).le
  · simpa only [pow_two] using le_of_not_gt h

theorem val_root (m : ℕ) : √(val m)≤val (root m) := by
  have h : (m:ℝ)*S≤(root m:ℝ)^2 := by exact_mod_cast ceilRoot_upper (m*S)
  apply sqrt_le_iff.mpr
  refine ⟨zero_le_val _,?_⟩
  unfold val
  rw [div_pow];apply (div_le_div_iff₀ qp (pow_pos qp 2)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right h qp.le]

theorem val_norm3 (a b c : ℕ) : √((val a)^2+(val b)^2+(val c)^2)≤val (norm3 a b c) := by
  have h : (a:ℝ)^2+(b:ℝ)^2+(c:ℝ)^2≤(norm3 a b c:ℝ)^2 := by exact_mod_cast ceilRoot_upper (a^2+b^2+c^2)
  apply sqrt_le_iff.mpr
  refine ⟨zero_le_val _,?_⟩;unfold val;rw [div_pow,div_pow,div_pow,div_pow,←add_div,←add_div]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

theorem val_power (z : ℤ) : pow2 ((z:ℝ)/128)≤val (Grid.upper z) := by
  apply (le_div_iff₀ qp).mpr
  exact (mul_comm ..).le.trans (Grid.upper_bound z)

/-- Natural upper bounds are composed before the inputs are rounded.
The proof terms erase, leaving only the fixed-point word. -/
structure Bound (x : ℝ) where
  word : ℕ
  nonneg : 0≤x
  le : x≤val word

def Bound.rat (a b : ℕ) (b0 : 0<b) : Bound ((a:ℝ)/b) :=
  ⟨rational a b,by positivity,val_rational a b0⟩
def Bound.pow (e : ℤ) : Bound (pow2 ((e:ℝ)/128)) :=
  ⟨Grid.upper e,(Real.rpow_pos_of_pos (by norm_num) _).le,val_power e⟩
def Bound.sum {x y : ℝ} (a : Bound x) (b : Bound y) : Bound (x+y) :=
  ⟨a.word+b.word,add_nonneg a.nonneg b.nonneg,(add_le_add a.le b.le).trans_eq (val_add ..).symm⟩
def Bound.mul {x y : ℝ} (a : Bound x) (b : Bound y) : Bound (x*y) :=
  ⟨times a.word b.word,mul_nonneg a.nonneg b.nonneg,(mul_le_mul a.le b.le b.nonneg (zero_le_val _)).trans (val_times ..)⟩
def Bound.scale {x : ℝ} (a : Bound x) (m n : ℕ) (n0 : 0<n) : Bound (((m:ℝ)/n)*x) :=
  ⟨scaled m a.word n,by positivity [a.nonneg],(mul_le_mul_of_nonneg_left a.le (by positivity)).trans (val_scaled m a.word n0)⟩
def Bound.sqrt {x : ℝ} (a : Bound x) : Bound (Real.sqrt x) :=
  ⟨root a.word,Real.sqrt_nonneg _,(Real.sqrt_le_sqrt a.le).trans (val_root _)⟩
def Bound.minimum {x y : ℝ} (a : Bound x) (b : Bound y) : Bound (min x y) :=
  ⟨min a.word b.word,le_min a.nonneg b.nonneg,
   (min_le_min a.le b.le).trans_eq (by unfold val;rw [Nat.cast_min,min_div_div_right qp.le])⟩
def Bound.hypot {x y z : ℝ} (a : Bound x) (b : Bound y) (c : Bound z) : Bound (√(x^2+y^2+z^2)) :=
  ⟨norm3 a.word b.word c.word,Real.sqrt_nonneg _,(Real.sqrt_le_sqrt (add_le_add
    (add_le_add (pow_le_pow_left₀ a.nonneg a.le 2) (pow_le_pow_left₀ b.nonneg b.le 2))
    (pow_le_pow_left₀ c.nonneg c.le 2))).trans (val_norm3 ..)⟩

def Bound.castValue {x y : ℝ} (a : Bound x) (h : x=y) : Bound y :=
  ⟨a.word,h ▸ a.nonneg,h ▸ a.le⟩

def Bound.literal (w : ℕ) : Bound (val w) := ⟨w,zero_le_val w,le_rfl⟩


end
end LegendreP2.DyadicBlockMachine.PriceWords
