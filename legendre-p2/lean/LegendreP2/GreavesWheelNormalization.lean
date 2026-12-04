module

public import LegendreP2.GreavesWheelGeneral

@[expose] public section

namespace LegendreP2.Greaves.Wheel
open Finset
noncomputable section
set_option maxHeartbeats 600000

theorem reduce_center {W : ℕ} (wp : 0<W) (c : ℝ) :
    ∃ c' : ℝ, 0≤c' ∧ c'≤W ∧ ∀R a,mass W R a c=mass W R a c' := by
  let k:=⌊c/W⌋
  let t:=c-(k:ℝ)*W
  have p : 0<(W:ℝ) := by exact_mod_cast wp
  have l:=(le_div_iff₀ p).mp (Int.floor_le (c/W))
  have h:=(div_lt_iff₀ p).mp (Int.lt_floor_add_one (c/W))
  refine ⟨t,by dsimp [t,k];linarith,by dsimp [t,k];linarith,?_⟩
  intro R a
  exact (show mass W R a c=mass W R a (t+k*W) by congr 1;dsimp [t];ring).trans (center_period W R a t k)

def Blend (f : ℕ→ℝ) (j : ℕ) (t : ℝ) := (1-t)*f j+t*f (j+1)

def Phase (W : ℕ) (R : Finset ℤ) (l u : ℕ→ℝ) : Prop :=
  ∀a c : ℝ,0≤a→a≤W→0≤c→c≤W→
    let j:=⌊2*a⌋₊
    Blend l j (2*a-j)≤2*mass W R a c ∧ 2*mass W R a c≤Blend u j (2*a-j)

/-- Interpolating adjacent corners changes the squared radius by exactly
t(1-t). Only the upper residual pays the worst-case quarter. -/
theorem phase_residual {W : ℕ} (wp : 0<W) (R : Finset ℤ) {l u : ℕ→ℝ} (phase : Phase W R l u)
    {minus plus : ℝ}
    (nodes : ∀ j, j≤2*W+1 →
      -minus≤2*(W:ℝ)*l j-R.card*(j:ℝ)^2 ∧ 2*(W:ℝ)*u j-R.card*(j:ℝ)^2≤plus)
    {a : ℝ} (a0 : 0≤a) (aW : a≤W) (c : ℝ) :
    -4*minus≤16*((W:ℝ)*mass W R a c-R.card*a^2) ∧
      16*((W:ℝ)*mass W R a c-R.card*a^2)≤4*plus+R.card := by
  obtain ⟨v,v0,vW,e⟩:=reduce_center wp c
  rw [e R a]
  let j:=⌊2*a⌋₊
  let t:=2*a-j
  have hj : j≤2*W := Nat.floor_le_of_le (by push_cast;linarith)
  have t0 : 0≤t := sub_nonneg.mpr (Nat.floor_le (by linarith : 0≤2*a))
  have t1 : t≤1 := by dsimp [t,j];linarith [Nat.lt_floor_add_one (2*a)]
  have p:=phase a v a0 aW v0 vW
  change Blend l j t≤_ ∧ _≤Blend u j t at p
  obtain ⟨lb,ub⟩:=nodes j (by omega)
  obtain ⟨lc,uc⟩:=nodes (j+1) (by omega)
  push_cast at lc uc
  have mixLower:=add_le_add (mul_le_mul_of_nonneg_left lb (sub_nonneg.mpr t1))
    (mul_le_mul_of_nonneg_left lc t0)
  have mixUpper:=add_le_add (mul_le_mul_of_nonneg_left ub (sub_nonneg.mpr t1))
    (mul_le_mul_of_nonneg_left uc t0)
  have m0:=mul_le_mul_of_nonneg_left p.1 (by exact Nat.cast_nonneg W)
  have m1:=mul_le_mul_of_nonneg_left p.2 (by exact Nat.cast_nonneg W)
  have diff:=mul_nonneg (by exact Nat.cast_nonneg R.card : 0≤(R.card:ℝ)) (mul_nonneg t0 (sub_nonneg.mpr t1))
  have quarter:=mul_nonneg (by exact Nat.cast_nonneg R.card : 0≤(R.card:ℝ)) (sq_nonneg (2*t-1))
  have sq : 4*a^2=((j:ℝ)+t)^2 := by dsimp [t];ring
  unfold Blend at m0 m1
  constructor <;> nlinarith only [mixLower,mixUpper,m0,m1,diff,quarter,congrArg ((R.card:ℝ)*·) sq]

theorem residual_all {W : ℕ} (wp : 0<W) (R : Finset ℤ) {minus plus : ℝ}
    (localBounds : ∀a : ℝ,0≤a→a≤W→∀c : ℝ,
      -minus≤16*((W:ℝ)*mass W R a c-R.card*a^2) ∧ 16*((W:ℝ)*mass W R a c-R.card*a^2)≤plus)
    {a : ℝ} (a0 : 0≤a) (c : ℝ) :
    -minus≤16*((W:ℝ)*mass W R a c-R.card*a^2) ∧ 16*((W:ℝ)*mass W R a c-R.card*a^2)≤plus := by
  let j:=⌊a/W⌋₊
  let t:=a-(j:ℝ)*W
  have p : 0<(W:ℝ) := by exact_mod_cast wp
  have l:=(le_div_iff₀ p).mp (Nat.floor_le (div_nonneg a0 p.le))
  have h:=(div_lt_iff₀ p).mp (Nat.lt_floor_add_one (a/W))
  have t0 : 0≤t := by dsimp [t,j];linarith
  have tW : t≤W := by dsimp [t,j];linarith
  have four:=residual_period wp R t0 c j
  rw [show t+j*W=a by dsimp [t];ring] at four
  rw [four]
  exact localBounds t t0 tW c

end
end LegendreP2.Greaves.Wheel
