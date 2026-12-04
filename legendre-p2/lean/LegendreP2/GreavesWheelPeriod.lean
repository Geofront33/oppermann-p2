module

public import LegendreP2.GreavesWheelMesh

@[expose] public section

namespace LegendreP2.Greaves.Wheel
open Finset
noncomputable section

private def side (v d : ℝ) (j : ℕ) := max 0 (v-(j:ℝ)*d)

private theorem summable_side {d : ℝ} (hd : 0<d) (v : ℝ) : Summable (side v d) := by
  apply summable_of_ne_finset_zero (s:=range (⌈v/d⌉₊+1))
  intro j hj
  have n : ⌈v/d⌉₊≤j := by simp only [mem_range] at hj; omega
  have b : v/d≤(j:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast n)
  exact max_eq_left (sub_nonpos.mpr ((div_le_iff₀ hd).mp b))

private theorem side_step {d v : ℝ} (hd : 0<d) (h : 0≤v+d) :
    (∑' j,side (v+d) d j)=(v+d)+∑'j,side v d j := by
  rw [(summable_side hd (v+d)).tsum_eq_zero_add]
  simp only [side,Nat.cast_zero,zero_mul,sub_zero,max_eq_right h,Nat.cast_add_one]
  congr 1
  apply tsum_congr
  intro j
  congr 1
  ring

private theorem split_tent {d b : ℝ} (hd : 0<d) (hb : 0≤b) (hb' : b≤d) (a : ℝ) :
    latticeTent a d b=(∑' j, side (a-b) d j)+∑' j,side (a-(d-b)) d j := by
  let f := fun i : ℤ => max 0 (a-|(i:ℝ)*d+b|)
  have pos : HasSum (fun j : ℕ=>f j) (∑'j,side (a-b) d j) := by
    convert (summable_side hd (a-b)).hasSum using 1
    funext j
    simp [f,side,abs_of_nonneg (by positivity : 0≤(j:ℝ)*d+b)]
    ring_nf
  have neg : HasSum (fun j : ℕ=>f (-(j+1))) (∑'j,side (a-(d-b)) d j) := by
    convert (summable_side hd (a-(d-b))).hasSum using 1
    funext j
    have hn : -((j:ℝ)+1)*d+b≤0 := by nlinarith only [hb',mul_nonneg (Nat.cast_nonneg j) hd.le]
    dsimp [f,side];push_cast
    rw [abs_of_nonpos hn];congr 1;ring
  exact (pos.of_nat_of_neg_add_one neg).tsum_eq

theorem lattice_shift (a d b : ℝ) (i : ℤ) : latticeTent a d (b+(i:ℝ)*d)=latticeTent a d b := by
  let f := fun k : ℤ => max 0 (a-|(k:ℝ)*d+b|)
  calc
    _ = ∑' k:ℤ,f ((Equiv.addRight i) k) := by
      apply tsum_congr; intro k; dsimp [f];push_cast;congr 3;ring
    _ = _ := (Equiv.addRight i).tsum_eq f

/-- Adding a complete period changes the linear triangle sum by 2a+d,
uniformly in the translation and for every nonnegative starting radius. -/
theorem lattice_period {a d : ℝ} (ha : 0≤a) (hd : 0<d) (c : ℝ) :
    latticeTent (a+d) d c = latticeTent a d c+2*a+d := by
  let i := ⌊c/d⌋
  let b := c-(i:ℝ)*d
  have hn : 0≤b := sub_nonneg.mpr ((le_div_iff₀ hd).mp (Int.floor_le _))
  have hu : b≤d := by
    have h := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (c/d))
    dsimp [b,i];linarith
  rw [show c=b+(i:ℝ)*d by dsimp [b];ring,lattice_shift,lattice_shift,
      split_tent hd hn hu,split_tent hd hn hu]
  rw [show a+d-b=(a-b)+d by ring,show a+d-(d-b)=(a-(d-b))+d by ring,
      side_step hd (by linarith : 0≤(a-b)+d),side_step hd (by linarith : 0≤(a-(d-b))+d)]
  ring

def mass (W : ℕ) (R : Finset ℤ) (a c : ℝ) := ∑r∈R,latticeTent a W ((r:ℝ)-c)

theorem mass_period {W : ℕ} (hW : 0<W) (R : Finset ℤ) {a : ℝ} (ha : 0≤a) (c : ℝ) :
    mass W R (a+W) c = mass W R a c+(R.card:ℝ)*(2*a+W) := by
  simp only [mass,lattice_period ha (by exact_mod_cast hW : 0<(W:ℝ))]
  simp [Finset.sum_add_distrib,nsmul_eq_mul]; ring

/-- Subtracting the mean removes exactly the full periods in the radius. -/
theorem residual_period {W : ℕ} (hW : 0<W) (R : Finset ℤ) {a : ℝ} (ha : 0≤a) (c : ℝ) (j : ℕ) :
    (W:ℝ)*mass W R (a+j*W) c-R.card*(a+j*W)^2=(W:ℝ)*mass W R a c-R.card*a^2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show a+(j+1:ℕ)*(W:ℝ)=(a+j*W)+W by push_cast;ring,
      mass_period hW R (add_nonneg ha (by positivity))]
    linarith only [ih]

/-- The other variable is periodic without a correction. -/
theorem center_period (W : ℕ) (R : Finset ℤ) (a c : ℝ) (j : ℤ) :
    mass W R a (c+j*W)=mass W R a c := by
  unfold mass
  apply sum_congr rfl
  intro r _
  rw [show (r:ℝ)-(c+j*W)=(r-c)+((-j:ℤ):ℝ)*W by push_cast;ring,lattice_shift]

end
end LegendreP2.Greaves.Wheel
