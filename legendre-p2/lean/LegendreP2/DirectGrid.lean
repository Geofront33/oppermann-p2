module

public import LegendreP2.DirectGridBounds
public import LegendreP2.NestedLayerContraction

@[expose] public section

namespace LegendreP2.DirectGrid
open Real NestedLayers NestedBJS
noncomputable section

private theorem exponential_lower {j : ℕ} (hj : j ≤ 22*grid) :
    (expLow j:ℝ)/unit ≤ exp (-point j) := by
  induction j with
  | zero => rw [exp_zero]; norm_num [unit,point]
  | succ j ih =>
    have prev := ih (by omega)
    have step : (64:ℝ)*expLow (j+1) ≤ 63*expLow j := by exact_mod_cast exp_step j (by omega)
    have localExp : (63/64:ℝ) ≤ exp (-(1/64:ℝ)) := by linarith only [Real.add_one_le_exp (-(1/64:ℝ))]
    have shift : exp (-point (j+1))=exp (-point j)*exp (-(1/64:ℝ)) := by rw [←exp_add,point_succ]; congr 1; ring
    rw [shift]
    have cmp := mul_le_mul prev localExp (by norm_num) (exp_pos _).le
    norm_num [unit] at cmp ⊢
    linarith only [cmp,step]

private theorem damping_lower {i : ℕ} {s : ℝ} (hs : 1 ≤ s) (ht : s ≤ point (i+1)) (hi : i<22*grid) :
    (192/(max (3*grid) (i+1) : ℕ):ℝ)*((expLow (i+1-2*grid):ℝ)/unit) ≤ exp 2*h7 s := by
  have sp : 0<s := by linarith
  have mx : 3*grid ≤ max (3*grid) (i+1) := le_max_left .. 
  have mr : (192:ℝ) ≤ (max (3*grid) (i+1):ℕ) := by exact_mod_cast mx
  have mp : (0:ℝ)<(max (3*grid) (i+1):ℕ) := by linarith
  have limit : s*64 ≤ (max (3*grid) (i+1):ℕ) := by
    have r : (i+1:ℕ) ≤ max (3*grid) (i+1) := le_max_right .. 
    have real : ((i+1:ℕ):ℝ) ≤ (max (3*grid) (i+1):ℕ) := by exact_mod_cast r
    dsimp [point] at ht; linarith only [ht,real]
  have left : (192/(max (3*grid) (i+1) : ℕ):ℝ) ≤ min 1 (3/s) := by
    apply le_min
    · exact (div_le_one mp).mpr mr
    · apply (div_le_div_iff₀ mp sp).mpr; linarith only [limit]
  have jlim : i+1-2*grid ≤ 22*grid := by omega
  have boundary : max 0 (s-2) ≤ point (i+1-2*grid) := by
    apply max_le (div_nonneg (Nat.cast_nonneg _) (by norm_num))
    by_cases big : 2*grid ≤ i+1
    · dsimp only [point] at ht ⊢; rw [Nat.cast_sub big]; norm_num [grid]; push_cast at ht; linarith only [ht]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge big)]
      have small : ((i+1:ℕ):ℝ) ≤ 128 := by exact_mod_cast (show i+1 ≤ 128 by unfold grid at big; omega)
      dsimp [point] at ht ⊢; linarith only [ht,small]
  rw [damping_eq_h7 hs,damping]
  exact mul_le_mul left ((exponential_lower jlim).trans (Real.exp_le_exp.mpr (neg_le_neg boundary)))
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_min zero_le_one (div_nonneg (by norm_num) sp.le))

private theorem scale_bound {v c d m b : ℝ} (hm : 0<m) (hb : 0<b)
    (h : (10:ℝ)^8*v*m ≤ 2*c*192*d) :
    v/b ≤ 2*(c/10^8)*((192/m)*(d/b)) := by
  field_simp; linarith only [h]

private theorem within_table {n : ℕ} (hn : 1 ≤ n) (ht : n ≤ 20) : UniformBound n (coeff n : ℝ) := by
  intro s hs
  have sp := (one_le_start _).trans hs
  have non : 0 ≤ 2*exp 2*(coeff n:ℝ)*h7 s := by
    have cp : (0:ℝ) ≤ (coeff n:ℝ) := by exact_mod_cast coeff_nonneg n
    have hp := (h7_pos s).le
    positivity
  by_cases beyond : (n:ℝ)+2 ≤ s
  · rw [zero_right n beyond]; exact non
  let i := ⌊s*64⌋₊
  have low {a : ℕ} : point a ≤ s → a ≤ i := by
    intro h
    apply Nat.le_floor
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<64)).mp h
  have il := low (show point (firstCell n) ≤ s by rwa [point_first])
  have i_le : point i ≤ s := (div_le_iff₀ (by norm_num)).mpr (Nat.floor_le (by linarith only [sp] : 0 ≤ s*64))
  have i_sup : s ≤ point (i+1) := by
    have r := Nat.lt_floor_add_one (s*64)
    unfold point; push_cast; exact (le_div_iff₀ (by norm_num)).mpr r.le
  have itop : i<cap n := by
    by_contra! bad
    exact beyond ((point_cap n) ▸ ((point_mono bad).trans i_le))
  have number := (numeric hn ht itop).2.2
  have icap : i<22*grid := by apply lt_of_lt_of_le itop; exact Nat.mul_le_mul_right _ (by omega)
  have damp := damping_lower sp i_sup icap
  have bu : fn n s ≤ (height n i:ℝ)/unit :=
    ((antitone n) (Set.mem_Ici.mpr ((point_first n) ▸ point_mono il)) (Set.mem_Ici.mpr hs) i_le).trans (at_grid hn ht i il itop)
  have co : (coeff n:ℝ)=(coeffNum n:ℝ)/10^8 := by simp [coeff,ht]
  have cp : (0:ℝ) ≤ (coeff n:ℝ) := by exact_mod_cast coeff_nonneg n
  have mxpos : (0:ℝ)<(max (3*grid) (i+1):ℕ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0<3*grid) (le_max_left ..))
  have real : (10:ℝ)^8 * height n i * (max (3*grid) (i+1):ℕ) ≤ 2*(coeffNum n:ℝ)*(3*grid)*expLow (i+1-2*grid) := by exact_mod_cast number
  have proportion : (height n i:ℝ)/unit ≤ 2*(coeff n:ℝ)*((192/(max (3*grid) (i+1):ℕ):ℝ)*((expLow (i+1-2*grid):ℝ)/unit)) := by
    rw [co]
    exact scale_bound mxpos (by norm_num [unit]) (by simpa only [show 3*(grid:ℝ)=192 by norm_num [grid]] using real)
  have compare := mul_le_mul_of_nonneg_left damp (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) cp)
  linarith only [bu,proportion,compare]

/-- A certificate for the entire continuous graph of every component. The first
twenty layers use a mesh of 1/64. The later layers follow by contraction. -/
theorem uniform {n : ℕ} (hn : 1 ≤ n) : UniformBound n (coeff n:ℝ) := by
  by_cases finite : n ≤ 20
  · exact within_table hn finite
  · have start := within_table (n:=20) (by decide) le_rfl
    have c := NestedLayers.iterate (by decide : 1 ≤ 20) (by exact_mod_cast coeff_nonneg 20) start (n-20)
    rw [show 20+(n-20)=n by omega] at c
    have eqn : (coeff n:ℝ)=(0.9607:ℝ)^(n-20)*(coeff 20:ℝ) := by
      simp only [coeff,if_neg finite,if_pos (le_refl 20)]; push_cast; ring
    rwa [eqn]

end
end LegendreP2.DirectGrid
