module

public import LegendreP2.GreavesWheelSix

@[expose] public section

namespace LegendreP2.Greaves.Wheel.Six
open Finset
noncomputable section

private theorem shape {a c : ℝ} (a0 : 0≤a) (a1 : a≤6) (c0 : 0≤c) (c1 : c≤6) :
    (a≤2 → 0≤mass 6 classes a c ∧ mass 6 classes a c≤a) ∧
    (2≤a → a≤4 → 2*a-4≤mass 6 classes a c ∧ mass 6 classes a c≤2*a-2) ∧
    (4≤a → 4*a-12≤mass 6 classes a c ∧ mass 6 classes a c≤3*a-6) := by
  have h := phase_bounds a0 a1 c0 c1
  dsimp only at h
  generalize eq : ⌊2*a⌋₊=j at h
  have jl : (j:ℝ)≤2*a := eq ▸ Nat.floor_le (by linarith)
  have ju : 2*a<(j:ℝ)+1 := eq ▸ Nat.lt_floor_add_one _
  have jh : j≤12 := by rw [←eq];exact Nat.floor_le_of_le (by norm_num;linarith)
  interval_cases j <;> norm_num [lower,upper] at h jl ju <;>
    exact ⟨fun h₂ => ⟨by linarith,by linarith⟩,
      fun h₂ h₄ => ⟨by linarith,by linarith⟩,fun h₄ => ⟨by linarith,by linarith⟩⟩

private theorem phase_residual {a c : ℝ} (a0 : 0≤a) (a1 : a≤6) (c0 : 0≤c) (c1 : c≤6) :
    -4≤3*mass 6 classes a c-a^2 ∧ 3*mass 6 classes a c-a^2≤3 := by
  obtain ⟨low,mid,high⟩ := shape a0 a1 c0 c1
  by_cases h : a≤2
  · obtain ⟨l,u⟩ := low h
    constructor
    · nlinarith only [l,sq_nonneg (2-a),mul_self_le_mul_self a0 h]
    · nlinarith only [u,sq_nonneg (a-3/2)]
  by_cases h' : a≤4
  · obtain ⟨l,u⟩ := mid (by linarith) h'
    constructor
    · nlinarith only [l,mul_nonneg (show 0≤a-2 by linarith) (sub_nonneg.mpr h')]
    · nlinarith only [u,sq_nonneg (a-3)]
  obtain ⟨l,u⟩ := high (by linarith)
  constructor
  · nlinarith only [l,mul_nonneg (show 0≤a-4 by linarith) (sub_nonneg.mpr a1),show 4≤a by linarith]
  · nlinarith only [u,sq_nonneg (a-9/2)]

private theorem center_reduction (c a : ℝ) : ∃ c' : ℝ, 0≤c' ∧ c'≤6 ∧ mass 6 classes a c=mass 6 classes a c' := by
  let i := ⌊c/6⌋
  let c' := c-(i:ℝ)*6
  have l := Int.floor_le (c/6)
  have u := Int.lt_floor_add_one (c/6)
  refine ⟨c',by dsimp [c',i];linarith,by dsimp [c',i];linarith,?_⟩
  convert center_period 6 classes a c' i using 2; dsimp [c'];ring

/-- The exact uniform discrepancy of the two residue classes. The lower and
upper constants follow from the three quadratic pieces on one period. -/
theorem residual {a : ℝ} (a0 : 0≤a) (c : ℝ) :
    -4≤3*mass 6 classes a c-a^2 ∧ 3*mass 6 classes a c-a^2≤3 := by
  obtain ⟨c',c0,c1,eq⟩ := center_reduction c a
  rw [eq]
  let j := ⌊a/6⌋₊
  let r := a-j*6
  have jlo := Nat.floor_le (show 0≤a/6 by positivity)
  have jhi := Nat.lt_floor_add_one (a/6)
  have r0 : 0≤r := by dsimp [r,j];linarith
  have r1 : r≤6 := by dsimp [r,j];linarith
  have e := residual_period (W:=6) (by decide) classes r0 c' j
  norm_num [classes,show r+j*6=a by dsimp [r];ring] at e
  have bound := phase_residual r0 r1 c0 c1
  norm_num [classes] at bound ⊢
  constructor <;> linarith only [e,bound.1,bound.2]

/-- The physical normalized upper mass for a small radius, and a constant cap
for all larger radii. -/
theorem translate_bounds {a : ℝ} (a0 : 0≤a) (c : ℝ) :
    0≤mass 6 classes a c ∧ (a≤2 → mass 6 classes a c≤a) ∧
    (2≤a → 2*mass 6 classes a c≤a^2) := by
  obtain ⟨c',c0,c1,eq⟩ := center_reduction c a
  rw [eq]
  have nn : 0≤mass 6 classes a c' := by
    apply sum_nonneg;intro r _;exact tsum_nonneg (fun _=>le_max_left _ _)
  refine ⟨nn,fun small=>(shape a0 (by linarith) c0 c1).1 small |>.2,?_⟩
  intro large
  by_cases h : a≤4
  · have bound := (shape a0 (by linarith) c0 c1).2.1 large h
    nlinarith only [bound.2,sq_nonneg (a-2)]
  have bound := (residual a0 c').2
  nlinarith only [bound,show 6≤a^2 by nlinarith [sq_nonneg (a-2)]]

end
end LegendreP2.Greaves.Wheel.Six
