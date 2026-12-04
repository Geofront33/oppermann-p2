module

public import LegendreP2.GreavesWheelMass

@[expose] public section

namespace LegendreP2.Greaves.Wheel.Six
open Finset
noncomputable section

def points : Finset ℤ := {-5,-1,1,5,7,11}
def classes : Finset ℤ := {1,5}
def window : Finset ℤ := {-1,0,1}

private theorem short {a c : ℝ} (_alo : 0≤a) (ahi : a≤6) (clo : 0≤c) (chi : c≤6)
    {r : ℤ} (rlo : 1≤r) (rhi : r≤5) :
    latticeTent a 6 (r-c) = ∑j∈window,max 0 (a-|(j:ℝ)*6+(r-c)|) := by
  apply tsum_eq_sum
  intro k hk
  have rr : (1:ℝ)≤r := by exact_mod_cast rlo
  have ru : (r:ℝ)≤5 := by exact_mod_cast rhi
  simp only [window,mem_insert,mem_singleton,not_or] at hk
  rcases (show k≤ -2 ∨ 2≤k by omega) with h|h
  · have e : (k:ℝ)≤ -2 := by exact_mod_cast h
    exact max_eq_left (by linarith [neg_le_abs ((k:ℝ)*6+(r-c))])
  · have e : (2:ℝ)≤k := by exact_mod_cast h
    exact max_eq_left (by linarith [le_abs_self ((k:ℝ)*6+(r-c))])

private theorem tent_twice (k : ℤ) (a c : ℝ) :
    tent k (2*c) (2*a)=2*max 0 (a-|(k:ℝ)-c|) := by
  rw [tent,show 2*c-2*(k:ℝ)=2*(c-k) by ring,abs_mul,abs_sub_comm c (k:ℝ),
    abs_of_pos (by norm_num : (0:ℝ)<2),←mul_sub,mul_max_of_nonneg _ _ (by norm_num),mul_zero]

theorem raw_eq {a c : ℝ} (a0 : 0≤a) (a1 : a≤6) (c0 : 0≤c) (c1 : c≤6) :
    raw points (2*c) (2*a)=2*mass 6 classes a c := by
  unfold raw mass
  have h1 := short a0 a1 c0 c1 (r:=1) (by decide) (by decide)
  have h5 := short a0 a1 c0 c1 (r:=5) (by decide) (by decide)
  norm_num [window] at h1 h5
  norm_num [points,classes,tent_twice]
  rw [h1,h5]
  ring_nf

def value (c a : ℕ) : ℤ := ∑ k∈points,max 0 ((a:ℤ)-|(c:ℤ)-2*k|)

private theorem value_eq (c a : ℕ) : (value c a:ℝ)=raw points c a := by
  simp [value,raw,tent]

def lower : List ℤ := [0,0,0,0,0,2,4,6,8,12,16,20,24,28]
def upper : List ℤ := [0,1,2,3,4,6,8,10,12,15,18,21,24,29]

/-- All 196 integral corner evaluations, in doubled units. -/
theorem corners : (List.range 14).all (fun b => (List.range 14).all (fun c =>
    decide (lower[b]!≤value c b ∧ value c b≤upper[b]!))) := by decide +kernel

private theorem corner_bounds {c a : ℕ} (hc : c<14) (ha : a<14) :
    (lower[a]!:ℝ)≤raw points c a ∧ raw points c a≤(upper[a]!:ℝ) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp corners _ (List.mem_range.mpr ha)) _ (List.mem_range.mpr hc)
  rw [decide_eq_true_eq] at h
  rw [←value_eq]
  exact_mod_cast h

/-- Bounds the full translated wheel at any radius up through one period.
The two affine functions have width knots spaced 1/2 apart. -/
theorem phase_bounds {a c : ℝ} (a0 : 0≤a) (a1 : a≤6) (c0 : 0≤c) (c1 : c≤6) :
    let j := ⌊2*a⌋₊
    let t := 2*a-j
    (1-t)*(lower[j]!:ℝ)+t*(lower[j+1]!:ℝ) ≤ 2*mass 6 classes a c ∧
      2*mass 6 classes a c ≤ (1-t)*(upper[j]!:ℝ)+t*(upper[j+1]!:ℝ) := by
  let i := ⌊2*c⌋₊
  let j := ⌊2*a⌋₊
  let f := 2*c-i
  let t := 2*a-j
  have ii : i≤12 := Nat.floor_le_of_le (by dsimp [i];linarith)
  have jj : j≤12 := Nat.floor_le_of_le (by dsimp [j];linarith)
  have f0 : 0≤f := sub_nonneg.mpr (Nat.floor_le (by linarith : 0≤2*c))
  have t0 : 0≤t := sub_nonneg.mpr (Nat.floor_le (by linarith : 0≤2*a))
  have f1 : f≤1 := by have h := Nat.lt_floor_add_one (2*c);dsimp [f,i];linarith
  have t1 : t≤1 := by have h := Nat.lt_floor_add_one (2*a);dsimp [t,j];linarith
  have h := raw_bounds points (i:ℤ) (j:ℤ) (f:=f) (t:=t) f0 f1 t0 t1
    (l₀:=lower[j]!) (l₁:=lower[j+1]!) (h₀:=upper[j]!) (h₁:=upper[j+1]!)
  push_cast at h
  have row (k : ℕ) (hk : k<14) (c' : ℝ) (hc : c'=i ∨ c'=i+1) :
      (lower[k]!:ℝ)≤raw points c' k ∧ raw points c' k≤(upper[k]!:ℝ) := by
    rcases hc with rfl|rfl
    · exact corner_bounds (by omega) hk
    · simpa using corner_bounds (c:=i+1) (by omega) hk
  have ans := h (row j (by omega)) (by simpa using row (j+1) (by omega))
  change _≤2*mass 6 classes a c ∧ 2*mass 6 classes a c≤_
  rw [←raw_eq a0 a1 c0 c1]
  convert ans using 3 <;> dsimp [f,t] <;> ring

end
end LegendreP2.Greaves.Wheel.Six
