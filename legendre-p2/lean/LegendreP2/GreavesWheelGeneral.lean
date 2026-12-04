module

public import LegendreP2.GreavesWheelSix

@[expose] public section

namespace LegendreP2.Greaves.Wheel
open Finset
noncomputable section
set_option maxHeartbeats 550000

def threePeriods : Finset ℤ := {-1,0,1}
def tile (W : ℕ) (R : Finset ℤ) : Finset ℤ :=
  (R×ˢthreePeriods).image (fun p=>p.1+(p.2:ℤ)*W)
def cornersAt (P : Finset ℤ) (c a : ℕ) : ℤ :=
  ∑k∈P,max 0 ((a:ℤ)-|(c:ℤ)-2*k|)

private theorem finite_window {W : ℕ} (hW : 0<W) {a c : ℝ} (ha : a≤W) (c0 : 0≤c) (c1 : c≤W)
    {r : ℤ} (r0 : 0≤r) (r1 : r<(W:ℤ)) :
    latticeTent a W (r-c) = ∑j∈threePeriods,max 0 (a-|(j:ℝ)*W+(r-c)|) := by
  apply tsum_eq_sum
  intro k hk
  have rr : (0:ℝ)≤r := by exact_mod_cast r0
  have ru : (r:ℝ)≤W := by exact_mod_cast r1.le
  have wp : 0≤(W:ℝ) := Nat.cast_nonneg _
  simp only [threePeriods,mem_insert,mem_singleton,not_or] at hk
  rcases (show k≤ -2 ∨ 2≤k by omega) with h|h
  · have e : (k:ℝ)≤ -2 := by exact_mod_cast h
    have pr:=mul_le_mul_of_nonneg_right e wp
    exact max_eq_left (by linarith only [ha,c0,ru,pr,neg_le_abs ((k:ℝ)*W+(r-c))])
  · have e : (2:ℝ)≤k := by exact_mod_cast h
    have pr:=mul_le_mul_of_nonneg_right e wp
    exact max_eq_left (by linarith only [ha,c1,rr,pr,le_abs_self ((k:ℝ)*W+(r-c))])

private theorem node_twice (k : ℤ) (a c : ℝ) :
    tent k (2*c) (2*a)=2*max 0 (a-|(k:ℝ)-c|) := by
    rw [tent,show 2*c-2*(k:ℝ)=2*(c-k) by ring,abs_mul,abs_sub_comm c (k:ℝ),
      abs_of_pos (by norm_num : (0:ℝ)<2),←mul_sub,mul_max_of_nonneg _ _ (by norm_num),mul_zero]

theorem tile_raw {W : ℕ} (hW : 0<W) (R : Finset ℤ)
    (rangeR : ∀r∈R,0≤r ∧ r<(W:ℤ)) {a c : ℝ} (ha : a≤W) (c0 : 0≤c) (c1 : c≤W) :
    raw (tile W R) (2*c) (2*a)=2*mass W R a c := by
  classical
  have inj : ∀p∈R×ˢthreePeriods,∀q∈R×ˢthreePeriods,
      p.1+(p.2:ℤ)*W=q.1+q.2*W → p=q := by
    rintro ⟨r,i⟩ hp ⟨s,j⟩ hq e
    obtain ⟨ar,br⟩:=rangeR r (mem_product.mp hp).1
    obtain ⟨as',bs⟩:=rangeR s (mem_product.mp hq).1
    change r+i*(W:ℤ)=s+j*W at e
    have m:=congrArg (fun t : ℤ=>t%(W:ℤ)) e
    simp only [Int.add_mul_emod_self_right,Int.emod_eq_of_lt ar br,Int.emod_eq_of_lt as' bs] at m
    have eq : r=s := m
    subst s
    have z:=add_left_cancel e
    have nz : (W:ℤ)≠0 := by exact_mod_cast hW.ne'
    simpa using (mul_right_cancel₀ nz z : i=j)
  rw [raw,tile,Finset.sum_image inj,Finset.sum_product,mass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [finite_window hW ha c0 c1 (rangeR r hr).1 (rangeR r hr).2,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [node_twice]
  congr 3
  push_cast;ring

theorem cornersAt_eq (P : Finset ℤ) (c a : ℕ) : (cornersAt P c a:ℝ)=raw P c a := by
  simp [cornersAt,raw,tent]

/-- Half-unit knots suffice simultaneously for every real radius and centre.
The same reduction applies to periods 30, 210 and 2310. -/
theorem interpolated {W : ℕ} (hW : 0<W) (R : Finset ℤ)
    (rangeR : ∀r∈R,0≤r ∧ r<(W:ℤ)) (low high : ℕ→ℤ)
    (checked : ∀v<2*W+2,∀u<2*W+2,
      low v≤cornersAt (tile W R) u v ∧ cornersAt (tile W R) u v≤high v)
    {a c : ℝ} (a0 : 0≤a) (a1 : a≤W) (c0 : 0≤c) (c1 : c≤W) :
    let j:=⌊2*a⌋₊;let t:=2*a-j
    (1-t)*(low j:ℝ)+t*(low (j+1):ℝ)≤2*mass W R a c ∧
      2*mass W R a c≤(1-t)*(high j:ℝ)+t*(high (j+1):ℝ) := by
  let i:=⌊2*c⌋₊
  let j:=⌊2*a⌋₊
  let f:=2*c-i
  let t:=2*a-j
  have ii : i≤2*W := Nat.floor_le_of_le (by push_cast;linarith)
  have jj : j≤2*W := Nat.floor_le_of_le (by push_cast;linarith)
  have f0 : 0≤f:=sub_nonneg.mpr (Nat.floor_le (by linarith : 0≤2*c))
  have t0 : 0≤t:=sub_nonneg.mpr (Nat.floor_le (by linarith : 0≤2*a))
  have f1 : f≤1:=by have h:=Nat.lt_floor_add_one (2*c);dsimp [f,i];linarith
  have t1 : t≤1:=by have h:=Nat.lt_floor_add_one (2*a);dsimp [t,j];linarith
  have h:=raw_bounds (tile W R) (i:ℤ) (j:ℤ) (f:=f) (t:=t) f0 f1 t0 t1
    (l₀:=low j) (l₁:=low (j+1)) (h₀:=high j) (h₁:=high (j+1))
  push_cast at h
  have node (v u : ℕ) (hv : v<2*W+2) (hu : u<2*W+2) :
      (low v:ℝ)≤raw (tile W R) u v ∧ raw (tile W R) u v≤(high v:ℝ) := by
    rw [←cornersAt_eq];exact_mod_cast checked v hv u hu
  have row (k : ℕ) (hk : k<2*W+2) (c' : ℝ) (hc : c'=i ∨ c'=i+1) :
      (low k:ℝ)≤raw (tile W R) c' k ∧ raw (tile W R) c' k≤(high k:ℝ) := by
    rcases hc with rfl|rfl
    · exact node _ _ hk (by omega)
    · simpa using node k (i+1) hk (by omega)
  have ans:=h (row j (by omega)) (by simpa using row (j+1) (by omega))
  change _≤2*mass W R a c ∧ 2*mass W R a c≤_
  rw [←tile_raw hW R rangeR a1 c0 c1]
  convert ans using 3 <;> dsimp [f,t] <;> ring

end
end LegendreP2.Greaves.Wheel
