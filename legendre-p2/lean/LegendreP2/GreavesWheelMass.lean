module

public import LegendreP2.GreavesWheelPeriod
public import LegendreP2.FiniteSieve

@[expose] public section

namespace LegendreP2.Greaves.Wheel
open Finset FiniteTriangle
noncomputable section

def residues (W : ℕ) (P : Finset ℕ) := (range W).filter (fun r=>∀p∈P,¬p∣r)

private def point (d W r : ℕ) (j : ℤ) : ℤ := (j*W+r)*d

private theorem in_class {d W r m : ℕ} (hd : 0<d) (hr : r<W) :
    (m:ℤ)∈Set.range (point d W r) ↔ d∣m ∧ m/d%W=r := by
  have hw : 0<W := by omega
  constructor
  · rintro ⟨j, e⟩
    have hj : 0≤j := by
      by_contra! h
      have hj' : j≤ -1 := by omega
      have t := mul_le_mul_of_nonneg_right hj' (Int.natCast_nonneg W)
      have s : j*W+r<0 := by
        have rh : (r:ℤ)<W := by exact_mod_cast hr
        linarith
      have v := mul_neg_of_neg_of_pos s (by exact_mod_cast hd : 0<(d:ℤ))
      change (j*W+r)*d=(m:ℤ) at e; omega
    lift j to ℕ using hj
    change ((j:ℤ)*W+r)*d=(m:ℤ) at e
    have eq : (j*W+r)*d=m := by exact_mod_cast e
    subst m
    simp [Nat.mul_div_cancel _ hd,Nat.add_mod,Nat.mod_eq_of_lt hr]
  · intro ⟨dvm,eq⟩
    refine ⟨(m/d/W:ℕ),?_⟩
    have t := Nat.mod_add_div (m/d) W
    rw [eq] at t
    have t' : ((m/d/W)*W+r)*d=m := by
      rw [show m/d/W*W+r=m/d by simpa [Nat.add_comm,Nat.mul_comm] using t]
      exact Nat.div_mul_cancel dvm
    unfold point
    exact_mod_cast t'

private theorem outside_window {n : ℕ} {k : ℤ}
    (h : ¬((n:ℤ)^2<k ∧ k<((n:ℤ)+1)^2)) : FiniteTriangle.tent n k=0 := by
  unfold FiniteTriangle.tent
  apply max_eq_left
  by_cases low : (n:ℤ)^2<k
  · have e : ((n:ℝ)+1)^2≤(k:ℝ) := by exact_mod_cast (not_lt.mp (fun x=> h ⟨low,x⟩))
    have s := le_abs_self ((k:ℝ)-center n)
    unfold center radius H at *; linarith
  · have e : (k:ℝ)≤(n:ℝ)^2 := by exact_mod_cast (not_lt.mp low)
    have s := neg_le_abs ((k:ℝ)-center n)
    unfold center radius H at *; linarith

private theorem class_sum (n : ℕ) {d W r : ℕ} (hd : 0<d) (hr : r<W) :
    (∑m∈WindowMass.interval n,if d∣m ∧ m/d%W=r then g n m else 0)=
      2*latticeTent (radius n) ((W:ℝ)*d) ((r:ℝ)*d-center n)/radius n := by
  classical
  let f : ℤ→ℝ := fun m=>if m∈Set.range (point d W r) then FiniteTriangle.tent n m else 0
  have hw : 0<(W:ℤ) := by exact_mod_cast (by omega : 0<W)
  have dz : 0<(d:ℤ) := by exact_mod_cast hd
  have inj : Function.Injective (point d W r) := by
    intro i j h
    unfold point at h
    exact mul_right_cancel₀ hw.ne' (add_right_cancel (mul_right_cancel₀ dz.ne' h))
  have supp : Function.support f ⊆ Set.range (point d W r) := by
    intro m hp; by_contra! e; exact hp (if_neg e)
  have sp : Function.support f ⊆ Set.range (fun m : ℕ => (m:ℤ)) := by
    intro k hp
    refine ⟨k.toNat,Int.toNat_of_nonneg ?_⟩
    by_contra! h
    have t := outside_window (n:=n) (k:=k) (fun u=>by nlinarith only [h,u.1,sq_nonneg (n:ℤ)])
    exact hp (by simp [f,t])
  have total : latticeTent (radius n) ((W:ℝ)*d) ((r:ℝ)*d-center n)=
      ∑m∈WindowMass.interval n, f m := calc
    _ = ∑' j : ℤ,f (point d W r j) := by
      apply tsum_congr; intro j
      have h : point d W r j∈Set.range (point d W r) := ⟨j,rfl⟩
      rw [show f (point d W r j)=_ from if_pos h]
      simp only [FiniteTriangle.tent,point,Int.cast_mul,Int.cast_add,Int.cast_natCast]
      congr 3; ring
    _ = ∑' j : ℤ,f j := inj.tsum_eq supp
    _ = ∑' j : ℕ,f j := (Nat.cast_injective (R:=ℤ) |>.tsum_eq sp).symm
    _ = _ := by
      apply tsum_eq_sum
      intro m hm
      have t := outside_window (n:=n) (k:=m) (fun ⟨a,b⟩ =>
        hm (mem_Ioo.mpr ⟨by exact_mod_cast a,by exact_mod_cast b⟩))
      simp [f,t]
  rw [total,Finset.mul_sum,Finset.sum_div]
  apply sum_congr rfl
  intro m _
  by_cases ok : d∣m ∧ m/d%W=r
  · rw [if_pos ok,show f (m:ℤ)=FiniteTriangle.tent n m from if_pos ((in_class hd hr).mpr ok)];rfl
  · rw [if_neg ok,show f (m:ℤ)=0 from if_neg ((in_class hd hr).not.mpr ok)];simp

private theorem scale_tent {d : ℝ} (hd : 0<d) (a W c : ℝ) :
    latticeTent (a*d) (W*d) (c*d)=d*latticeTent a W c := by
  unfold latticeTent
  rw [←tsum_mul_left]
  apply tsum_congr
  intro k
  rw [show (k:ℝ)*(W*d)+c*d=(k*W+c)*d by ring,abs_mul,abs_of_pos hd,
    show a*d-|(k:ℝ)*W+c| *d=(a-|(k:ℝ)*W+c|)*d by ring,mul_comm d (max _ _),max_mul_of_nonneg _ _ hd.le,zero_mul]

/-- The normalized physical hard mass is exactly the translated, period-W
triangle divided by its squared radius. No bound on interval counts is assumed. -/
theorem actual_mass (n : ℕ) {d W : ℕ} (hd : 0<d) (hw : 0<W) (P : Finset ℕ)
    (divides : ∀p∈P,p∣W) (pr : ∀p∈P,p.Prime) (cop : ∀p∈P,d.Coprime p) :
    FiniteSieve.mass n d P =
      mass W ((residues W P).image (fun r : ℕ=>(r:ℤ))) (radius n/d) (center n/d)/(radius n/d)^2 := by
  classical
  let R := residues W P
  have dt : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  have split : JointMass.multiples n d (FiniteSieve.oldWeight n P) =
      ∑r∈R, ∑m∈WindowMass.interval n, if d∣m ∧ m/d%W=r then g n m else 0 := by
    rw [sum_comm,JointMass.multiples]
    apply sum_congr rfl
    intro m _
    by_cases hit : d∣m
    · obtain ⟨j,rfl⟩ := hit
      have rem : (d*j)/d=j := Nat.mul_div_cancel_left j hd
      have rr : j%W∈R ↔ BlockSieve.Rough P (d*j) := by
        simp only [R,residues,mem_filter,mem_range,Nat.mod_lt j hw,true_and,BlockSieve.Rough]
        constructor
        · intro h p hp div
          have ndiv : ¬p∣d := by
            intro dp
            have k := (Nat.coprime_iff_gcd_eq_one.mp (cop p hp))
            rw [Nat.gcd_eq_right dp] at k
            exact (pr p hp).ne_one k
          exact h p hp ((Nat.dvd_mod_iff (divides p hp)).mpr (((pr p hp).dvd_mul.mp div).resolve_left ndiv))
        · intro h p hp div
          exact h p hp (dvd_mul_of_dvd_right ((Nat.dvd_mod_iff (divides p hp)).mp div) _)
      simp only [dvd_mul_right,if_true,rem,true_and,FiniteSieve.oldWeight]
      rw [←rr]
      by_cases mem : j%W∈R
      · simp [mem]
      · simp [mem]
    · simp [hit]
  rw [FiniteSieve.mass,split,mass,Finset.sum_image (by exact Set.injOn_of_injective Nat.cast_injective)]
  have vals (r : ℕ) (hr : r∈R) :
      (∑m∈WindowMass.interval n, if d∣m ∧ m/d%W=r then g n m else 0)=
      2*d/radius n*latticeTent (radius n/d) W ((r:ℝ)-center n/d) := by
    have rh : r<W := mem_range.mp (mem_filter.mp hr).1
    rw [class_sum n hd rh]
    have s := scale_tent (d:=(d:ℝ)) (by exact_mod_cast hd) (radius n/d) (W:ℝ) ((r:ℝ)-center n/d)
    rw [div_mul_cancel₀ _ dt,sub_mul,div_mul_cancel₀ _ dt] at s
    rw [s];ring
  rw [sum_congr rfl vals,←mul_sum]
  simp only [Int.cast_natCast]
  rw [show H n=2*radius n by unfold radius;ring]
  field_simp [(radius_pos n).ne',dt]
  rfl

end
end LegendreP2.Greaves.Wheel
