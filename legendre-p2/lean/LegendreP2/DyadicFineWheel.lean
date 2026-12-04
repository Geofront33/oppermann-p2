module

public import LegendreP2.DyadicFineUpdate
public import LegendreP2.GreavesWheelSeed

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.Fine
open Finset BlockSieve
open Greaves.Wheel (mass residues)
noncomputable section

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

private theorem outside_window {n : ℕ} {m : ℤ}
    (h : ¬ ((n:ℤ)^2 < m ∧ m < ((n:ℤ)+1)^2)) : WindowMass.rawTent n m = 0 := by
  unfold WindowMass.rawTent
  apply max_eq_left
  by_cases hl : (n:ℤ)^2 < m
  · have hr : ((n:ℤ)+1)^2 ≤ m := le_of_not_gt (fun h' => h ⟨hl,h'⟩)
    have hr' : ((n:ℝ)+1)^2 ≤ (m:ℝ) := by exact_mod_cast hr
    linarith [le_abs_self ((m:ℝ)-((n:ℝ)^2+n))]
  · have hl' : (m:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast le_of_not_gt hl
    linarith [neg_le_abs ((m:ℝ)-((n:ℝ)^2+n))]

private theorem class_sum (n : ℕ) {d W r : ℕ} (hd : 0<d) (hr : r<W) :
    (∑m∈WindowMass.interval n,if d∣m ∧ m/d%W=r then WindowMass.weight n m else 0)=
      latticeTent (n:ℝ) ((W:ℝ)*d) ((r:ℝ)*d-((n:ℝ)^2+n))/(n:ℝ) := by
  classical
  let f : ℤ→ℝ := fun m=>if m∈Set.range (point d W r) then WindowMass.rawTent n m else 0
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
    have t := outside_window (n:=n) (m:=k) (fun u=>by nlinarith only [h,u.1,sq_nonneg (n:ℤ)])
    exact hp (by simp [f,t])
  have total : latticeTent (n:ℝ) ((W:ℝ)*d) ((r:ℝ)*d-((n:ℝ)^2+n))=
      ∑m∈WindowMass.interval n, f m := calc
    _ = ∑' j : ℤ,f (point d W r j) := by
      apply tsum_congr; intro j
      have h : point d W r j∈Set.range (point d W r) := ⟨j,rfl⟩
      rw [show f (point d W r j)=_ from if_pos h]
      simp only [WindowMass.rawTent,point,Int.cast_mul,Int.cast_add,Int.cast_natCast]
      congr 3; ring
    _ = ∑' j : ℤ,f j := inj.tsum_eq supp
    _ = ∑' j : ℕ,f j := (Nat.cast_injective (R:=ℤ) |>.tsum_eq sp).symm
    _ = _ := by
      apply tsum_eq_sum
      intro m hm
      have t := outside_window (n:=n) (m:=m) (fun ⟨a,b⟩ =>
        hm (mem_Ioo.mpr ⟨by exact_mod_cast a,by exact_mod_cast b⟩))
      simp [f,t]
  rw [total,Finset.sum_div]
  apply sum_congr rfl
  intro m _
  by_cases ok : d∣m ∧ m/d%W=r
  · rw [if_pos ok,show f (m:ℤ)=WindowMass.rawTent n m from if_pos ((in_class hd hr).mpr ok)];rfl
  · rw [if_neg ok,show f (m:ℤ)=0 from if_neg ((in_class hd hr).not.mpr ok)];simp

private theorem scale_tent {d : ℝ} (hd : 0<d) (a W c : ℝ) :
    latticeTent (a*d) (W*d) (c*d)=d*latticeTent a W c := by
  unfold latticeTent
  rw [←tsum_mul_left]
  apply tsum_congr
  intro k
  rw [show (k:ℝ)*(W*d)+c*d=(k*W+c)*d by ring,abs_mul,abs_of_pos hd,
    show a*d-|(k:ℝ)*W+c| *d=(a-|(k:ℝ)*W+c|)*d by ring,mul_comm d (max _ _),max_mul_of_nonneg _ _ hd.le,zero_mul]


/-- The second-volume triangle has integral center and radius. The small
prime exclusions act on the cofactor, including when d shares wheel primes. -/
theorem wheel_mass (n : ℕ) {d W : ℕ} (hn : 0<n) (hd : 0<d) (hw : 0<W) (P : Finset ℕ)
    (divides : ∀p∈P,p∣W) :
    T n d P=mass W ((residues W P).image (fun r : ℕ=>(r:ℤ))) ((n:ℝ)/d) (((n:ℝ)^2+n)/d) / ((n:ℝ)/d)^2 := by
  classical
  let R:=residues W P
  have dt : (d:ℝ)≠0 := Nat.cast_ne_zero.mpr hd.ne'
  have nt : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  have split : raw n d P=∑r∈R, ∑m∈WindowMass.interval n, if d∣m ∧ m/d%W=r then WindowMass.weight n m else 0 := by
    rw [Finset.sum_comm,raw]
    apply sum_congr rfl; intro m _
    have rough : m/d%W ∈ R ↔ Rough P (m/d) := by
      unfold R residues Rough
      simp only [mem_filter,mem_range,Nat.mod_lt _ hw,true_and]
      exact forall_congr' (fun p=>forall_congr' (fun hp=>not_congr (Nat.dvd_mod_iff (divides p hp))))
    by_cases hit : d∣m
    · simp only [Survives,hit,true_and,Finset.sum_ite_eq]
      by_cases e : m/d%W∈R
      · simp [e,rough.mp e]
      · simp [e,rough.not.mp e]
    · simp [Survives,hit]
  rw [T,split,mass,Finset.sum_image (Set.injOn_of_injective Nat.cast_injective)]
  have vals (r : ℕ) (hr : r∈R) :
      (∑m∈WindowMass.interval n,if d∣m ∧ m/d%W=r then WindowMass.weight n m else 0)=
         (d:ℝ)/n*latticeTent ((n:ℝ)/d) W ((r:ℝ)-((n:ℝ)^2+n)/d) := by
    rw [class_sum n hd (mem_range.mp (mem_filter.mp hr).1)]
    have id:=scale_tent (d:=(d:ℝ)) (Nat.cast_pos.mpr hd) ((n:ℝ)/d) (W:ℝ) ((r:ℝ)-((n:ℝ)^2+n)/d)
    rw [div_mul_cancel₀ _ dt,sub_mul,div_mul_cancel₀ _ dt] at id
    rw [id];ring
  rw [sum_congr rfl vals,←Finset.mul_sum]
  simp only [Int.cast_natCast]
  field_simp; rfl

theorem six_mass {n d : ℕ} (hn : 0<n) (hd : 0<d) :
    T n d {2,3} = mass 6 Greaves.Wheel.Six.classes ((n:ℝ)/d) (((n:ℝ)^2+n)/d) / ((n:ℝ)/d)^2 := by
  have r : (residues 6 ({2,3}:Finset ℕ)).image (fun p:ℕ=>(p:ℤ))=Greaves.Wheel.Six.classes := by decide +kernel
  rw [←r]
  exact wheel_mass n hn hd (by decide) _ (by decide +kernel)

end
end LegendreP2.DyadicBlockMachine.Fine
