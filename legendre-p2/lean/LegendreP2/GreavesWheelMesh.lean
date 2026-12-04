module

public import LegendreP2.Audit

@[expose] public section

namespace LegendreP2.Greaves.Wheel
open Finset

/-- The corner weights of a half-integral rectangle. The parity selects its
diagonal: the positive-part kinks of every translated tent lie on that diagonal. -/
def cross (k : ℤ) (f t : ℝ) := if k%2=0 then min f t else max 0 (f+t-1)
def mix (f t u x y z w : ℝ) := (1-f-t+u)*x+(f-u)*y+(t-u)*z+u*w
def tent (k : ℤ) (c a : ℝ) := max 0 (a-|c-2*(k:ℝ)|)
def raw (points : Finset ℤ) (c a : ℝ) := ∑k∈points, tent k c a

private theorem up {q : ℤ} {f t : ℝ} (f0 : 0≤f) (f1 : f≤1) (t0 : 0≤t) (t1 : t≤1) :
    max 0 ((q:ℝ)+f+t)=mix f t (cross q f t) (max 0 q) (max 0 ((q:ℝ)+1))
      (max 0 ((q:ℝ)+1)) (max 0 ((q:ℝ)+2)) := by
  by_cases h : 0≤q
  · have h' : 0≤(q:ℝ) := by exact_mod_cast h
    simp only [mix,max_eq_right h',max_eq_right (by linarith : (0:ℝ)≤q+1),
      max_eq_right (by linarith : (0:ℝ)≤q+2),max_eq_right (by linarith : 0≤(q:ℝ)+f+t)]
    ring
  by_cases h' : q≤ -2
  · have h'' : (q:ℝ)≤ -2 := by exact_mod_cast h'
    simp [mix,max_eq_left (by linarith : (q:ℝ)≤0),max_eq_left (by linarith : (q:ℝ)+1≤0),
      max_eq_left (by linarith : (q:ℝ)+2≤0),max_eq_left (by linarith : (q:ℝ)+f+t≤0)]
  have hq : q= -1 := by omega
  subst q
  norm_num [mix,cross,show (-1:ℝ)+f+t=f+t-1 by ring]

private theorem down {q : ℤ} {f t : ℝ} (f0 : 0≤f) (f1 : f≤1) (t0 : 0≤t) (t1 : t≤1) :
    max 0 ((q:ℝ)-f+t)=mix f t (cross q f t) (max 0 q) (max 0 ((q:ℝ)-1))
      (max 0 ((q:ℝ)+1)) (max 0 q) := by
  by_cases h : 1≤q
  · have h' : 1≤(q:ℝ) := by exact_mod_cast h
    simp only [mix,max_eq_right (by linarith : (0:ℝ)≤q),max_eq_right (by linarith : (0:ℝ)≤q-1),
      max_eq_right (by linarith : (0:ℝ)≤q+1),max_eq_right (by linarith : 0≤(q:ℝ)-f+t)]
    ring
  by_cases h' : q≤ -1
  · have h'' : (q:ℝ)≤ -1 := by exact_mod_cast h'
    simp [mix,max_eq_left (by linarith : (q:ℝ)≤0),max_eq_left (by linarith : (q:ℝ)-1≤0),
      max_eq_left (by linarith : (q:ℝ)+1≤0),max_eq_left (by linarith : (q:ℝ)-f+t≤0)]
  have hq : q=0 := by omega
  subst q
  by_cases hf : f≤t
  · simp [mix,cross,min_eq_left hf,max_eq_right (by linarith : 0≤ -f+t)]; ring
  · simp [mix,cross,min_eq_right (le_of_not_ge hf),max_eq_left (by linarith : -f+t≤0)]

private theorem tent_cell (k a b : ℤ) {f t : ℝ} (f0 : 0≤f) (f1 : f≤1) (t0 : 0≤t) (t1 : t≤1) :
    tent k (a+f) (b+t) = mix f t (cross (a+b) f t)
      (tent k a b) (tent k (a+1) b) (tent k a (b+1)) (tent k (a+1) (b+1)) := by
  by_cases ha : 2*k≤a
  · have e : 2*(k:ℝ)≤a := by exact_mod_cast ha
    let q := b-a+2*k
    have qr : (q:ℝ)=b-a+2*(k:ℝ) := by simp [q]
    have p : cross q f t=cross (a+b) f t := by
      unfold cross; rw [show q%2=(a+b)%2 by dsimp [q]; omega]
    have w := down (q:=q) f0 f1 t0 t1
    rw [p,qr] at w
    unfold tent
    rw [abs_of_nonneg (by linarith : 0≤(a:ℝ)+f-2*k),abs_of_nonneg (by linarith : (0:ℝ)≤a-2*k),
      abs_of_nonneg (by linarith : (0:ℝ)≤a+1-2*k)]
    convert w using 2 <;> ring_nf
  · have e : (a:ℝ)+1≤2*k := by exact_mod_cast (by omega : a+1≤2*k)
    let q := b+a-2*k
    have qr : (q:ℝ)=b+a-2*(k:ℝ) := by simp [q]
    have p : cross q f t=cross (a+b) f t := by
      unfold cross; rw [show q%2=(a+b)%2 by dsimp [q]; omega]
    have w := up (q:=q) f0 f1 t0 t1
    rw [p,qr] at w
    unfold tent
    rw [abs_of_nonpos (by linarith : (a:ℝ)+f-2*k≤0),abs_of_nonpos (by linarith : (a:ℝ)-2*k≤0),
      abs_of_nonpos (by linarith : (a:ℝ)+1-2*k≤0)]
    convert w using 2 <;> ring_nf

theorem raw_cell (P : Finset ℤ) (a b : ℤ) {f t : ℝ} (f0 : 0≤f) (f1 : f≤1) (t0 : 0≤t) (t1 : t≤1) :
    raw P (a+f) (b+t) = mix f t (cross (a+b) f t)
      (raw P a b) (raw P (a+1) b) (raw P a (b+1)) (raw P (a+1) (b+1)) := by
  simp only [raw,tent_cell _ a b f0 f1 t0 t1,mix,Finset.mul_sum,Finset.sum_add_distrib]

/-- Bounds checked only at half-integer widths and half-integer centres give
the two secants at every real translation and intermediate width. -/
theorem raw_bounds (P : Finset ℤ) (a b : ℤ) {f t l₀ l₁ h₀ h₁ : ℝ}
    (f0 : 0≤f) (f1 : f≤1) (t0 : 0≤t) (t1 : t≤1)
    (z₀ : ∀ c : ℝ, c=(a:ℝ) ∨ c=(a:ℝ)+1 → l₀≤raw P c b ∧ raw P c b≤h₀)
    (z₁ : ∀ c : ℝ, c=(a:ℝ) ∨ c=(a:ℝ)+1 → l₁≤raw P c (b+1) ∧ raw P c (b+1)≤h₁) :
    (1-t)*l₀+t*l₁ ≤ raw P (a+f) (b+t) ∧ raw P (a+f) (b+t) ≤ (1-t)*h₀+t*h₁ := by
  classical
  let u := cross (a+b) f t
  have coef : 0≤1-f-t+u ∧ 0≤f-u ∧ 0≤t-u ∧ 0≤u := by
    dsimp [u,cross]; split_ifs <;> simp only [min_def,max_def] <;> split_ifs <;> repeat' apply And.intro
    all_goals linarith
  obtain ⟨c₀,c₁,c₂,c₃⟩ := coef
  have x := z₀ a (by simp)
  have y := z₀ ((a:ℝ)+1) (Or.inr rfl)
  have z := z₁ a (by simp)
  have w := z₁ ((a:ℝ)+1) (Or.inr rfl)
  rw [raw_cell P a b f0 f1 t0 t1]
  change _≤mix f t u _ _ _ _ ∧ mix f t u _ _ _ _≤_
  unfold mix
  constructor
  · linarith only [mul_le_mul_of_nonneg_left x.1 c₀,mul_le_mul_of_nonneg_left y.1 c₁,
      mul_le_mul_of_nonneg_left z.1 c₂,mul_le_mul_of_nonneg_left w.1 c₃]
  · linarith only [mul_le_mul_of_nonneg_left x.2 c₀,mul_le_mul_of_nonneg_left y.2 c₁,
      mul_le_mul_of_nonneg_left z.2 c₂,mul_le_mul_of_nonneg_left w.2 c₃]

end LegendreP2.Greaves.Wheel
