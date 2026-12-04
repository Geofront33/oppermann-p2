module

public import LegendreP2.NestedModel
public import LegendreP2.MertensProduct

@[expose] public section

namespace LegendreP2.NestedQuadrature
open Finset NestedModel
noncomputable section

def width (k : ℕ) : ℚ := if k<1024 then (tau-u)/1024 else (v-tau)/1024
def left (k : ℕ) : ℚ := (if k<1024 then u else tau)+(k%1024:ℕ)*width k
def right (k : ℕ) := left k + width k
def R (x : ℝ) := (min (G:ℝ) (2*(beta:ℝ)-x)-x)/(u:ℝ)
def qWeight (x : ℝ) := (1-(b:ℝ)*x)*(1+max 0 (R x-3)^2/4)/R x
def wWeight (x : ℝ) := (1-(b:ℝ)*x)* min 1 (3/R x)*Real.exp (-max 0 (R x-2))/min 1 (R x)

private theorem coords : ∀ k : Fin 2048, u ≤ left k ∧ left k ≤ right k ∧
    right k ≤ v ∧ (right k ≤ tau ∨ tau ≤ left k) := by decide +kernel

private theorem cast_r (t : ℚ) : (r t:ℝ) = R t := by simp [r,R]

private theorem r_antitone : Antitone R := by
  intro a c h
  apply div_le_div_of_nonneg_right _ (by norm_num [u])
  apply sub_le_sub _ h
  exact min_le_min le_rfl (sub_le_sub_left h _)

private theorem ratio_down {c B i t : ℝ} (hit : i ≤ t) (ht : t < c) (hm : 1 ≤ B*c) :
    (1-B*t)/(c-t) ≤ (1-B*i)/(c-i) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hit) (sub_nonneg.mpr hm)]

private theorem shape {i j t : ℝ} (_hi : (u:ℝ) ≤ i) (hl : i ≤ t) (hr : t ≤ j)
    (hv : j ≤ (v:ℝ)) (side : j ≤ (tau:ℝ) ∨ (tau:ℝ) ≤ i) :
    0 < R j ∧ 0 ≤ 1-(b:ℝ)*t ∧
      (1-(b:ℝ)*t)/R t ≤ (1-(b:ℝ)*i)/R i := by
  have hvb : (v:ℝ)<(beta:ℝ) := by norm_num [v,beta,b]
  have hvg : (v:ℝ)<(G:ℝ) := by norm_num [v,G,b]
  have hup : 0 < (u:ℝ) := by norm_num [u]
  have hbp : (0:ℝ) ≤ b := by norm_num [b]
  have bv : (b:ℝ)*v=1 := by norm_num [b,v]
  have nn : 0 ≤ 1-(b:ℝ)*t :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (hr.trans hv) hbp).trans_eq bv)
  refine ⟨div_pos (sub_pos.mpr (lt_min (hv.trans_lt hvg) (by linarith))) hup, nn,?_⟩
  have et : (tau:ℝ) = 2*(beta:ℝ) - (G:ℝ) := by simp [tau]
  rcases side with side | side
  · have T : (G:ℝ) ≤ 2*(beta:ℝ)-t := by linarith
    have I : (G:ℝ) ≤ 2*(beta:ℝ)-i := by linarith
    have h := ratio_down (c:=(G:ℝ)) (B:=(b:ℝ)) hl (hr.trans_lt (hv.trans_lt hvg)) (by norm_num [G,b])
    simp only [R,min_eq_left T,min_eq_left I,div_div_eq_mul_div]
    calc
      _ = ((1-(b:ℝ)*t)/(G-t)) * (u:ℝ) := by ring
      _ ≤ ((1-(b:ℝ)*i)/(G-i)) * (u:ℝ) := mul_le_mul_of_nonneg_right h hup.le
      _ = _ := by ring
  · have T : 2*(beta:ℝ)-t ≤ (G:ℝ) := by linarith
    have I : 2*(beta:ℝ)-i ≤ (G:ℝ) := by linarith
    have h := ratio_down (c:=(beta:ℝ)) (B:=(b:ℝ)) hl (hr.trans_lt (hv.trans_lt hvb)) (by norm_num [beta,b])
    simp only [R,min_eq_right T,min_eq_right I,div_div_eq_mul_div]
    have hi' : (beta:ℝ)-i ≠ 0 := (sub_pos.mpr (hl.trans_lt (hr.trans_lt (hv.trans_lt hvb)))).ne'
    have ht' : (beta:ℝ)-t ≠ 0 := (sub_pos.mpr (hr.trans_lt (hv.trans_lt hvb))).ne'
    rw [show 2*(beta:ℝ)-t-t=2*(beta-t) by ring, show 2*(beta:ℝ)-i-i=2*(beta-i) by ring]
    calc
      _ = ((1-(b:ℝ)*t)/(beta-t)) * ((u:ℝ)/2) := by rw [div_mul_eq_div_div]; ring
      _ ≤ ((1-(b:ℝ)*i)/(beta-i)) * ((u:ℝ)/2) := mul_le_mul_of_nonneg_right h (div_nonneg hup.le (by norm_num))
      _ = _ := by rw [div_mul_eq_div_div]; ring

/-- The two functions are enclosed on a whole cell, including both endpoints.
    In the damped function the exponential is bounded at the right endpoint. -/
private theorem weights {k : ℕ} (hk : k < 2048) {t : ℝ}
    (hl : (left k:ℝ) ≤ t) (hr : t ≤ (right k:ℝ)) :
    qWeight t ≤ qWeight (left k) ∧
    wWeight t ≤ (1-(b:ℝ)*left k)*min 1 (3/R (right k))*(damping (r (right k)):ℝ)/min 1 (R (right k)) := by
  obtain ⟨h₀,_,h₂,h₃⟩ := coords ⟨k,hk⟩
  have side : (right k:ℝ) ≤ tau ∨ (tau:ℝ) ≤ left k := by exact_mod_cast h₃
  obtain ⟨rp,nn,ratio⟩ := shape (by exact_mod_cast h₀) hl hr (by exact_mod_cast h₂) side
  have r1 := r_antitone hr
  have r2 := r_antitone hl
  have rd := rp.trans_le r1
  have N : 0 ≤ 1-(b:ℝ)*left k := nn.trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_left hl (by norm_num [b])) _)
  constructor
  · have hpow := pow_le_pow_left₀ (le_max_left (0:ℝ) _) (max_le_max_left 0 (sub_le_sub_right r2 3)) 2
    have factor : 1+max 0 (R t-3)^2/4 ≤ 1+max 0 (R (left k)-3)^2/4 := by linarith only [hpow]
    calc
      _ = ((1-(b:ℝ)*t)/R t)*(1+max 0 (R t-3)^2/4) := by unfold qWeight;ring
      _ ≤ _ := mul_le_mul ratio factor (by positivity) (div_nonneg N (rd.trans_le r2).le)
      _ = _ := by unfold qWeight;ring
  · have e : Real.exp (-max 0 (R t-2)) ≤ (damping (r (right k)):ℝ) := by
      apply le_trans (Real.exp_le_exp.mpr (neg_le_neg (max_le_max_left 0 (sub_le_sub_right r1 2))))
      simpa only [cast_r] using damping_upper (r (right k))
    have bot := min_le_min (le_refl (1:ℝ)) r1
    have botpos := lt_min (by norm_num : (0:ℝ)<1) rp
    have numerator := mul_le_mul (mul_le_mul (sub_le_sub_left (mul_le_mul_of_nonneg_left hl
      (by norm_num [b])) _) (min_le_min (le_refl (1:ℝ)) (div_le_div_of_nonneg_left
      (by norm_num : (0:ℝ)≤3) rp r1)) (le_min (by norm_num) (by positivity)) N) e
      (Real.exp_pos _).le (mul_nonneg N (le_min (by norm_num) (by positivity)))
    unfold wWeight
    exact div_le_div_of_nonneg_right numerator (botpos.trans_le bot).le |>.trans
      (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg N (le_min (by norm_num) (by positivity)))
        ((Real.exp_pos _).le.trans e)) botpos bot)

private def maxW (k : ℕ) : ℝ :=
  (1-(b:ℝ)*left k)*min 1 (3/R (right k))*(damping (r (right k)):ℝ)/min 1 (R (right k))
private def mass (k : ℕ) : ℝ := (width k:ℝ)/(left k)+5/(((left k:ℝ)*8900)^3)

private theorem real_terms (k : ℕ) :
    ((terms k).1:ℝ) = mass k*qWeight (left k) ∧ ((terms k).2:ℝ) = mass k*maxW k := by
  have he : terms k =
      let i := left k
      let j := right k
      let m := width k/i + 5/(i*8900)^3
      (m*(1-b*i)*(1+max 0 (r i-3)^2/4)/r i,
       m*(1-b*i)*min 1 (3/r j)*damping (r j)/min 1 (r j)) := by
    by_cases h : k<1024 <;> simp [terms,left,right,width,h]
  rw [he]
  dsimp only
  simp only [mass,qWeight,maxW,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,
    Rat.cast_ofNat,Rat.cast_add,Rat.cast_pow,Rat.cast_min,Rat.cast_max,Rat.cast_zero,cast_r]
  constructor <;> ring

private theorem bin {C L : ℝ} (hd : Cutpoints.Dusart56 C) (hL : 8900 ≤ L)
    {k : ℕ} (hk : k < 2048) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ Real.exp ((left k:ℝ)*L) ≤ p ∧ (p:ℝ) ≤ Real.exp ((right k:ℝ)*L)) :
    (∑ p ∈ P,(p:ℝ)⁻¹*qWeight (Real.log p/L)) ≤ ((terms k).1:ℝ) ∧
    (∑ p ∈ P,(p:ℝ)⁻¹*wWeight (Real.log p/L)) ≤ ((terms k).2:ℝ) := by
  obtain ⟨hu,hj,hv,side⟩ := coords ⟨k,hk⟩
  have iu : (u:ℝ) ≤ left k := by exact_mod_cast hu
  have ij : (left k:ℝ) ≤ right k := by exact_mod_cast hj
  have ip : 0 < (left k:ℝ) := (by norm_num [u] : (0:ℝ)<u).trans_le iu
  have lp : 0 < L := by linarith
  have il := mul_le_mul iu hL (by norm_num : (0:ℝ)≤8900) ip.le
  have m := MertensProduct.prime_bin hd P lp ip ij (by norm_num [u] at il; linarith) hp
  have fp := mul_le_mul_of_nonneg_left hL ip.le
  have small := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤5)
    (pow_pos (mul_pos ip (by norm_num : (0:ℝ)<8900)) 3) (pow_le_pow_left₀ (by positivity) fp 3)
  have mb : (∑ p ∈ P,(p:ℝ)⁻¹) ≤ mass k := by
    apply m.trans
    dsimp [mass,right]
    push_cast
    simpa only [add_sub_cancel_left] using add_le_add (le_refl ((width k:ℝ)/(left k))) small
  have point (p : ℕ) (h : p∈P) := by
    have pos : (0:ℝ)<p := by exact_mod_cast (hp p h).1.pos
    exact weights hk ((le_div_iff₀ lp).mpr ((Real.le_log_iff_exp_le pos).mpr (hp p h).2.1))
      ((div_le_iff₀ lp).mpr ((Real.log_le_iff_le_exp pos).mpr (hp p h).2.2))
  obtain ⟨rp,nn,_⟩ := shape iu (le_refl _) ij (by exact_mod_cast hv) (by exact_mod_cast side)
  have Ri := rp.trans_le (r_antitone ij)
  have qpos : 0 ≤ qWeight (left k) := by unfold qWeight; positivity
  have dpos := (Real.exp_pos _).le.trans (damping_upper (r (right k)))
  have wpos : 0 ≤ maxW k := by
    dsimp [maxW]
    exact div_nonneg (mul_nonneg (mul_nonneg nn (le_min (by norm_num) (by positivity))) dpos)
      (le_min (by norm_num) rp.le)
  rw [(real_terms k).1,(real_terms k).2]
  constructor
  · calc
      _ ≤ ∑ p ∈ P,(p:ℝ)⁻¹*qWeight (left k) := Finset.sum_le_sum (fun p h =>
        mul_le_mul_of_nonneg_left (point p h).1 (by positivity))
      _ = _ := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right mb qpos
  · calc
      _ ≤ ∑ p ∈ P,(p:ℝ)⁻¹*maxW k := Finset.sum_le_sum (fun p h =>
        mul_le_mul_of_nonneg_left (point p h).2 (by positivity))
      _ = _ := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right mb wpos

/-- Both 1024-cell meshes bound the actual marked-prime sums at their real weights. -/
theorem prime_sums {C L : ℝ} (hd : Cutpoints.Dusart56 C) (hL : 8900 ≤ L) (P : ℕ → Finset ℕ)
    (hp : ∀ k < 2048, ∀ p ∈ P k, p.Prime ∧ Real.exp ((left k:ℝ)*L) ≤ p ∧
      (p:ℝ) ≤ Real.exp ((right k:ℝ)*L)) :
    (∑ k ∈ range 2048, ∑ p ∈ P k,(p:ℝ)⁻¹*qWeight (Real.log p/L)) < 0.246150 ∧
    (∑ k ∈ range 2048, ∑ p ∈ P k,(p:ℝ)⁻¹*wWeight (Real.log p/L)) < 0.316605 := by
  have f (k : ℕ) (hk : k∈range 2048) := bin hd hL (mem_range.mp hk) (P k) (hp k (mem_range.mp hk))
  constructor
  · apply (sum_le_sum (fun k hk => (f k hk).1)).trans_lt
    rw [← Rat.cast_sum]
    exact (Rat.cast_lt.mpr model_sums.1).trans_le (by norm_num : ((0.246150:ℚ):ℝ) ≤ 0.246150)
  · apply (sum_le_sum (fun k hk => (f k hk).2)).trans_lt
    rw [← Rat.cast_sum]
    exact (Rat.cast_lt.mpr model_sums.2).trans_le (by norm_num : ((0.316605:ℚ):ℝ) ≤ 0.316605)

private theorem next_cell : ∀ k : Fin 2047, right k = left ((k:ℕ)+1) := by decide +kernel

private theorem covers {t : ℝ} (hu : (u:ℝ) ≤ t) (hv : t ≤ (v:ℝ)) :
    ∃ k : ℕ, k < 2048 ∧ (left k:ℝ) ≤ t ∧ t ≤ (right k:ℝ) := by
  have cover_to (n : ℕ) (hn : n<2048) (endpt : t ≤ (right n:ℝ)) :
      ∃ k : ℕ, k≤n ∧ (left k:ℝ) ≤ t ∧ t ≤ (right k:ℝ) := by
    induction n with
    | zero => exact ⟨0, le_rfl, by simpa [left] using hu, endpt⟩
    | succ n ih =>
      by_cases h : t ≤ (right n:ℝ)
      · obtain ⟨k,hkn,hs⟩ := ih (by omega) h
        exact ⟨k, by omega, hs⟩
      · have e := next_cell ⟨n,by omega⟩
        exact ⟨n+1,le_rfl,by simpa only [←e] using (le_of_not_ge h),endpt⟩
  have e : right 2047=v := by decide +kernel
  obtain ⟨k,hk,rest⟩ := cover_to 2047 (by decide) (by simpa only [e] using hv)
  exact ⟨k,by omega,rest⟩

/-- On the entire marked-prime interval, each prime is allocated to one cell,
including the common boundary of the two meshes. -/
theorem full_prime_sums {C L : ℝ} (hd : Cutpoints.Dusart56 C) (hL : 8900 ≤ L) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ Real.exp ((u:ℝ)*L) ≤ p ∧ (p:ℝ) ≤ Real.exp ((v:ℝ)*L)) :
    (∑ p ∈ P,(p:ℝ)⁻¹*qWeight (Real.log p/L)) < 0.246150 ∧
    (∑ p ∈ P,(p:ℝ)⁻¹*wWeight (Real.log p/L)) < 0.316605 := by
  classical
  have lp : 0<L := by linarith
  have cell (p : ℕ) (h : p∈P) : ∃ k : ℕ, k<2048 ∧ Real.exp ((left k:ℝ)*L) ≤ p ∧
      (p:ℝ) ≤ Real.exp ((right k:ℝ)*L) := by
    have pos : (0:ℝ)<p := by exact_mod_cast (hp p h).1.pos
    obtain ⟨k,bnd,lo,hi⟩ := covers ((le_div_iff₀ lp).mpr ((Real.le_log_iff_exp_le pos).mpr (hp p h).2.1))
      ((div_le_iff₀ lp).mpr ((Real.log_le_iff_le_exp pos).mpr (hp p h).2.2))
    exact ⟨k,bnd,(Real.le_log_iff_exp_le pos).mp ((le_div_iff₀ lp).mp lo),
      (Real.log_le_iff_le_exp pos).mp ((div_le_iff₀ lp).mp hi)⟩
  let assign (p : ℕ) := if h : p∈P then (cell p h).choose else 0
  have spec (p : ℕ) (h : p∈P) : assign p<2048 ∧ Real.exp ((left (assign p):ℝ)*L) ≤ p ∧
      (p:ℝ) ≤ Real.exp ((right (assign p):ℝ)*L) := by
    simpa only [assign,dif_pos h] using (cell p h).choose_spec
  have h := prime_sums hd hL (fun k => P.filter (fun p => assign p=k)) (by
    intro k _ p h
    obtain ⟨hm,rfl⟩ := mem_filter.mp h
    exact ⟨(hp p hm).1,(spec p hm).2⟩)
  have maps : ∀ p ∈ P, assign p ∈ range 2048 := fun p h => mem_range.mpr (spec p h).1
  simpa only [Finset.sum_fiberwise_of_maps_to maps] using h

end
end LegendreP2.NestedQuadrature
