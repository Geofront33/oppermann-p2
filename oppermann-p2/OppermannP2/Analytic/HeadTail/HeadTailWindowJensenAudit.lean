import OppermannP2.Analytic.HeadTail.HeadTailJensenAudit

/-! An area-capped rectangle only pays the product of a clipped short
sum and an averaged long-axis square root. -/
namespace OppermannP2.HeadTailDiagonal

open Finset Real
open PrefixCrossedMomentsAudit (dyad G)
open private dyad_pos dyad_add dyad_inv G_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit

noncomputable section

private theorem majorize_clip {t c lam h r : ℝ} (tp : 0 < t) (cp : 0 < c) (lp : 0 < lam)
    (radius : lam*dyad (h/2) ≤ r) (i j : ℕ) :
    clip t c r (i,j) ≤ shortWeight t (h/2-log (c/lam)/log 2-i) j := by
  let z := log (c/lam)/log 2
  have rp := (mul_pos lp (dyad_pos (h/2))).trans_le radius
  have logp : 0 < log (2:ℝ) := log_pos (by norm_num)
  have wz : dyad z=c/lam := by
    unfold z dyad
    rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
      show log (2:ℝ)*(log (c/lam)/log 2)=log (c/lam) by field_simp [logp.ne'],
      exp_log (div_pos cp lp)]
  have qe : c*dyad ((i:ℝ)+j)/r ≤ dyad ((j:ℝ)-(h/2-z-i)) := by
    calc
      _ ≤ c*dyad ((i:ℝ)+j)/(lam*dyad (h/2)) :=
        div_le_div_of_nonneg_left (mul_nonneg cp.le (dyad_pos _).le) (mul_pos lp (dyad_pos _)) radius
      _ = _ := by
        have ex : (j:ℝ)-(h/2-z-i)=z+((i:ℝ)+j)+(-(h/2)) := by ring
        rw [ex,dyad_add (z+((i:ℝ)+j)),dyad_add z,wz,←dyad_inv]
        field_simp [lp.ne',(dyad_pos (h/2)).ne']
  unfold clip shortWeight
  apply min_le_min_left
  refine (rpow_le_rpow (div_nonneg (mul_nonneg cp.le (dyad_pos _).le) rp.le) qe tp.le).trans_eq ?_
  unfold dyad
  rw [←rpow_mul (by norm_num : (0:ℝ)≤2),mul_comm ((j:ℝ)-(h/2-z-i))]

/-- The combined short and long Jensen bound with a real area cap.
The base of the square root is independent of the clipping parameters. -/
theorem sum_diagonal_jensen (T : Finset (ℕ×ℕ)) {t c lam h r area long C l : ℝ}
    (tp : 0 < t) (lp : 0 < lam) (lc : lam ≤ c) (long0 : 0 ≤ long)
    (longArea : long ≤ area) (longHalf : long ≤ h/2) (C0 : 0 ≤ C) (l0 : 0 ≤ l)
    (radius : lam*dyad (h/2) ≤ r) (area_cap : ∀ k∈T,(k.1:ℝ)+k.2 ≤ area)
    (long_cap : ∀ k∈T,(k.1:ℝ) ≤ long) :
    (∑ k∈T,dyad ((1/2:ℝ)*k.1)*clip t c r k*sqrt (C+l*k.2)) ≤
      (plateau c lam h area+1+G t)*dyad (long/2)*G (1/2)*
        sqrt (C+l*((area+h/2+1)/2-long+G (1/2))) := by
  let I := T.image Prod.fst
  let fibre (i : ℕ) := T.filter (fun k => k.1=i)
  let shorts (i : ℕ) := (fibre i).image Prod.snd
  let z := log (c/lam)/log 2
  let W := plateau c lam h area
  let A := W+1+G t
  let base := C+l*((area+h/2+1)/2-long)
  let stop (i : ℕ) := h/2-z-i
  have z0 : 0 ≤ z := div_nonneg (log_nonneg ((le_div_iff₀ lp).mpr (by simpa using lc)))
    (log_nonneg (by norm_num))
  have A0 : 0 ≤ A := by
    have w0 : 0 ≤ W := le_max_left _ _
    have g0 := (G_pos tp).le
    unfold A
    linarith only [w0,g0]
  have base0 : 0 ≤ base := by
    have nonneg : 0 ≤ (area+h/2+1)/2-long := by linarith only [longArea,longHalf]
    unfold base
    exact add_nonneg C0 (mul_nonneg l0 nonneg)
  have i_cap (i : ℕ) (hi : i∈I) : (i:ℝ) ≤ long := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact long_cap k hk
  have per (i : ℕ) (hi : i∈I) :
      (∑ k∈fibre i,dyad ((1/2:ℝ)*k.1)*clip t c r k*sqrt (C+l*k.2)) ≤
        A*(dyad ((1/2:ℝ)*i)*sqrt (base+l*(long-i))) := by
    let K := ⌊area-(i:ℝ)⌋₊
    have ix := i_cap i hi
    have a0 : 0 ≤ area-(i:ℝ) := by linarith only [ix,longArea]
    have kt : (K:ℝ) ≤ area-i := Nat.floor_le a0
    have hh : 0 ≤ h/2-(i:ℝ) := by linarith only [ix,longHalf]
    have st : stop i ≤ h/2-(i:ℝ) := by unfold stop; linarith only [z0]
    have sh : shorts i⊆range (K+1) := by
      intro j hj
      obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hj
      obtain ⟨hm,eq⟩ := mem_filter.mp h
      change a=i at eq
      subst a
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_floor (le_sub_iff_add_le.mpr ((add_comm _ _).trans_le (area_cap (i,b) hm)))))
    have entries (j : ℕ) (hj : j∈range (K+1)) : (j:ℝ) ≤ stop i+W := by
      have jK : (j:ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
      have loW : area-h/2+z ≤ W := le_max_right _ _
      unfold stop
      linarith only [jK,kt,loW]
    have total :=
      sum_clipped (range (K+1)) tp (show 0 ≤ W from le_max_left _ _) entries
    have js :=
      short_jensen_at (stop:=stop i) (t:=t) (c:=C) (l:=l)
        (top:=area-(i:ℝ)) (anchor:=h/2-(i:ℝ)) (shorts i) K tp.le C0 l0 hh st kt sh
    have rootEq : C+l*((h/2-(i:ℝ)+(area-i)+1)/2)=base+l*(long-i) := by unfold base; ring
    have bound : (∑ j∈shorts i,shortWeight t (stop i) j*sqrt (C+l*j)) ≤ A*sqrt (base+l*(long-i)) := by
      rw [rootEq] at js
      exact js.trans (mul_le_mul_of_nonneg_right total (sqrt_nonneg _))
    calc
      _ ≤ ∑ k∈fibre i,dyad ((1/2:ℝ)*i)*(shortWeight t (stop i) k.2*sqrt (C+l*k.2)) := by
        apply sum_le_sum
        rintro ⟨a,b⟩ hk
        have same : a=i := (mem_filter.mp hk).2
        subst a
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (majorize_clip tp (lp.trans_le lc) lp radius i b) (sqrt_nonneg _)) (dyad_pos _).le
      _ = dyad ((1/2:ℝ)*i)*(∑ j∈shorts i,shortWeight t (stop i) j*sqrt (C+l*j)) := by
        rw [mul_sum]
        dsimp only [shorts]
        rw [sum_image]
        intro a ha b hb e
        exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) e
      _ ≤ dyad ((1/2:ℝ)*i)*(A*sqrt (base+l*(long-i))) :=
        mul_le_mul_of_nonneg_left bound (dyad_pos _).le
      _ = _ := by ring
  have grow := long_jensen I (t:=1/2) (b:=long) (c:=base) (l:=l) (by norm_num) long0 base0 l0 i_cap
  rw [←sum_fiberwise_of_maps_to (t:=I) (fun k hk => mem_image_of_mem Prod.fst hk)
    (fun k : ℕ×ℕ => dyad ((1/2:ℝ)*k.1)*clip t c r k*sqrt (C+l*k.2))]
  refine (sum_le_sum (fun i hi => per i hi)).trans ?_
  rw [←mul_sum]
  calc
    _ ≤ A*(dyad ((1/2:ℝ)*long)*G (1/2)*sqrt (base+l*G (1/2))) :=
      mul_le_mul_of_nonneg_left grow A0
    _ = _ := by
      have aa : (1/2:ℝ)*long=long/2 := by ring
      have rr : base+l*G (1/2)=C+l*((area+h/2+1)/2-long+G (1/2)) := by unfold base; ring
      rw [aa,rr]
      unfold A W
      ring

end

end OppermannP2.HeadTailDiagonal

#print axioms OppermannP2.HeadTailDiagonal.sum_diagonal_jensen
