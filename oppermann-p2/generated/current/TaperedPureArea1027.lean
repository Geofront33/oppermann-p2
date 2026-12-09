import PureMarkWeightedGeometry
import TaperedPureCubic1027

/-! Keep the pure-mark area cap tapered all the way through the diagonal
sum. Only the two geometric slopes and one cubic moment change. -/

namespace OppermannP2.TaperedPureArea1027

open Finset Real
open PureMarkWeightedGeometry (areaTerm area_sum rowBudget)
open PrefixCrossedMomentsAudit (dyad)
open private dyad_pos dyad_add from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open scoped Classical

noncomputable section

private theorem short_geometric (S : Finset ℕ) {U : ℝ}
    (inside : ∀ i∈S, U ≤ (i:ℝ)) : (∑ i∈S,dyad (4*(U-(i:ℝ)))) ≤ 16/15 := by
  let C := ⌈U⌉₊
  have fit (i : ℕ) (hi : i∈S) : C ≤ i := Nat.ceil_le.mpr (inside i hi)
  have inject : Set.InjOn (fun i => i-C) S := by
    intro i hi j hj eq
    have fi := fit i hi
    have fj := fit j hj
    dsimp only at eq
    omega
  have each (i : ℕ) (hi : i∈S) : dyad (4*(U-(i:ℝ))) ≤ ((1:ℝ)/16)^(i-C) := by
    have cU := Nat.le_ceil U
    have k : 4*(U-(i:ℝ)) ≤ (-4:ℝ)*((i-C:ℕ):ℝ) := by
      rw [Nat.cast_sub (fit i hi)]
      linarith only [cU]
    refine (rpow_le_rpow_of_exponent_le (by norm_num) k).trans_eq ?_
    rw [rpow_mul (by norm_num : (0:ℝ)≤2),rpow_natCast]
    norm_num
  have series : HasSum (fun n : ℕ => ((1:ℝ)/16)^n) (16/15:ℝ) := by
    rw [show (16/15:ℝ)=(1-(1:ℝ)/16)⁻¹ by norm_num]
    exact hasSum_geometric_of_norm_lt_one (show ‖(1:ℝ)/16‖ < 1 by norm_num)
  calc
    _ ≤ ∑ i∈S,((1:ℝ)/16)^(i-C) := sum_le_sum each
    _ = ∑ i∈S.image (fun i => i-C),((1:ℝ)/16)^i := (sum_image inject).symm
    _ ≤ _ := (series.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq series.tsum_eq

/-- An area-first sum on arbitrary occupied boxes, with the marked taper
kept in the long-axis sum. No cardinality estimate uses height strips. -/
theorem sum_area (T : Finset (ℕ×ℕ)) {U Y c : ℝ} (u0 : 0 ≤ U) (age : 2.49 ≤ Y-U)
    (inside : ∀ x∈T, (x.1:ℝ)+x.2+c ≤ 3*(U-(x.1:ℝ)) ∧ (x.1:ℝ) ≤ Y) :
    (∑ x∈T,(Y-(x.1:ℝ))*dyad ((x.1:ℝ)/2)*areaTerm ((x.1:ℝ)+x.2+c)) ≤
      dyad (U/2)*(TaperedPureCubic1027.c0 (Y-U)+(16/15)*(Y-U)*2.27*1.547) := by
  let I := T.image Prod.fst
  let a := Y-U
  let w (i : ℕ) := (Y-(i:ℝ))*dyad ((i:ℝ)/2)
  have iY (i : ℕ) (hi : i∈I) : (i:ℝ) ≤ Y := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (inside x hx).2
  have w0 (i : ℕ) (hi : i∈I) : 0 ≤ w i := mul_nonneg (sub_nonneg.mpr (iY i hi)) (dyad_pos _).le
  have fibre_sum (i : ℕ) :
      (∑ x∈T.filter (fun x => x.1=i),areaTerm ((x.1:ℝ)+x.2+c)) ≤ rowBudget (3*(U-i)) := by
    let F := T.filter (fun x => x.1=i)
    let J := F.image Prod.snd
    have inject : Set.InjOn (Prod.snd : ℕ×ℕ → ℕ) F := by
      intro x hx y hy eq
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) eq
    have cap (j : ℕ) (hj : j∈J) : (j:ℝ)+((i:ℝ)+c) ≤ 3*(U-i) := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      obtain ⟨inT,fstEq⟩ := mem_filter.mp hx
      have room := (inside x inT).1
      rw [fstEq] at room
      linarith only [room]
    have priced := area_sum J cap
    unfold J at priced
    rw [sum_image inject] at priced
    change _ ≤ rowBudget (3*(U-i)) at priced
    refine le_trans (le_of_eq (sum_congr rfl ?_)) priced
    intro x hx
    rw [(mem_filter.mp hx).2]
    congr 1
    ring
  have grouped : (∑ x∈T,w x.1*areaTerm ((x.1:ℝ)+x.2+c)) ≤ ∑ i∈I,w i*rowBudget (3*(U-i)) := by
    rw [←sum_fiberwise_of_maps_to (t := I) (fun x hx => mem_image_of_mem Prod.fst hx)]
    apply sum_le_sum
    intro i hi
    calc
      _ = w i*(∑ x∈T.filter (fun x => x.1=i),areaTerm ((x.1:ℝ)+x.2+c)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro x hx
        rw [(mem_filter.mp hx).2]
      _ ≤ _ := mul_le_mul_of_nonneg_left (fibre_sum i) (w0 i hi)
  let lo := I.filter (fun i : ℕ => (i:ℝ) ≤ U)
  let hi := I.filter (fun i : ℕ => ¬(i:ℝ) ≤ U)
  have lower : (∑ i∈lo,w i*rowBudget (3*(U-i))) ≤ dyad (U/2)*TaperedPureCubic1027.c0 a := by
    let Z := ⌊U⌋₊
    let f := U-(Z:ℝ)
    have f0 : 0 ≤ f := sub_nonneg.mpr (Nat.floor_le u0)
    have Zlim (i : ℕ) (hi : i∈lo) : i ≤ Z := Nat.le_floor ((mem_filter.mp hi).2)
    have inj : Set.InjOn (fun i => Z-i) lo := by
      intro i hi j hj eq
      have a := Zlim i hi
      have b := Zlim j hj
      dsimp only at eq
      omega
    have h := TaperedPureCubic1027.shifted_cubic_sum (lo.image (fun i => Z-i)) (a := a) age f0
    rw [sum_image inj] at h
    have scale : (∑ i∈lo,w i*rowBudget (3*(U-i))) =
        dyad (U/2)*(∑ i∈lo,dyad (-(f+((Z-i:ℕ):ℝ))/2)*
          ((a+(f+((Z-i:ℕ):ℝ)))*TaperedPureCubic1027.areaEnvelope (f+((Z-i:ℕ):ℝ)))) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have s0 : 0 ≤ 3*(U-(i:ℝ)) := mul_nonneg (by norm_num) (sub_nonneg.mpr (mem_filter.mp hi).2)
      rw [PureMarkWeightedGeometry.rowBudget,ite_eq_left s0,Nat.cast_sub (Zlim i hi)]
      have dist : f+((Z:ℝ)-(i:ℝ))=U-i := by unfold f; ring
      rw [dist]
      unfold w a TaperedPureCubic1027.areaEnvelope PureMarkCubicMoment.areaEnvelope
      rw [←mul_assoc (dyad (U/2)),←dyad_add,show U/2+(-(U-(i:ℝ))/2)=(i:ℝ)/2 by ring]
      ring
    rw [scale]
    exact mul_le_mul_of_nonneg_left h (dyad_pos _).le
  have upper : (∑ i∈hi,w i*rowBudget (3*(U-i))) ≤ dyad (U/2)*((16/15)*a*2.27*1.547) := by
    let C : ℝ := 2.27*1.547
    have ca0 : 0 ≤ dyad (U/2)*a*C := by
      have a0 : 0 ≤ a := by linarith only [age]
      have d0 := (dyad_pos (U/2)).le
      unfold C
      positivity
    have bound (i : ℕ) (hi' : i∈hi) :
        w i*rowBudget (3*(U-i)) ≤ (dyad (U/2)*a*C)*dyad (4*(U-i)) := by
      have above : U < (i:ℝ) := lt_of_not_ge (mem_filter.mp hi').2
      have negative : ¬ 0 ≤ 3*(U-(i:ℝ)) := by linarith only [above]
      rw [PureMarkWeightedGeometry.rowBudget,ite_eq_right negative]
      unfold w
      calc
        _ = (Y-i)*C*(dyad ((i:ℝ)/2)*dyad ((9/2:ℝ)*(U-i))) := by unfold C; ring
        _ ≤ a*C*(dyad ((i:ℝ)/2)*dyad ((9/2:ℝ)*(U-i))) := by
          have h : Y-(i:ℝ) ≤ a := by unfold a; linarith only [above]
          have c0 : 0 ≤ C := by norm_num [C]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h c0)
            (mul_nonneg (dyad_pos _).le (dyad_pos _).le)
        _ = _ := by
          rw [←dyad_add,show (i:ℝ)/2+(9/2:ℝ)*(U-i)=U/2+4*(U-i) by ring,dyad_add]
          ring
    calc
      _ ≤ ∑ i∈hi,(dyad (U/2)*a*C)*dyad (4*(U-i)) := sum_le_sum bound
      _ ≤ (dyad (U/2)*a*C)*(16/15) := by
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left
          (short_geometric hi (fun i hi' => (lt_of_not_ge (mem_filter.mp hi').2).le)) ca0
      _ = _ := by unfold C; ring
  refine grouped.trans ?_
  rw [←sum_filter_add_sum_filter_not I (fun i : ℕ => (i:ℝ) ≤ U)]
  exact (add_le_add lower upper).trans_eq (by ring)

#print axioms sum_area

end
end OppermannP2.TaperedPureArea1027
