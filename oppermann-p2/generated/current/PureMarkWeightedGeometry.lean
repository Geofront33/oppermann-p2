import PureMarkCubicMoment
import MonotoneAreaSum
import Batteries.Tactic.OpenPrivate

/-! Sum the clipped weighted diagonal over arbitrary occupied boxes.
The area coordinate is summed first, leaving one shifted cubic moment
in the long coordinate. -/

namespace OppermannP2.PureMarkWeightedGeometry

open Finset Real PureMarkCubicMoment
open PrefixCrossedMomentsAudit (dyad)
open private dyad_pos dyad_add from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private dyad_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open private geometric_from_top from OppermannP2.Analytic.HeadTail.HeadTailDiagonalAudit
open private card_interval_le from MonotoneAreaSum
open scoped Classical

noncomputable section

def areaTerm (y : ℝ) : ℝ := (2.27+0.074*max 0 y)*min 1 (dyad ((3/2:ℝ)*y))

private theorem g_cap : PrefixCrossedMomentsAudit.G (3/2) ≤ 1.547 := by
  have dy := dyad_bound (x := -(3/2:ℝ)) (-3/2) 0.35356
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have cap : dyad (-(3/2:ℝ)) ≤ 0.35356 := by exact_mod_cast dy
  unfold PrefixCrossedMomentsAudit.G
  exact (inv_anti₀ (by norm_num : 0 < (1:ℝ)-0.35356) (sub_le_sub_left cap 1)).trans (by norm_num)

private theorem areaTerm_nonneg (y : ℝ) : 0 ≤ areaTerm y := by
  unfold areaTerm
  have d := (dyad_pos ((3/2:ℝ)*y)).le
  positivity

private theorem affine_sum (S : Finset ℕ) {c s : ℝ} (s0 : 0 ≤ s)
    (inside : ∀ j∈S,0 ≤ (j:ℝ)+c ∧ (j:ℝ)+c ≤ s) :
    (∑ j∈S,((j:ℝ)+c)) ≤ (s+1)^2/2 := by
  by_cases present : S.Nonempty
  · let l := S.min' present
    let u := S.max' present
    let f := (l:ℝ)+c
    let n := u+1-l
    have lU : l ≤ u := S.min'_le _ (S.max'_mem present)
    have f0 := (inside l (S.min'_mem present)).1
    have stop : f+(n:ℝ) ≤ s+1 := by
      dsimp [f,n]
      rw [Nat.cast_sub (by omega : l ≤ u+1),Nat.cast_add,Nat.cast_one]
      linarith only [(inside u (S.max'_mem present)).2]
    have sub : S ⊆ (range n).image (fun j => l+j) := by
      intro j hj
      have lower : l ≤ j := S.min'_le _ hj
      have upper : j ≤ u := S.le_max' _ hj
      exact mem_image.mpr ⟨j-l,mem_range.mpr (by dsimp [n]; omega),by omega⟩
    have full (d : ℕ) : (∑ j∈range d,(f+(j:ℝ))) ≤ ((f+d)^2-f^2)/2 := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [sum_range_succ,Nat.cast_succ]
        nlinarith only [ih]
    calc
      _ ≤ ∑ j∈(range n).image (fun j => l+j),((j:ℝ)+c) :=
        sum_le_sum_of_subset_of_nonneg sub (fun j hj _ => by
          obtain ⟨t,_,rfl⟩ := mem_image.mp hj
          push_cast
          linarith only [f0,Nat.cast_nonneg (α:=ℝ) t])
      _ = ∑ j∈range n,(f+(j:ℝ)) := by
        rw [sum_image (by intro a _ b _ h; dsimp only at h; omega)]
        apply sum_congr rfl
        intro j _
        dsimp [f]
        push_cast
        ring
      _ ≤ ((f+n)^2-f^2)/2 := full n
      _ ≤ _ := by
        have bound := pow_le_pow_left₀ (show 0 ≤ f+(n:ℝ) by positivity) stop 2
        nlinarith only [bound,sq_nonneg f]
  · rw [Finset.not_nonempty_iff_eq_empty.mp present,sum_empty]
    positivity

theorem area_sum (S : Finset ℕ) {c s : ℝ} (inside : ∀ j∈S,(j:ℝ)+c ≤ s) :
    (∑ j∈S,areaTerm ((j:ℝ)+c)) ≤
      if 0 ≤ s then areaEnvelope s else 2.27*1.547*dyad ((3/2:ℝ)*s) := by
  let below := S.filter (fun j : ℕ => (j:ℝ)+c < 0)
  let above := S.filter (fun j : ℕ => ¬ (j:ℝ)+c < 0)
  have on_below (j : ℕ) (hj : j ∈ below) :
      areaTerm ((j:ℝ)+c)=2.27*dyad ((3/2:ℝ)*(j+c)) := by
    have lt := (mem_filter.mp hj).2
    have clip : dyad ((3/2:ℝ)*(j+c)) ≤ 1 :=
      (rpow_le_rpow_of_exponent_le (by norm_num) (show (3/2:ℝ)*(j+c) ≤ 0 by linarith)).trans_eq (rpow_zero _)
    simp only [areaTerm,max_eq_left lt.le,min_eq_right clip,mul_zero,add_zero]
  have below_sum {t : ℝ} (room : ∀ j∈below,(j:ℝ)+c ≤ t) :
      (∑ j∈below,areaTerm ((j:ℝ)+c)) ≤ 2.27*1.547*dyad ((3/2:ℝ)*t) := by
    rw [sum_congr rfl on_below,←mul_sum,mul_assoc]
    have geom := geometric_from_top below (t := 3/2) (c := 3/2*c) (v := 3/2*t)
      (by norm_num) (fun j hj => by linarith only [room j hj])
    have eq : (∑ j∈below,dyad ((3/2:ℝ)*(j+c))) =
        ∑ j∈below,dyad ((3/2:ℝ)*j+(3/2:ℝ)*c) := by
      apply sum_congr rfl
      intro j _
      congr 1
      ring
    rw [eq]
    exact mul_le_mul_of_nonneg_left (geom.trans
      (mul_le_mul_of_nonneg_right g_cap (dyad_pos _).le)) (by norm_num)
  by_cases s0 : 0 ≤ s
  · rw [ite_eq_left s0,←sum_filter_add_sum_filter_not S (fun j => (j:ℝ)+c < 0)]
    change (∑ j∈below,_) + (∑ j∈above,_) ≤ _
    have b := below_sum (t:=0) (fun j hj => (mem_filter.mp hj).2.le)
    rw [mul_zero,show dyad (0:ℝ)=1 by exact rpow_zero _,mul_one] at b
    have range (j : ℕ) (hj : j ∈ above) : 0 ≤ (j:ℝ)+c ∧ (j:ℝ)+c ≤ s :=
      ⟨le_of_not_gt (mem_filter.mp hj).2,inside _ (mem_filter.mp hj).1⟩
    have on_above (j : ℕ) (hj : j ∈ above) : areaTerm ((j:ℝ)+c)=2.27+0.074*(j+c) := by
      have nn := (range j hj).1
      have clip : 1 ≤ dyad ((3/2:ℝ)*(j+c)) :=
        (rpow_zero (2:ℝ)).ge.trans (rpow_le_rpow_of_exponent_le (by norm_num) (by positivity))
      simp only [areaTerm,max_eq_right nn,min_eq_left clip,mul_one]
    have card := card_interval_le above (a:= -c) (b:=s-c) (by linarith only [s0])
      (fun j hj => ⟨by linarith only [(range j hj).1],by linarith only [(range j hj).2]⟩)
    have mass := affine_sum above s0 range
    rw [sum_congr rfl on_above,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
    unfold areaEnvelope r0 r1 r2
    nlinarith only [card,mass,b]
  · rw [ite_eq_right s0]
    have whole : below=S := filter_eq_self.mpr (fun j hj => (inside j hj).trans_lt (lt_of_not_ge s0))
    rw [←whole]
    exact below_sum (t:=s) (fun j hj => inside _ (mem_filter.mp hj).1)

def rowBudget (s : ℝ) : ℝ :=
  if 0 ≤ s then areaEnvelope s else 2.27*1.547*dyad ((3/2:ℝ)*s)

private theorem short_geometric (S : Finset ℕ) {U : ℝ} (u0 : 0 ≤ U)
    (inside : ∀ i∈S, U ≤ (i:ℝ)) : (∑ i∈S,dyad (U-(i:ℝ))) ≤ 2 := by
  let C := ⌈U⌉₊
  have fit (i : ℕ) (hi : i∈S) : C ≤ i := Nat.ceil_le.mpr (inside i hi)
  have inject : Set.InjOn (fun i => i-C) S := by
    intro i hi j hj eq
    have fi := fit i hi
    have fj := fit j hj
    dsimp only at eq
    omega
  have each (i : ℕ) (hi : i∈S) : dyad (U-(i:ℝ)) ≤ ((1:ℝ)/2)^(i-C) := by
    have cU := Nat.le_ceil U
    have k : U-(i:ℝ) ≤ -((i-C:ℕ):ℝ) := by
      rw [Nat.cast_sub (fit i hi)]
      linarith only [cU]
    refine (rpow_le_rpow_of_exponent_le (by norm_num) k).trans_eq ?_
    rw [show -((i-C:ℕ):ℝ)=(-1:ℝ)*((i-C:ℕ):ℝ) by ring,
      rpow_mul (by norm_num : (0:ℝ)≤2),rpow_natCast]
    norm_num
  calc
    _ ≤ ∑ i∈S,((1:ℝ)/2)^(i-C) := sum_le_sum each
    _ = ∑ i∈S.image (fun i => i-C),((1:ℝ)/2)^i := (sum_image inject).symm
    _ ≤ _ := (hasSum_geometric_two.summable.sum_le_tsum _ (fun i _ => by positivity)).trans_eq
      hasSum_geometric_two.tsum_eq

/-- An area-first sum on arbitrary occupied boxes, with the marked taper
kept in the long-axis sum. No cardinality estimate uses height strips. -/
theorem sum_area (T : Finset (ℕ×ℕ)) {U Y c : ℝ} (u0 : 0 ≤ U) (age : 8 ≤ Y-U)
    (inside : ∀ x∈T, (x.1:ℝ)+x.2+c ≤ U-(x.1:ℝ) ∧ (x.1:ℝ) ≤ Y) :
    (∑ x∈T,(Y-(x.1:ℝ))*dyad ((x.1:ℝ)/2)*areaTerm ((x.1:ℝ)+x.2+c)) ≤
      dyad (U/2)*(c0 (Y-U)+2*(Y-U)*2.27*1.547) := by
  let I := T.image Prod.fst
  let a := Y-U
  let w (i : ℕ) := (Y-(i:ℝ))*dyad ((i:ℝ)/2)
  have iY (i : ℕ) (hi : i∈I) : (i:ℝ) ≤ Y := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (inside x hx).2
  have w0 (i : ℕ) (hi : i∈I) : 0 ≤ w i := mul_nonneg (sub_nonneg.mpr (iY i hi)) (dyad_pos _).le
  have fibre_sum (i : ℕ) :
      (∑ x∈T.filter (fun x => x.1=i),areaTerm ((x.1:ℝ)+x.2+c)) ≤ rowBudget (U-i) := by
    let F := T.filter (fun x => x.1=i)
    let J := F.image Prod.snd
    have inject : Set.InjOn (Prod.snd : ℕ×ℕ → ℕ) F := by
      intro x hx y hy eq
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) eq
    have cap (j : ℕ) (hj : j∈J) : (j:ℝ)+((i:ℝ)+c) ≤ U-i := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      obtain ⟨inT,fstEq⟩ := mem_filter.mp hx
      have room := (inside x inT).1
      rw [fstEq] at room
      linarith only [room]
    have priced := area_sum J cap
    unfold J at priced
    rw [sum_image inject] at priced
    change _ ≤ rowBudget (U-i) at priced
    refine le_trans (le_of_eq (sum_congr rfl ?_)) priced
    intro x hx
    rw [(mem_filter.mp hx).2]
    congr 1
    ring
  have grouped : (∑ x∈T,w x.1*areaTerm ((x.1:ℝ)+x.2+c)) ≤ ∑ i∈I,w i*rowBudget (U-i) := by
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
  have lower : (∑ i∈lo,w i*rowBudget (U-i)) ≤ dyad (U/2)*c0 a := by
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
    have h := shifted_cubic_sum (lo.image (fun i => Z-i)) (a := a) age f0
    rw [sum_image inj] at h
    have scale : (∑ i∈lo,w i*rowBudget (U-i)) =
        dyad (U/2)*(∑ i∈lo,dyad (-(f+((Z-i:ℕ):ℝ))/2)*
          ((a+(f+((Z-i:ℕ):ℝ)))*areaEnvelope (f+((Z-i:ℕ):ℝ)))) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have s0 : 0 ≤ U-(i:ℝ) := sub_nonneg.mpr (mem_filter.mp hi).2
      rw [rowBudget,ite_eq_left s0,Nat.cast_sub (Zlim i hi)]
      have dist : f+((Z:ℝ)-(i:ℝ))=U-i := by unfold f; ring
      rw [dist]
      unfold w a
      rw [←mul_assoc (dyad (U/2)),←dyad_add,show U/2+(-(U-(i:ℝ))/2)=(i:ℝ)/2 by ring]
      ring
    rw [scale]
    exact mul_le_mul_of_nonneg_left h (dyad_pos _).le
  have upper : (∑ i∈hi,w i*rowBudget (U-i)) ≤ dyad (U/2)*(2*a*2.27*1.547) := by
    let C : ℝ := 2.27*1.547
    have ca0 : 0 ≤ dyad (U/2)*a*C := by
      have a0 : 0 ≤ a := by linarith only [age]
      have d0 := (dyad_pos (U/2)).le
      unfold C
      positivity
    have bound (i : ℕ) (hi' : i∈hi) :
        w i*rowBudget (U-i) ≤ (dyad (U/2)*a*C)*dyad (U-i) := by
      have above : U < (i:ℝ) := lt_of_not_ge (mem_filter.mp hi').2
      have negative : ¬ 0 ≤ U-(i:ℝ) := by linarith only [above]
      rw [rowBudget,ite_eq_right negative]
      unfold w
      calc
        _ = (Y-i)*C*(dyad ((i:ℝ)/2)*dyad ((3/2:ℝ)*(U-i))) := by unfold C; ring
        _ ≤ a*C*(dyad ((i:ℝ)/2)*dyad ((3/2:ℝ)*(U-i))) := by
          have h : Y-(i:ℝ) ≤ a := by unfold a; linarith only [above]
          have c0 : 0 ≤ C := by norm_num [C]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h c0)
            (mul_nonneg (dyad_pos _).le (dyad_pos _).le)
        _ = _ := by
          rw [←dyad_add,show (i:ℝ)/2+(3/2:ℝ)*(U-i)=U/2+(U-i) by ring,dyad_add]
          ring
    calc
      _ ≤ ∑ i∈hi,(dyad (U/2)*a*C)*dyad (U-i) := sum_le_sum bound
      _ ≤ (dyad (U/2)*a*C)*2 := by
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left
          (short_geometric hi u0 (fun i hi' => (lt_of_not_ge (mem_filter.mp hi').2).le)) ca0
      _ = _ := by unfold C; ring
  refine grouped.trans ?_
  rw [←sum_filter_add_sum_filter_not I (fun i : ℕ => (i:ℝ) ≤ U)]
  exact (add_le_add lower upper).trans_eq (by ring)

#print axioms area_sum
#print axioms sum_area

end
end OppermannP2.PureMarkWeightedGeometry
