import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Convexity of a marked weight with an increasing cutoff and decaying spatial error. -/

namespace OppermannP2.D9Terminal

/-- After clearing the normalization by the marking cutoff, a factor
`A + B*x` times a spatial exponential is convex once `2*B ≤ rate*A`. -/
theorem convexOn_affine_decay {A B rate : ℝ} (slope : 0 ≤ B) (decay : 0 < rate)
    (threshold : 2*B ≤ rate*A) :
    ConvexOn ℝ (Set.Ici 0) (fun x => (A+B*x)*Real.exp (-rate*x)) := by
  have affine (x : ℝ) : HasDerivAt (fun t => A+B*t) B x := by
    change HasDerivAt ((fun _ : ℝ => A)+(fun t : ℝ => B*t)) B x
    simpa only [zero_add,mul_one,id_eq] using (hasDerivAt_const x A).add ((hasDerivAt_id x).const_mul B)
  have exponential (x : ℝ) :
      HasDerivAt (fun t => Real.exp (-rate*t)) (-rate*Real.exp (-rate*x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-rate)).exp
  have first (x : ℝ) : HasDerivAt (fun t => (A+B*t)*Real.exp (-rate*t))
      ((B-rate*(A+B*x))*Real.exp (-rate*x)) x := by
    convert (affine x).mul (exponential x) using 1
    ring
  have second (x : ℝ) : HasDerivAt (fun t => (B-rate*(A+B*t))*Real.exp (-rate*t))
      (rate*Real.exp (-rate*x)*(rate*(A+B*x)-2*B)) x := by
    have linear : HasDerivAt (fun t => B-rate*(A+B*t)) (-rate*B) x := by
      convert (hasDerivAt_const x B).sub ((affine x).const_mul rate) using 1
      ring
    convert linear.mul (exponential x) using 1
    ring
  have continuous : Continuous (fun t => (A+B*t)*Real.exp (-rate*t)) :=
    continuous_iff_continuousAt.mpr (fun x => (first x).continuousAt)
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici (0:ℝ)) continuous.continuousOn
    (fun x _ => (first x).hasDerivWithinAt) (fun x _ => (second x).hasDerivWithinAt) ?_
  intro x mem
  have x_nonnegative : 0 ≤ x := Set.mem_Ici.mp (interior_subset mem)
  apply mul_nonneg (mul_nonneg decay.le (Real.exp_pos _).le)
  nlinarith only [threshold,mul_nonneg decay.le (mul_nonneg slope x_nonnegative)]

#print axioms convexOn_affine_decay

/-- A concave payout less convex fees is bounded below by its two sampled
endpoint margins. -/
theorem margin_ge_min_of_convex_terms {ι : Type*} (terms : Finset ι)
    {gross : ℝ → ℝ} (grossConcave : ConcaveOn ℝ (Set.Ici 0) gross) (fee : ι→ℝ→ℝ)
    (valid : ∀ i∈terms, ConvexOn ℝ (Set.Ici 0) (fee i))
    {left x right : ℝ} (first : 0≤left) (insideLo : left≤x) (insideHi : x≤right) :
    let margin := fun t => gross t-∑ i∈terms, fee i t
    min (margin left) (margin right) ≤ margin x := by
  classical
  have sumConvex (s : Finset ι) (hs : s ⊆ terms) :
      ConvexOn ℝ (Set.Ici 0) (fun t => ∑ i∈s, fee i t) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using convexOn_const (0:ℝ) (convex_Ici (0:ℝ))
    | @insert i s outside ih =>
      have tail := ih (fun j hj => hs (Finset.mem_insert_of_mem hj))
      convert (valid i (hs (Finset.mem_insert_self i s))).add tail using 1
      funext t
      simp only [Finset.sum_insert outside, Pi.add_apply]
  let margin := fun t => gross t-∑ i∈terms, fee i t
  change min (margin left) (margin right) ≤ margin x
  have concave : ConcaveOn ℝ (Set.Ici 0) margin := grossConcave.sub (sumConvex terms (by rfl))
  rcases (insideLo.trans insideHi).lt_or_eq with wider | same
  · let a := (right-x)/(right-left)
    let b := (x-left)/(right-left)
    have width : 0<right-left := sub_pos.mpr wider
    have aPos : 0≤a := div_nonneg (sub_nonneg.mpr insideHi) width.le
    have bPos : 0≤b := div_nonneg (sub_nonneg.mpr insideLo) width.le
    have total : a+b=1 := by dsimp [a,b]; field_simp [width.ne']; ring
    have point : a*left+b*right=x := by dsimp [a,b]; field_simp [width.ne']; ring
    have chord := concave.2 (Set.mem_Ici.mpr first) (Set.mem_Ici.mpr (first.trans wider.le)) aPos bPos total
    simp only [smul_eq_mul,point] at chord
    let lower := min (margin left) (margin right)
    calc
      lower = a*lower+b*lower := by rw [←add_mul,total,one_mul]
      _ ≤ a*margin left+b*margin right := add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left ..) aPos)
        (mul_le_mul_of_nonneg_left (min_le_right ..) bPos)
      _ ≤ _ := chord
  · have point : x=left := le_antisymm (insideHi.trans_eq same.symm) insideLo
    rw [←same,point,min_self]

/-- The common endpoint test for marked fees with affine weight and
geometric decay. -/
theorem affine_decay_margin_ge_min {ι : Type*} (terms : Finset ι)
    {gross : ℝ → ℝ} (grossConcave : ConcaveOn ℝ (Set.Ici 0) gross)
    (A B rate : ι → ℝ) (valid : ∀ i∈terms, 0≤B i ∧ 0<rate i ∧ 2*B i≤rate i*A i)
    {left x right : ℝ} (first : 0≤left) (insideLo : left≤x) (insideHi : x≤right) :
    let margin := fun t => gross t-∑ i∈terms, (A i+B i*t)*Real.exp (-(rate i)*t)
    min (margin left) (margin right) ≤ margin x :=
  margin_ge_min_of_convex_terms terms grossConcave _ (fun i hi =>
    let ⟨slope,decay,threshold⟩ := valid i hi
    convexOn_affine_decay slope decay threshold) first insideLo insideHi

#print axioms margin_ge_min_of_convex_terms
#print axioms affine_decay_margin_ge_min

private theorem sqrt_sum_squares_add_le {ι : Type*} (s : Finset ι) (f g : ι→ℝ) :
    Real.sqrt (∑ i∈s, (f i+g i)^2) ≤ Real.sqrt (∑ i∈s, (f i)^2)+Real.sqrt (∑ i∈s, (g i)^2) := by
  let F : ℝ := ∑ i∈s,(f i)^2
  let G : ℝ := ∑ i∈s,(g i)^2
  have ff : 0≤F := Finset.sum_nonneg (fun _ _ => by positivity)
  have gg : 0≤G := Finset.sum_nonneg (fun _ _ => by positivity)
  have cross := Real.sum_mul_le_sqrt_mul_sqrt s f g
  have expansion : (∑ i∈s, (f i+g i)^2)=F+G+2*(∑ i∈s, f i*g i) := by
    calc
      _ = ∑ i∈s, ((f i)^2+(g i)^2+2*(f i*g i)) := Finset.sum_congr rfl (fun _ _ => by ring)
      _ = _ := by simp only [F,G,Finset.sum_add_distrib,Finset.mul_sum]
  apply (Real.sqrt_le_left (by positivity)).mpr
  rw [expansion]
  nlinarith only [cross,Real.sq_sqrt ff,Real.sq_sqrt gg]

private theorem sqrt_sum_squares_smul {ι : Type*} (s : Finset ι) (f : ι→ℝ) {a : ℝ} (ha : 0≤a) :
    Real.sqrt (∑ i∈s, (a*f i)^2)=a*Real.sqrt (∑ i∈s, (f i)^2) := by
  simp only [mul_pow,←Finset.mul_sum,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha]

/-- The D7 quadratic combination of nonnegative convex constituents is
convex as well, so it can use the same chord over the height band. -/
theorem convexOn_sqrt_sum_squares {ι : Type*} (terms : Finset ι) (f : ι→ℝ→ℝ)
    (each : ∀ i∈terms, ConvexOn ℝ (Set.Ici 0) (f i))
    (nonnegative : ∀ i∈terms, ∀ x : ℝ, 0≤x → 0≤f i x) :
    ConvexOn ℝ (Set.Ici 0) (fun x => Real.sqrt (∑ i∈terms, (f i x)^2)) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  have pos : 0≤a*x+b*y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  simp only [smul_eq_mul]
  calc
    _ ≤ Real.sqrt (∑ i∈terms, (a*f i x+b*f i y)^2) := by
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro i hi
      have point := (each i hi).2 hx hy ha hb hab
      simp only [smul_eq_mul] at point
      exact pow_le_pow_left₀ (nonnegative i hi _ pos) point _
    _ ≤ Real.sqrt (∑ i∈terms, (a*f i x)^2)+Real.sqrt (∑ i∈terms, (b*f i y)^2) :=
      sqrt_sum_squares_add_le terms _ _
    _ = _ := by rw [sqrt_sum_squares_smul terms _ ha, sqrt_sum_squares_smul terms _ hb]

#print axioms convexOn_sqrt_sum_squares

end OppermannP2.D9Terminal
