import CompleteKernelCorrelation

/-! Summation of the complete sinc non-equal-frequency correlation.
The inverse determinant is summed along actual odd short divisors while
both frequencies are fixed. Only the two frequency moments remain. -/

namespace OppermannP2.CompleteSincMoments

open Finset Real
open DeterminantCorrelation (inverseCost)

noncomputable section

def momentZero (F : Finset ℤ) (g : ℤ → ℝ) : ℝ := ∑ k∈F,g k

def momentHalf (F : Finset ℤ) (g : ℤ → ℝ) : ℝ := ∑ k∈F,g k*sqrt (k.natAbs:ℝ)

def determinant (k l : ℤ) (d e : ℕ) : ℤ := k*(e:ℤ)-l*(d:ℤ)

/-- Move the affine estimate from odd indices to the physical divisors.
The estimate does not require a lower bound on the nonzero determinant. -/
theorem odd_short_sum (S : Finset ℕ) {P : ℕ} {k c : ℤ}
    (hp : 0 < P) (hk : k ≠ 0) (short : ∀ d∈S,2*P ≤ d ∧ d < 4*P ∧ Odd d) :
    (∑ d∈S, if k*(d:ℤ)-c ≠ 0 then
      (1/(d:ℝ))/sqrt ((k*(d:ℤ)-c).natAbs:ℝ) else 0) ≤ 4/sqrt ((2*P:ℕ):ℝ) := by
  classical
  let f : ℕ ↪ ℕ := ⟨fun j => 2*j+1,by intro x y h; change 2*x+1=2*y+1 at h; omega⟩
  let J := (Ico P (2*P)).filter (fun j => f j∈S)
  have cover : J.map f = S := by
    ext d
    constructor
    · intro hd
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hd
      exact (mem_filter.mp hj).2
    · intro hd
      obtain ⟨low,high,odd⟩ := short d hd
      obtain ⟨j,rfl⟩ := odd
      refine mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_Ico.mpr ?_,?_⟩,rfl⟩
      · exact ⟨by omega,by omega⟩
      · exact hd
  have raw := CompleteKernelCorrelation.odd_short_inverse_root J (c:=c) hp hk (filter_subset _ _)
  have pr : (0:ℝ) < P := by exact_mod_cast hp
  have pOne : (1:ℝ) ≤ P := by exact_mod_cast hp
  have kOne : (1:ℝ) ≤ k.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hk
  let s := sqrt (2*(P:ℝ))
  have sOne : 1 ≤ s := (by norm_num : (1:ℝ) ≤ sqrt 1).trans (sqrt_le_sqrt (by linarith only [pOne]))
  have sPos : 0 < s := zero_lt_one.trans_le sOne
  have root : sqrt ((P:ℝ)/(2*(k.natAbs:ℝ))) ≤ s/2 := by
    have q : (P:ℝ)/(2*(k.natAbs:ℝ)) ≤ (2*(P:ℝ))/4 := by
      apply (div_le_iff₀ (by positivity : (0:ℝ)<2*(k.natAbs:ℝ))).mpr
      nlinarith only [mul_nonneg pr.le (sub_nonneg.mpr kOne)]
    exact (sqrt_le_sqrt q).trans_eq (by unfold s; rw [sqrt_div (by positivity)]; norm_num)
  rw [←cover,sum_map]
  change (∑ j∈J, if k*((2*j+1:ℕ):ℤ)-c ≠ 0 then
    (1/((2*j+1:ℕ):ℝ))/sqrt ((k*((2*j+1:ℕ):ℤ)-c).natAbs:ℝ) else 0) ≤ _
  push_cast
  rw [←sum_filter]
  refine raw.trans ?_
  calc
    _ ≤ (2+2*s)/(2*(P:ℝ)) := div_le_div_of_nonneg_right (by linarith only [root]) (by positivity)
    _ ≤ (4*s)/(2*(P:ℝ)) := div_le_div_of_nonneg_right (by linarith only [sOne]) (by positivity)
    _ = _ := by
      have square : s^2 = 2*(P:ℝ) := sq_sqrt (by positivity)
      push_cast
      change 4*s/(2*(P:ℝ))=4/s
      field_simp [sPos.ne',pr.ne']
      nlinarith only [square]

theorem short_harmonic_le (S : Finset ℕ) {N : ℕ} {rho : ℝ} (np : 0 < N)
    (short : ∀ d∈S,N ≤ d) (count : (S.card:ℝ) ≤ rho*N) : (∑ d∈S,1/(d:ℝ)) ≤ rho := by
  have nr : (0:ℝ)<N := by exact_mod_cast np
  calc
    _ ≤ ∑ _d∈S,1/(N:ℝ) := sum_le_sum (fun d hd =>
      one_div_le_one_div_of_le nr (by exact_mod_cast short d hd))
    _ = (S.card:ℝ)/N := by simp [div_eq_mul_inv]
    _ ≤ _ := (div_le_iff₀ nr).mpr count

private theorem sqrt_add_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sqrt (a+b) ≤ sqrt a+sqrt b := by
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  nlinarith only [sq_sqrt ha,sq_sqrt hb,mul_nonneg (sqrt_nonneg a) (sqrt_nonneg b)]

set_option maxHeartbeats 650000 in
/-- Apply the bound to an arbitrary pointwise correlation `corr`.
The two positive costs and the inverse determinant stay in the same
normalization as the squared expression before the final square root. -/
theorem non_equal_sum (S : Finset ℕ) (F : Finset ℤ) {M P : ℕ} {X rho : ℝ}
    (hp : 0 < P) (X0 : 0 ≤ X) (rho0 : 0 ≤ rho)
    (short : ∀ d∈S,2*P ≤ d ∧ d < 4*P ∧ Odd d)
    (zero_free : ∀ k∈F,k ≠ 0)
    (harmonic : (∑ d∈S,1/(d:ℝ)) ≤ rho)
    (g : ℤ → ℝ) (g0 : ∀ k∈F,0 ≤ g k)
    (corr : ℤ → ℤ → ℕ → ℕ → ℝ)
    (pointwise : ∀ k∈F, ∀ l∈F, ∀ d∈S, ∀ e∈S, determinant k l d e ≠ 0 →
      corr k l d e ≤ g k*g l*(32*sqrt (X*((k.natAbs:ℝ)+(l.natAbs:ℝ))/((M:ℝ)*(2*P:ℕ)))+
        inverseCost M (2*P) X/sqrt ((determinant k l d e).natAbs:ℝ))) :
    (∑ k∈F,∑ l∈F,∑ d∈S,∑ e∈S,
      if determinant k l d e ≠ 0 then corr k l d e/((d:ℝ)*e) else 0) ≤
      64*sqrt (X/((M:ℝ)*(2*P:ℕ)))*rho^2*momentZero F g*momentHalf F g+
        4*inverseCost M (2*P) X*rho*(momentZero F g)^2/sqrt ((2*P:ℕ):ℝ) := by
  classical
  let w (d : ℕ) := 1/(d:ℝ)
  let s (k : ℤ) := sqrt (k.natAbs:ℝ)
  let c := 32*sqrt (X/((M:ℝ)*(2*P:ℕ)))
  let V := inverseCost M (2*P) X
  let B := 4/sqrt ((2*P:ℕ):ℝ)
  let a (k l : ℤ) := c*(s k+s l)
  let b (k l : ℤ) (d e : ℕ) :=
    if determinant k l d e ≠ 0 then w e/sqrt ((determinant k l d e).natAbs:ℝ) else 0
  let charge (k l : ℤ) (d e : ℕ) :=
    if determinant k l d e ≠ 0 then corr k l d e/((d:ℝ)*e) else 0
  have c0 : 0 ≤ c := by unfold c; positivity
  have V0 : 0 ≤ V := by unfold V inverseCost; positivity
  have B0 : 0 ≤ B := by unfold B; positivity
  have w0 (d : ℕ) : 0 ≤ w d := by unfold w; positivity
  have a0 (k l : ℤ) : 0 ≤ a k l := by unfold a s; positivity
  have half (k l : ℤ) : 32*sqrt (X*((k.natAbs:ℝ)+(l.natAbs:ℝ))/((M:ℝ)*(2*P:ℕ))) ≤ a k l := by
    let z := X/((M:ℝ)*(2*P:ℕ))
    have z0 : 0 ≤ z := by unfold z; positivity
    have eq : X*((k.natAbs:ℝ)+(l.natAbs:ℝ))/((M:ℝ)*(2*P:ℕ)) = z*((k.natAbs:ℝ)+(l.natAbs:ℝ)) := by
      unfold z
      ring
    rw [eq,sqrt_mul z0]
    unfold a c s
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_left (sqrt_add_bound (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
  have cell (k : ℤ) (hk : k ∈ F) (l : ℤ) (hl : l ∈ F) (d : ℕ) (hd : d ∈ S) :
      (∑ e∈S,charge k l d e) ≤ w d*(g k*g l)*(a k l*rho+V*B) := by
    have price (e : ℕ) (he : e ∈ S) :
        charge k l d e ≤ w d*(g k*g l)*(a k l*w e+V*b k l d e) := by
      by_cases det : determinant k l d e ≠ 0
      · have value := pointwise k hk l hl d hd e he det
        have relax := add_le_add_left (half k l) (V/sqrt ((determinant k l d e).natAbs:ℝ))
        have improved := value.trans (mul_le_mul_of_nonneg_left relax (mul_nonneg (g0 k hk) (g0 l hl)))
        unfold charge b
        rw [ite_eq_left det,ite_eq_left det]
        refine (div_le_div_of_nonneg_right improved (by positivity : 0 ≤ (d:ℝ)*e)).trans_eq ?_
        unfold w
        ring
      · unfold charge b
        rw [ite_eq_right det,ite_eq_right det]
        exact mul_nonneg (mul_nonneg (w0 d) (mul_nonneg (g0 k hk) (g0 l hl)))
          (add_nonneg (mul_nonneg (a0 k l) (w0 e)) (mul_nonneg V0 (le_refl (0:ℝ))))
    have inverse : (∑ e∈S,b k l d e) ≤ B := by
      convert odd_short_sum S (c:=l*(d:ℤ)) hp (zero_free k hk) short using 1
      apply sum_congr rfl
      intro e _
      by_cases det : k*(e:ℤ)-l*(d:ℤ)≠0 <;> simp [b,determinant,w,det]
    calc
      _ ≤ ∑ e∈S,w d*(g k*g l)*(a k l*w e+V*b k l d e) := sum_le_sum price
      _ = w d*(g k*g l)*(a k l*(∑ e∈S,w e)+V*(∑ e∈S,b k l d e)) := by
        simp only [mul_add,sum_add_distrib,mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left harmonic (a0 k l)) (mul_le_mul_of_nonneg_left inverse V0))
          (mul_nonneg (w0 d) (mul_nonneg (g0 k hk) (g0 l hl)))
  have all (k : ℤ) (hk : k ∈ F) (l : ℤ) (hl : l ∈ F) :
      (∑ d∈S,∑ e∈S,charge k l d e) ≤ g k*g l*(a k l*rho^2+V*B*rho) := by
    calc
      _ ≤ ∑ d∈S,w d*(g k*g l)*(a k l*rho+V*B) := sum_le_sum (cell k hk l hl)
      _ = (∑ d∈S,w d)*(g k*g l)*(a k l*rho+V*B) := by simp only [sum_mul]
      _ ≤ rho*(g k*g l)*(a k l*rho+V*B) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right harmonic (mul_nonneg (g0 k hk) (g0 l hl)))
          (add_nonneg (mul_nonneg (a0 k l) rho0) (mul_nonneg V0 B0))
      _ = _ := by ring
  change (∑ k∈F,∑ l∈F,∑ d∈S,∑ e∈S,charge k l d e) ≤ _
  refine (sum_le_sum (fun k hk => sum_le_sum (all k hk))).trans_eq ?_
  have split (k l : ℤ) : g k*g l*(a k l*rho^2+V*B*rho) =
      (c*rho^2)*((g k*s k)*g l)+(c*rho^2)*(g k*(g l*s l))+(V*B*rho)*(g k*g l) := by
    unfold a
    ring
  simp_rw [split,sum_add_distrib,←mul_sum,←sum_mul]
  unfold momentZero momentHalf s c V B
  ring

#print axioms odd_short_sum
#print axioms non_equal_sum

end
end OppermannP2.CompleteSincMoments
