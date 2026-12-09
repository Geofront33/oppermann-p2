import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An endpoint bound for the directed fee convolution as a function of
the height index. Its only interior input is a uniform second-difference bound. -/

namespace OppermannP2.FiniteFeeChord

open Finset
open scoped BigOperators

private def slope (f : ℕ → ℤ) (j : ℕ) : ℤ := f (j+1)-f j

private theorem slope_le {f : ℕ → ℤ} {D : ℕ}
    (convex : ∀ j, j+2≤D → 2*f (j+1)≤f (j+2)+f j)
    {i j : ℕ} (order : i≤j) (live : j+1≤D) :
    slope f i ≤ slope f j := by
  induction j with
  | zero =>
    have eq : i=0 := by omega
    rw [eq]
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq]
    · have before : slope f i ≤ slope f j := ih (by omega) (by omega)
      have next := convex j (by omega)
      have growing : slope f j ≤ slope f (j+1) := by
        unfold slope
        change f (j+1)-f j≤f (j+2)-f (j+1)
        omega
      exact before.trans growing

private theorem sum_slopes (f : ℕ → ℤ) (a len : ℕ) :
    (∑ j ∈ range len, slope f (a+j)) = f (a+len)-f a := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [sum_range_succ,ih]
    unfold slope
    rw [Nat.add_assoc]
    omega

private theorem convex_chord {f : ℕ → ℤ} {D i : ℕ}
    (convex : ∀ j, j+2≤D → 2*f (j+1)≤f (j+2)+f j)
    (inside : i≤D) : (D:ℤ)*f i ≤ ((D:ℤ)-i)*f 0+(i:ℤ)*f D := by
  by_cases endpoint : i=D
  · subst i; simp
  have live : i+1≤D := by omega
  have left : f i-f 0≤(i:ℤ)*slope f i := by
    rw [←show (∑ j ∈ range i,slope f j)=f i-f 0 by simpa using sum_slopes f 0 i]
    calc
      _ ≤ ∑ _ ∈ range i,slope f i :=
        sum_le_sum fun j mem => slope_le convex (Nat.le_of_lt (mem_range.mp mem)) live
      _ = (i:ℤ)*slope f i := by simp
  have right : ((D-i:ℕ):ℤ)*slope f i≤f D-f i := by
    rw [←show (∑ j ∈ range (D-i),slope f (i+j))=f D-f i by
      rw [sum_slopes,Nat.add_sub_of_le inside]]
    calc
      _ = ∑ _ ∈ range (D-i),slope f i := by simp
      _ ≤ ∑ j ∈ range (D-i),slope f (i+j) := sum_le_sum fun j mem =>
        slope_le convex (Nat.le_add_right ..) (by have := mem_range.mp mem; omega)
  rw [Nat.cast_sub inside] at right
  have leftScaled := mul_le_mul_of_nonneg_left left (show (0:ℤ)≤(D:ℤ)-i by omega)
  have rightScaled := mul_le_mul_of_nonneg_left right (Int.natCast_nonneg i)
  nlinarith only [leftScaled,rightScaled]

/-- If each second difference is bounded below by minus the same error,
the two endpoints and a single quadratic bound control every interior fee. -/
theorem upper_chord {f : ℕ → ℤ} {D i : ℕ} {error : ℤ}
    (curvature : ∀ j, j+2≤D → -error≤f (j+2)-2*f (j+1)+f j)
    (inside : i≤D) :
    2*(D:ℤ)*f i ≤ 2*((D:ℤ)-i)*f 0+2*(i:ℤ)*f D+error*(D:ℤ)*i*((D:ℤ)-i) := by
  let g (j : ℕ) := 2*f j+error*(j:ℤ)*((j:ℤ)-1)
  have grows (j : ℕ) (live : j+2≤D) : 2*g (j+1)≤g (j+2)+g j := by
    dsimp only [g]
    push_cast
    nlinarith only [curvature j live]
  have chord := convex_chord grows inside
  dsimp only [g] at chord
  simp only [Nat.cast_zero] at chord
  nlinarith only [chord]

/-- Completing the square gives a single exact check for an interior
quadratic lower bound on the funded margin. -/
theorem quadratic_lower_bound {a b c target : ℤ} (leading : 0<a)
    (tested : b^2≤4*a*(c-target)) (x : ℤ) : target≤a*x^2+b*x+c := by
  have factor : 0<4*a := mul_pos (by decide) leading
  have paid : 0≤4*a*(a*x^2+b*x+c-target) := calc
    0 ≤ (2*a*x+b)^2+(4*a*(c-target)-b^2) :=
      add_nonneg (sq_nonneg _) (sub_nonneg.mpr tested)
    _ = _ := by ring
  have nonneg := nonneg_of_mul_nonneg_right paid factor
  omega

/-- Apply the endpoint chord to a funded reserve, so the certificate can use
rounded lower bounds at its endpoints and a single discriminant test. -/
theorem reserve_lower_bound {reserve : ℕ → ℤ} {D i : ℕ}
    {error first last target : ℤ} (positive : 0<error) (width : 0<D)
    (curvature : ∀ j, j+2≤D → reserve (j+2)-2*reserve (j+1)+reserve j≤error)
    (start : first≤reserve 0) (finish : last≤reserve D)
    (tested : (2*(last-first)-error*(D:ℤ)^2)^2 ≤
      4*(error*D)*(2*D*first-2*D*target))
    (inside : i≤D) : target≤reserve i := by
  have chord := upper_chord (f:=fun j => -reserve j) (error:=error)
    (fun j live => by have bound := curvature j live; omega) inside
  have startScaled := mul_le_mul_of_nonneg_left start (show (0:ℤ)≤2*((D:ℤ)-i) by omega)
  have finishScaled := mul_le_mul_of_nonneg_left finish (show (0:ℤ)≤2*(i:ℤ) by omega)
  have leading : 0<error*(D:ℤ) := mul_pos positive (by exact_mod_cast width)
  have paid := quadratic_lower_bound leading tested (i:ℤ)
  have scaled : 2*(D:ℤ)*target≤2*(D:ℤ)*reserve i := by
    nlinarith only [chord,startScaled,finishScaled,paid]
  exact le_of_mul_le_mul_left scaled (show 0<2*(D:ℤ) by positivity)

#print axioms upper_chord
#print axioms quadratic_lower_bound
#print axioms reserve_lower_bound

end OppermannP2.FiniteFeeChord
