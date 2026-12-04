import OppermannP2.Analytic.D9CoarseRectangle
import OppermannP2.Analytic.D9GeometricRun

/-! One D5 quote covers a run of boxes with common support densities. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget

theorem direct_run_sum {n A P T a count : ℕ} (hn : 1999≤n) (height : (2:ℕ)^a≤(n^2+2*n)^4)
    (p t : ℕ→ℕ) (geometry : ∀ k<count, k+p k+t k≤P+T)
    (M B : ℕ→Finset ℕ) (w c : ℕ→ℝ)
    (mbox : ∀ k<count, M k⊆Ico (2^(t k)) (2*2^(t k)))
    (bbox : ∀ k<count, B k⊆Ico (2^(p k)) (2*2^(p k)))
    (mw : ∀ k<count, ∀ m∈M k, |w m|≤1) (bc : ∀ k<count, ∀ d∈B k, |c d|≤1)
    {rho tau first second : ℕ} (mcount : ∀ k<count, ((M k).card:ℝ)≤value tau*(2:ℝ)^(t k))
    (bcount : ∀ k<count, ((B k).card:ℝ)≤value rho*(2:ℝ)^(p k))
    (firstPower : PowerWord (8*((T:ℤ)+P)-a) 8 first)
    (secondPower : PowerWord (4*(2*((T:ℤ)+P))-a) 4 second) :
    (∑ k∈range count, |halfTentRectangle n A (M k) (B k) w c|/sqrt ((n:ℝ)^2+2*n)) ≤
      value (directWord rho tau first second)*((1-(177/250:ℝ)^count)/(1-177/250)) := by
  let linear (x y : ℕ) := binaryPower (((8*((y:ℤ)+x)-a:ℤ):ℝ)/8)
  let quadratic (x y : ℕ) := (200/99:ℝ)*binaryPower (((4*(2*((y:ℤ)+x))-a:ℤ):ℝ)/4)
  let density := value (productWord rho tau)
  let bill := value (directWord rho tau first second)
  have densityPos : 0≤density := by unfold density value; positivity
  have endQuoted : density*min (linear P T) (quadratic P T)≤bill := direct_word_bound firstPower secondPower
  have fee (k : ℕ) (hk : k<count) :
      |halfTentRectangle n A (M k) (B k) w c|/sqrt ((n:ℝ)^2+2*n) ≤ bill*(177/250:ℝ)^k+0 := by
    let q := (177/250:ℝ)^k
    have qPos : 0≤q := by dsimp [q]; positivity
    have room : (k:ℝ)+p k+t k≤(P:ℝ)+T := by exact_mod_cast geometry k hk
    have reduce1 : linear (p k) (t k)≤linear P T*q := by
      apply power_le_run_end
      push_cast
      linarith only [room,Nat.cast_nonneg (α:=ℝ) k]
    have power2 := power_le_run_end (current:=((4*(2*((t k:ℤ)+p k))-a:ℤ):ℝ)/4)
      (last:=((4*(2*((T:ℤ)+P))-a:ℤ):ℝ)/4) (distance:=k) (by
        push_cast
        linarith only [room,Nat.cast_nonneg (α:=ℝ) k])
    have reduce2 : quadratic (p k) (t k)≤quadratic P T*q := by
      simpa only [quadratic,binaryPower,mul_assoc] using
        mul_le_mul_of_nonneg_left power2 (by norm_num : (0:ℝ)≤200/99)
    have decay : min (linear (p k) (t k)) (quadratic (p k) (t k)) ≤ min (linear P T) (quadratic P T)*q := by
      rw [min_mul_of_nonneg _ _ qPos]
      exact min_le_min reduce1 reduce2
    calc
      _ ≤ density*min (linear (p k) (t k)) (quadratic (p k) (t k)) := direct_normalized hn height
        (M k) (B k) w c (mbox k hk) (bbox k hk) (mw k hk) (bc k hk) (mcount k hk) (bcount k hk)
      _ ≤ density*(min (linear P T) (quadratic P T)*q) := mul_le_mul_of_nonneg_left decay densityPos
      _ = density*min (linear P T) (quadratic P T)*q := by ring
      _ ≤ _ := by simpa only [add_zero] using mul_le_mul_of_nonneg_right endQuoted qPos
  simpa only [mul_zero,add_zero] using run_sum_le (by norm_num : (177/250:ℝ)≠1) fee

#print axioms direct_run_sum

end OppermannP2.D9CoarseProfile
