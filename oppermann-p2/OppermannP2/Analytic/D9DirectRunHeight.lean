import OppermannP2.Analytic.D9DirectRun
import OppermannP2.Analytic.BrunHeightDecay

/-! Carry an entire D5 run from its archived quarter score to a later one. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget

private theorem power_le_height_run_end {current last shift : ℝ} {distance : ℕ}
    (drop : current ≤ shift+last-(distance:ℝ)/2) :
    binaryPower current ≤ binaryPower shift*binaryPower last*(177/250:ℝ)^distance := by
  unfold binaryPower
  rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact power_le_run_end drop

/-- The modulus decay and the height decay can both be charged to one
outward-rounded D5 word at the end of a run. -/
theorem direct_run_sum_height {n A P T a₀ a count : ℕ} (hn : 1999≤n) (later : a₀≤a)
    (height : (2:ℕ)^a≤(n^2+2*n)^4) (p t : ℕ→ℕ) (geometry : ∀ k<count, k+p k+t k≤P+T)
    (M B : ℕ→Finset ℕ) (w c : ℕ→ℝ)
    (mbox : ∀ k<count, M k⊆Ico (2^(t k)) (2*2^(t k)))
    (bbox : ∀ k<count, B k⊆Ico (2^(p k)) (2*2^(p k)))
    (mw : ∀ k<count, ∀ m∈M k, |w m|≤1) (bc : ∀ k<count, ∀ d∈B k, |c d|≤1)
    {rho tau first second : ℕ} (mcount : ∀ k<count, ((M k).card:ℝ)≤value tau*(2:ℝ)^(t k))
    (bcount : ∀ k<count, ((B k).card:ℝ)≤value rho*(2:ℝ)^(p k))
    (firstPower : PowerWord (8*((T:ℤ)+P)-a₀) 8 first)
    (secondPower : PowerWord (4*(2*((T:ℤ)+P))-a₀) 4 second) :
    (∑ k∈range count, |halfTentRectangle n A (M k) (B k) w c|/sqrt ((n:ℝ)^2+2*n)) ≤
      heightDecay a₀ a*value (directWord rho tau first second)*((1-(177/250:ℝ)^count)/(1-177/250)) := by
  let linear (x y b : ℕ) := binaryPower (((8*((y:ℤ)+x)-b:ℤ):ℝ)/8)
  let quadratic (x y b : ℕ) := (200/99:ℝ)*binaryPower (((4*(2*((y:ℤ)+x))-b:ℤ):ℝ)/4)
  let density := value (productWord rho tau)
  let bill := value (directWord rho tau first second)
  let g := heightDecay a₀ a
  have gn : 0≤g := (heightDecay_pos a₀ a).le
  have densityPos : 0≤density := by unfold density value; positivity
  have ordered : (a₀:ℝ)≤a := Nat.cast_le.mpr later
  have endQuoted : density*min (linear P T a₀) (quadratic P T a₀)≤bill :=
    direct_word_bound firstPower secondPower
  have fee (k : ℕ) (hk : k<count) :
      |halfTentRectangle n A (M k) (B k) w c|/sqrt ((n:ℝ)^2+2*n) ≤ (g*bill)*(177/250:ℝ)^k+0 := by
    let q := (177/250:ℝ)^k
    have qn : 0≤q := by dsimp [q]; positivity
    have room : (k:ℝ)+p k+t k≤(P:ℝ)+T := by exact_mod_cast geometry k hk
    have reduce1 : linear (p k) (t k) a≤g*linear P T a₀*q := by
      dsimp [linear,g,heightDecay,q]
      apply power_le_height_run_end
      push_cast
      linarith only [room,ordered,Nat.cast_nonneg (α:=ℝ) k]
    have power2 := power_le_height_run_end (current:=((4*(2*((t k:ℤ)+p k))-a:ℤ):ℝ)/4)
      (last:=((4*(2*((T:ℤ)+P))-a₀:ℤ):ℝ)/4) (shift:=-3*((a:ℝ)-a₀)/32) (distance:=k) (by
        push_cast
        linarith only [room,ordered,Nat.cast_nonneg (α:=ℝ) k])
    have reduce2 : quadratic (p k) (t k) a≤g*quadratic P T a₀*q :=
      (mul_le_mul_of_nonneg_left power2 (by norm_num : (0:ℝ)≤200/99)).trans_eq (by
        dsimp [quadratic,g,heightDecay,q]
        ring)
    have decay : min (linear (p k) (t k) a) (quadratic (p k) (t k) a) ≤
        (g*min (linear P T a₀) (quadratic P T a₀))*q := by
      rw [mul_min_of_nonneg _ _ gn,min_mul_of_nonneg _ _ qn]
      exact min_le_min reduce1 reduce2
    calc
      _ ≤ density*min (linear (p k) (t k) a) (quadratic (p k) (t k) a) := direct_normalized hn height
        (M k) (B k) w c (mbox k hk) (bbox k hk) (mw k hk) (bc k hk) (mcount k hk) (bcount k hk)
      _ ≤ density*((g*min (linear P T a₀) (quadratic P T a₀))*q) := mul_le_mul_of_nonneg_left decay densityPos
      _ = (g*(density*min (linear P T a₀) (quadratic P T a₀)))*q := by ring
      _ ≤ _ := by
        simpa only [add_zero] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left endQuoted gn) qn
  simpa only [mul_zero,add_zero] using run_sum_le (by norm_num : (177/250:ℝ)≠1) fee

#print axioms direct_run_sum_height

end OppermannP2.D9CoarseProfile
