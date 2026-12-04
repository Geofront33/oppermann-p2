module

public import LegendreP2.MainTerm

@[expose] public section

namespace LegendreP2.NestedModel
open Finset
noncomputable section

def u : ℚ := 31/250
def G : ℚ := 11/20
def beta : ℚ := 14/29
def b : ℚ := 263/125
def tau := 2*beta-G
def v := 1/b
def r (t : ℚ) := (min G (2*beta-t)-t)/u
def scale : ℕ := 10^12

def taylor (t : ℚ) := ∑ j ∈ range 11, t^j/(j.factorial:ℚ)
def damping (t : ℚ) := (taylor (max 0 (t-2)))⁻¹

def terms (k : ℕ) : ℚ×ℚ :=
  let (left,right) := if k < 1024 then (u,tau) else (tau,v)
  let step := (right-left)/1024
  let i := left+(k%1024:ℕ)*step
  let j := i+step
  let ri := r i
  let rj := r j
  let mass := step/i + 5/(i*8900)^3
  (mass*(1-b*i)*(1+max 0 (ri-3)^2/4)/ri,
   mass*(1-b*i)*min 1 (3/rj)*damping rj/min 1 rj)

def rounded (k : ℕ) : ℤ × ℤ := (⌈(terms k).1*scale⌉,⌈(terms k).2*scale⌉)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

-- Balanced summation prevents the proof term from recursing through 2048
-- rationals with a constantly increasing common denominator.
def sumBins (f : ℕ → ℤ) (k : ℕ) : ℕ → ℤ
  | 0 => f k
  | j+1 => sumBins f k j + sumBins f (k+2^j) j

theorem binary_sum (f : ℕ → ℤ) (j k : ℕ) :
    sumBins f k j = ∑ i ∈ range (2^j), f (k+i) := by
  induction j generalizing k with
  | zero => simp [sumBins]
  | succ j ih =>
    rw [sumBins, pow_succ, Nat.mul_two, Finset.sum_range_add, ih, ih]
    simp only [Nat.add_assoc]

theorem certificate : sumBins (fun k => (rounded k).1) 0 11 = 246149167683 ∧
    sumBins (fun k => (rounded k).2) 0 11 = 316603132518 := by decide +kernel

private theorem rounded_bounds (k : ℕ) :
    (terms k).1 ≤ ((rounded k).1:ℚ)/scale ∧ (terms k).2 ≤ ((rounded k).2:ℚ)/scale := by
  have h : (0:ℚ) < scale := by norm_num [scale]
  exact ⟨(le_div_iff₀ h).mpr (Int.le_ceil _), (le_div_iff₀ h).mpr (Int.le_ceil _)⟩

/-- The two 1024-bin sums in the infinite-tail model with a certified absolute
    rounding allowance of at most 10⁻¹² per bin. -/
theorem model_sums : (∑ k ∈ range 2048,(terms k).1) < (0.246150:ℚ) ∧
    (∑ k ∈ range 2048,(terms k).2) < (0.316605:ℚ) := by
  have cert := certificate
  simp only [binary_sum, zero_add] at cert
  change (∑ i ∈ range 2048, (rounded i).1) = _ ∧ (∑ i ∈ range 2048, (rounded i).2) = _ at cert
  have h₁ := Finset.sum_le_sum (s := range 2048) (fun k _ => (rounded_bounds k).1)
  have h₂ := Finset.sum_le_sum (s := range 2048) (fun k _ => (rounded_bounds k).2)
  rw [←Finset.sum_div, ←Int.cast_sum, cert.1] at h₁
  rw [←Finset.sum_div, ←Int.cast_sum, cert.2] at h₂
  exact ⟨h₁.trans_lt (by norm_num [scale]),h₂.trans_lt (by norm_num [scale])⟩

/-- For the real damping function the rational degree-ten reciprocal Taylor
    approximation is an upper bound, including t ≤ 2. -/
theorem damping_upper (t : ℚ) :
    Real.exp (-max 0 ((t:ℝ)-2)) ≤ (damping t:ℝ) := by
  let x := max 0 ((t:ℝ)-2)
  have hx : 0 ≤ x := le_max_left .. 
  have h := Real.sum_le_exp_of_nonneg hx 11
  have pos : (0:ℝ) < (taylor (max 0 (t-2)):ℝ) := by
    have rat : (0:ℚ) < taylor (max 0 (t-2)) := by
      unfold taylor
      apply Finset.sum_pos' (fun j _ => by positivity)
      exact ⟨0, by decide, by norm_num⟩
    exact_mod_cast rat
  rw [damping, Rat.cast_inv, Real.exp_neg]
  apply inv_anti₀ pos
  simpa [taylor,x] using h

/-- The numerical model margin after both small-sieve losses, damping and
    exponential normalization, in the notation of the nested chapter. -/
theorem net_margin {C q w : ℝ} (hc : 3.562 ≤ C) (hq : q ≤ 0.246150) (hw : w ≤ 0.316605) :
    let s := (0.55:ℝ)/0.124
    0.00210 < C*((3-2.104)*Real.log (s-1)/s-1.000001*q)
      -0.00012*((3-2.104)*110*(3/s)*Real.exp (2-s)+1.000001*109*w)
      -(3-2.104)*1.21*0.002784-0.91*0.001405 := by
  dsimp only
  have lg := (MainTerm.log_bounds (213/62) (12341577/10000000) 2 25 (by norm_num)
    (by decide +kernel) (by decide +kernel)).1
  have expo : Real.exp (2 - (0.55:ℝ)/0.124) ≤ 0.088 := by
    rw [show 2-(0.55:ℝ)/0.124 = -(151/62:ℝ) by norm_num, Real.exp_neg, ←one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have h := Real.sum_le_exp_of_nonneg (x := (151/62:ℝ)) (by norm_num) 9
    norm_num [Finset.sum_range_succ,Nat.factorial_succ] at h
    linarith
  push_cast at lg
  rw [show (0.55:ℝ)/0.124-1 = 213/62 by norm_num]
  let A : ℝ := (3-2.104)/((0.55:ℝ)/0.124)
  let F : ℝ := A * Real.log (213/62) - 1.000001*q
  let F₀ : ℝ := A*(12341577/10000000)-1.000001*0.246150
  have af : 0 ≤ A := by norm_num [A]
  have floorF : F₀ ≤ F := sub_le_sub
    (mul_le_mul_of_nonneg_left lg.le af) (mul_le_mul_of_nonneg_left hq (by norm_num))
  have posF : 0 ≤ F₀ := by norm_num [F₀,A]
  have main := mul_le_mul hc floorF posF (by linarith : 0 ≤ C)
  let D : ℝ := (3-2.104)*110*(3/((0.55:ℝ)/0.124))
  have loss := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left expo (by norm_num [D] : 0 ≤ D))
    (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 1.000001*109)))
    (by norm_num : (0:ℝ) ≤ 0.00012)
  have hpos : (0.00210:ℝ) < 3.562*F₀-0.00012*(D*0.088+1.000001*109*0.316605)
      -(3-2.104)*1.21*0.002784-0.91*0.001405 := by norm_num [F₀,A,D]
  apply hpos.trans_le
  apply sub_le_sub_right
  apply sub_le_sub_right
  apply sub_le_sub _ loss
  convert main using 1
  dsimp [F,A]
  ring

end
end LegendreP2.NestedModel
