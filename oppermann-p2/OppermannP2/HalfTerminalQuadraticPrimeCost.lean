import OppermannP2.Analytic.JointDusart
import LegendreP2.MarkBuckets
import LegendreP2.TriangleBounds

/-! Summation by parts with separate outward-rounded endpoint errors for the terminal fees. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2.Cutpoints LegendreP2.MarkBuckets
open LegendreP2.DusartReduction (D tolerance mertens)
open LegendreP2.DyadicPrimeMass (log_bounds)
open LegendreP2.Elementary (up)
open LegendreP2.FiniteTriangle (up_real)
open LegendreP2.PrimeMass (bin_eq)

set_option maxRecDepth 10000

private theorem abel_identity (w E : ℕ → ℝ) (K : ℕ) :
    (∑ k ∈ range K,w k*(E (k+1)-E k)) =
      (∑ k ∈ range K,(w k-w (k+1))*E (k+1)) + w K*E K-w 0*E 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ,sum_range_succ,ih]
    ring

private theorem abel_bound (w E err : ℕ → ℝ) (K : ℕ)
    (hasEnd : w K=0) (head : 0≤w 0) (endpoint : ∀ k ≤ K,|E k|≤err k) :
    (∑ k ∈ range K,w k*(E (k+1)-E k)) ≤
      (∑ k ∈ range K,|w k-w (k+1)| * err (k+1)) + w 0*err 0 := by
  have terms : (∑ k ∈ range K,(w k-w (k+1))*E (k+1)) ≤
      ∑ k ∈ range K,|w k-w (k+1)| * err (k+1) := by
    apply sum_le_sum
    intro k hk
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (endpoint _ (by simpa using mem_range.mp hk)) (abs_nonneg _))
  have first := mul_le_mul_of_nonneg_left (neg_le_abs (E 0) |>.trans (endpoint 0 (Nat.zero_le _))) head
  rw [abel_identity,hasEnd]
  linarith only [terms,first]

def incNumerator (k : ℕ) : ℕ := 6*k*k-3*k+2

def incDenominator (k : ℕ) : ℕ := 6*k^3

def endpointNumerator : ℕ := (128*100000)^3

def endpointDenominator (k : ℕ) : ℕ := 5*(69314*k)^3

def suffixAt (a K errorScale : ℕ) (f : ℕ → ℕ) : ℕ :=
  let w := fun k => if k<K then f (a+k) else 0
  (∑ k ∈ range K,(up (w k*incNumerator (a+k)) (incDenominator (a+k))
    + up ((Int.natAbs ((w k:ℤ)-w (k+1)))*(errorScale*endpointNumerator)) (endpointDenominator (a+k+1))))
  + up (w 0*(errorScale*endpointNumerator)) (endpointDenominator a)

abbrev suffixFrom (a K : ℕ) (f : ℕ → ℕ) := suffixAt a K 1 f

abbrev suffixWord := suffixFrom 3200

private theorem inc_bound {k : ℕ} (hk : 0<k) :
    Real.log (1+1/(k:ℝ)) ≤ (incNumerator k:ℝ)/incDenominator k := by
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  have order : 3*k≤6*k*k := calc
    3*k ≤ 6*k := by omega
    _ = 6*k*1 := (Nat.mul_one _).symm
    _ ≤ 6*k*k := Nat.mul_le_mul_left _ hk
  have comparison := (log_bounds (show (0:ℝ)≤1/k by positivity)).2
  convert comparison using 1
  unfold incNumerator incDenominator
  rw [Nat.cast_add,Nat.cast_sub order]
  push_cast
  field_simp
  ring

private theorem endpoint_bound {k : ℕ} (hk : 0<k) :
    tolerance (edge (k:ℕ)) ≤ (endpointNumerator:ℝ)/endpointDenominator k := by
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  have comp : (69314:ℝ)/100000*(k/128) ≤ Real.log (edge (k:ℕ)) := by
    rw [edge,Real.log_rpow (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_right
      (by linarith only [Real.log_two_gt_d9] : (69314:ℝ)/100000 ≤ Real.log 2) (by positivity : 0≤(k:ℝ)/128)]
  have bound := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1/5)
    (by positivity : (0:ℝ) < (69314/100000*(k/128))^3) (pow_le_pow_left₀ (by positivity) comp 3)
  unfold tolerance
  apply bound.trans_eq
  unfold endpointNumerator endpointDenominator
  push_cast
  field_simp
  ring

private theorem edge_loglog {k : ℕ} (hk : 0<k) :
    Real.log (Real.log (edge (k:ℕ))) = Real.log k - Real.log 128 + Real.log (Real.log 2) := by
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  rw [edge,Real.log_rpow (by norm_num),Real.log_mul (by positivity) (by positivity),
    Real.log_div kp.ne' (by norm_num)]

private theorem edge_mono : Monotone edge := fun _ _ h =>
  Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right h (by norm_num))

/-- All integer divisions and the total variation in the C++ suffix calculation are outward. -/
theorem suffixAt_sound (a K errorScale : ℕ) (f : ℕ → ℕ) (large : 3200 ≤ a)
    (estimate : ∀ x,edge (a:ℕ) ≤ x →
      |D x-mertens| ≤ (errorScale:ℝ)*tolerance x) :
    (∑ k ∈ range K,(f (a+k):ℝ) * (∑ p ∈ bucket (a+k) (a+k+1),(1:ℝ)/p)) ≤
      suffixAt a K errorScale f := by
  have aPos : 0<a := by omega
  let w₀ : ℕ → ℕ := fun k => if k<K then f (a+k) else 0
  let w : ℕ → ℝ := fun k => w₀ k
  let E : ℕ → ℝ := fun k => D (edge ((a+k:ℕ):ℝ))-mertens
  let err : ℕ → ℝ := fun k => ((errorScale*endpointNumerator:ℕ):ℝ)/endpointDenominator (a+k)
  let M : ℕ → ℝ := fun k => (incNumerator (a+k):ℝ)/incDenominator (a+k)
  have w_nn (k : ℕ) : 0≤w k := Nat.cast_nonneg _
  have ep (k : ℕ) : |E k|≤err k := by
    dsimp only [E,err]
    have order : (a:ℝ) ≤ ((a+k:ℕ):ℝ) := by exact_mod_cast (Nat.le_add_right a k)
    refine (estimate _ (edge_mono order)).trans ?_
    have h := mul_le_mul_of_nonneg_left (endpoint_bound (show 0<a+k by omega))
      (Nat.cast_nonneg (α:=ℝ) errorScale)
    simpa only [Nat.cast_mul,mul_div_assoc] using h
  have variation := abel_bound w E err K (by simp [w,w₀]) (w_nn 0) (fun k _ => ep k)
  have exactBin (k : ℕ) : (∑ p ∈ bucket (a+k) (a+k+1),(1:ℝ)/p) =
      E (k+1)-E k+Real.log (1+1/(a+k:ℕ)) := by
    rw [bucket_eq _ _ (by omega) (by omega),bin_eq (Nat.floor_mono (edge_mono (by push_cast; linarith)))]
    unfold E D
    rw [edge_loglog (by omega),edge_loglog (by omega)]
    have kp : 0<((a+k:ℕ):ℝ) := by exact_mod_cast (show 0<a+k by omega)
    have ks : 0<((a+(k+1):ℕ):ℝ) := by exact_mod_cast (show 0<a+(k+1) by omega)
    have ratio : ((a+(k+1):ℕ):ℝ)/(a+k:ℕ) = 1+1/(a+k:ℕ) := by
      field_simp
      push_cast
      ring
    rw [← ratio,Real.log_div ks.ne' kp.ne']
    simp only [Nat.add_assoc]
    ring
  calc
    _ = (∑ k ∈ range K,w k*(E (k+1)-E k)) +
        ∑ k ∈ range K,w k*Real.log (1+1/(a+k:ℕ)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro k hk
      rw [exactBin,mul_add]
      simp [w,w₀,mem_range.mp hk]
    _ ≤ ((∑ k ∈ range K,|w k-w (k+1)| * err (k+1)) + w 0*err 0) +
        ∑ k ∈ range K,w k*M k := add_le_add variation (sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (inc_bound (by omega)) (w_nn k))
    _ = (∑ k ∈ range K,(w k*M k+|w k-w (k+1)| * err (k+1))) + w 0*err 0 := by
      rw [sum_add_distrib]
      ring
    _ ≤ _ := by
      unfold suffixAt
      push_cast
      apply add_le_add _ _
      · apply sum_le_sum
        intro k _
        apply add_le_add
        · have h := up_real (w₀ k*incNumerator (a+k)) (incDenominator (a+k))
            (by unfold incDenominator; positivity)
          simp only [Nat.cast_mul,mul_div_assoc] at h
          exact h
        · have h := up_real (Int.natAbs ((w₀ k:ℤ)-w₀ (k+1))*(errorScale*endpointNumerator))
            (endpointDenominator (a+k+1)) (by unfold endpointDenominator; positivity)
          have castAbs : (Int.natAbs ((w₀ k:ℤ)-w₀ (k+1)):ℝ) = |w k-w (k+1)| := by
            rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
          rw [Nat.cast_mul,castAbs] at h
          have errValue : err (k+1) = ((errorScale*endpointNumerator:ℕ):ℝ)/endpointDenominator (a+k+1) := by
            unfold err
            rw [Nat.add_assoc]
          rw [errValue,←mul_div_assoc]
          simpa only [w₀,apply_ite,Int.natCast_zero] using h
      · have h := up_real (w₀ 0*(errorScale*endpointNumerator)) (endpointDenominator a)
          (by unfold endpointDenominator; positivity)
        simpa only [Nat.cast_mul,mul_div_assoc,Nat.add_zero,w,w₀,err] using h

theorem suffixFrom_sound (a K : ℕ) (f : ℕ → ℕ) (large : 3200 ≤ a)
    (estimate : ∀ x,JointDusart.lowerHeight ≤ x → |D x-mertens| ≤ tolerance x) :
    (∑ k ∈ range K,(f (a+k):ℝ) * (∑ p ∈ bucket (a+k) (a+k+1),(1:ℝ)/p)) ≤
      suffixFrom a K f := by
  apply suffixAt_sound a K 1 f large
  intro x lower
  have start : edge 3200 = JointDusart.lowerHeight := by
    norm_num [edge,JointDusart.lowerHeight,show (3200:ℝ)/128=(25:ℕ) by norm_num,Real.rpow_natCast]
  have order : (3200:ℝ) ≤ a := by exact_mod_cast large
  have base : JointDusart.lowerHeight ≤ x := (start ▸ edge_mono order).trans lower
  simpa only [Nat.cast_one,one_mul] using estimate x base

theorem suffixWord_sound (K : ℕ) (f : ℕ → ℕ)
    (estimate : ∀ x,JointDusart.lowerHeight ≤ x → |D x-mertens| ≤ tolerance x) :
    (∑ k ∈ range K,(f (3200+k):ℝ) * (∑ p ∈ bucket (3200+k) (3200+k+1),(1:ℝ)/p)) ≤
      suffixWord K f :=
  suffixFrom_sound 3200 K f le_rfl estimate

theorem suffixFrom_of_theta (root : ExplicitPrimeEstimates.ThetaRoot) (tail : JointDusart.TailTheta)
    (a K : ℕ) (f : ℕ → ℕ) (large : 3200 ≤ a) :
    (∑ k ∈ range K,(f (a+k):ℝ) * (∑ p ∈ bucket (a+k) (a+k+1),(1:ℝ)/p)) ≤
      suffixFrom a K f :=
  suffixFrom_sound a K f large (JointDusart.reciprocal_estimate_25 root tail)

theorem suffixWord_of_theta (root : ExplicitPrimeEstimates.ThetaRoot) (tail : JointDusart.TailTheta)
    (K : ℕ) (f : ℕ → ℕ) :
    (∑ k ∈ range K,(f (3200+k):ℝ) * (∑ p ∈ bucket (3200+k) (3200+k+1),(1:ℝ)/p)) ≤
      suffixWord K f :=
  suffixWord_sound K f (JointDusart.reciprocal_estimate_25 root tail)

#print axioms suffixWord_sound
#print axioms suffixWord_of_theta

end OppermannP2.HalfTerminalQuadratic
