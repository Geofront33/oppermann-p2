import OppermannP2.Analytic.AdaptiveD9SharpSpatial
import OppermannP2.Analytic.D8SelbergCofactor
import OppermannP2.Analytic.D8TripleProducts

/-! A uniform upper bound for the weighted mass of distinct triple products. -/

namespace OppermannP2.D8SameBitTriples

open Finset Real LegendreP2
open BlockSieve (V V_pos)
open HalfTable (quarterPrefix halfTableVolume)
open BrunBudget (binaryPower)
open LegendreP2.DyadicPrimeMass (Theta4 boundary)
open private score_to_sqrt from OppermannP2.Analytic.BrunBudgetGeometry

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 260000

private theorem scale_room {n a p : ℕ} (height : 2^a ≤ (n^2+2*n)^4) (room : 32*p+96 ≤ a) :
    (2:ℝ)^(4*p:ℕ) ≤ sqrt ((n:ℝ)^2+2*n)/4096 := by
  have roomReal : ((4*p+12:ℕ):ℝ) ≤ (a:ℝ)/8 := by
    have rr : ((32*p+96:ℕ):ℝ) ≤ a := by exact_mod_cast room
    push_cast at rr ⊢
    linarith
  have powBound := (rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)) roomReal).trans
    (score_to_sqrt n a height)
  rw [rpow_natCast,pow_add] at powBound
  norm_num at powBound
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<4096)).2 powBound

private theorem log_weight {Z p : ℕ} (theta : Theta4) (zlo : 192 ≤ Z) (plo : 48 ≤ p) :
    (Real.log (((2^(p/2):ℕ):ℝ)+1))⁻¹ ≤ (147:ℝ)/40*(Z/(4*(p:ℝ)))*V (quarterPrefix Z) := by
  let k := p/2
  let D := (2:ℕ)^k
  let volume := V (quarterPrefix Z)
  let ratio := (Z:ℝ)/(4*p)
  have vp : 0 < volume := V_pos (fun _ h => (HalfTable.mem_quarterPrefix.mp h).1)
  have pp : (0:ℝ) < p := by exact_mod_cast (by omega : 0<p)
  have kp : (0:ℝ) < k := by exact_mod_cast (by dsimp [k]; omega : 0<k)
  have dn : (0:ℝ) < D := by exact_mod_cast Nat.pow_pos (by decide : 0 < (2:ℕ))
  have ll : log (D:ℝ) ≤ log ((D:ℝ)+1) := log_le_log dn (by linarith)
  have logD : log (D:ℝ) = k*log 2 := by simp [D,Real.log_pow]
  have lpos : 0 < log ((D:ℝ)+1) := by
    rw [logD] at ll
    exact (mul_pos kp (log_pos (by norm_num))).trans_le ll
  have base : (2:ℝ)^22 ≤ boundary Z := by
    rw [←rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by
      have h : (192:ℝ) ≤ Z := by exact_mod_cast zlo
      norm_num
      linarith)
  have dens := AdaptiveD9SharpSpatial.density_set_sharp theta base (quarterPrefix Z)
    (fun q h => ⟨(HalfTable.mem_quarterPrefix.mp h).1,(HalfTable.mem_quarterPrefix.mp h).2.le⟩)
  have logZ : log (boundary Z) = (Z:ℝ)/4*log 2 := by
    unfold boundary
    rw [log_rpow (by norm_num)]
  have span : (24:ℝ)*p ≤ 49*k := by
    exact_mod_cast (by dsimp [k]; omega : 24*p ≤ 49*k)
  have fraction : (24/49:ℝ) ≤ k/(p:ℝ) := by
    apply (le_div_iff₀ pp).2
    linarith only [span]
  have multiplier : (0:ℝ) ≤ (147/40)*ratio*volume := by
    dsimp [ratio]
    positivity
  change (Real.log ((D:ℝ)+1))⁻¹ ≤ (147/40)*ratio*volume
  rw [←one_div]
  apply (div_le_iff₀ lpos).2
  calc
    1 ≤ (147/40:ℝ)*(24/49)*0.56088 := by norm_num
    _ ≤ (147/40)*(k/(p:ℝ))*(volume*log (boundary Z)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left fraction (by norm_num)) dens.le (by norm_num)
        (by positivity)
    _ = (147/40)*ratio*volume*log (D:ℝ) := by
      rw [logD,logZ]
      dsimp [ratio]
      ring
    _ ≤ (147/40)*ratio*volume*log ((D:ℝ)+1) := mul_le_mul_of_nonneg_left ll multiplier

/-- At the low D9 heights the triple correction costs at most 3.8 times the
cubic prime mass, with the cutoff ratio included and no sieve-table input. -/
theorem triple_cofactor_upper (theta : Theta4) {n A a Z p : ℕ}
    (hn : 40001 ≤ n) (height : 2^a ≤ (n^2+2*n)^4) (room : 32*p+96 ≤ a)
    (zlo : 192 ≤ Z) (plo : 48 ≤ p) (phi : p ≤ 63)
    {B : Finset ℕ} (box : B ⊆ (Ico (2^p) (2*2^p)).filter Nat.Prime)
    {u : ℝ} (mass : ∑ q∈B, (q:ℝ)⁻¹ ≤ u) (massCap : 1/(p:ℝ) ≤ u) :
    ∑ m∈tripleProducts B, SieveMass.cofactorMass n A m (boundary (4*p)) ≤
      (19:ℝ)/5*((Z:ℝ)/(4*p))*halfTableVolume n Z*(u^3/6) := by
  let T := tripleProducts B
  let D := (2:ℕ)^(p/2)
  let W := halfTableVolume n Z
  let U := u^3/6
  let ratio := (Z:ℝ)/(4*p)
  have prime : ∀ q∈B, Nat.Prime q := fun q h => (mem_filter.mp (box h)).2
  have dpos : 0 < D := Nat.pow_pos (by decide)
  have dpow : D^2 ≤ 2^p := by
    dsimp [D]
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have drpow : (D:ℝ)^2 ≤ (2:ℝ)^p := by exact_mod_cast dpow
  have large (q : ℕ) (hq : Nat.Prime q) (cut : q ≤ D^2) : (q:ℝ) < boundary (4*p) := by
    have strict : q < 2^p := lt_of_le_of_ne (cut.trans dpow) (fun h =>
      (show p ≠ 1 by omega) ((h ▸ hq).eq_one_of_pow))
    unfold boundary
    have eq : ((4*p:ℕ):ℝ)/4 = (p:ℝ) := by push_cast; ring
    rw [eq,rpow_natCast]
    exact_mod_cast strict
  have raw := sum_le_sum (s:=T) (fun q h => selberg_cofactor_upper
    (A:=A) (D:=D) (by omega : 2 ≤ n) (tripleProducts_pos prime h) dpos large)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at raw
  have up : 0 < u := (by positivity : (0:ℝ)<1/(p:ℝ)).trans_le massCap
  have un : 0 ≤ U := by dsimp [U]; positivity
  have wm : 0 ≤ W := by
    unfold W halfTableVolume
    exact mul_nonneg (Nat.cast_nonneg _) (V_pos (fun _ h => (HalfTable.mem_quarterPrefix.mp h).1)).le
  have harmonicMass : ∑ q∈T, (q:ℝ)⁻¹ ≤ U := (tripleProducts_mass prime).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) mass 3) (by norm_num))
  have sum_le : ∑ q∈T, ((halfRadius n:ℝ)/q)/log ((D:ℝ)+1) ≤ (147/40)*ratio*W*U := by
    simp only [div_eq_mul_inv,←mul_sum,←sum_mul]
    have ln : 0 ≤ (log ((D:ℝ)+1))⁻¹ := by
      apply inv_nonneg.mpr
      apply log_nonneg
      linarith [Nat.cast_nonneg (α:=ℝ) D]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left harmonicMass (Nat.cast_nonneg _)) ln).trans ?_
    refine (mul_le_mul_of_nonneg_left (log_weight theta zlo plo) (by positivity : 0 ≤ (halfRadius n:ℝ)*U)).trans_eq ?_
    dsimp [W, halfTableVolume]
    ring
  have count := tripleProducts_card theta (by omega : 40 ≤ p) box
  have rho : (1001:ℝ)/(690*(p:ℝ)) ≤ (1001/690)*u := by
    convert mul_le_mul_of_nonneg_left massCap (by norm_num : (0:ℝ)≤1001/690) using 1
    ring
  have spatial : (T.card:ℝ)*(D:ℝ)^2 ≤ (1001/690:ℝ)^3*U*(2:ℝ)^(4*p:ℕ) := by
    refine (mul_le_mul count drpow (by positivity) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right rho (by positivity : 0 ≤ (2:ℝ)^p)) 3) (by norm_num))
      (by positivity : 0 ≤ (2:ℝ)^p)).trans_eq ?_
    dsimp [U]
    rw [show 4*p=p*3+p by omega,pow_add,pow_mul]
    ring
  have decay := (scale_room height room).trans
    (div_le_div_of_nonneg_right (AdaptiveD9SharpSpatial.normalization theta hn (by omega : 88 ≤ Z)) (by norm_num))
  have coefficient : (1001/690:ℝ)^3*(309/500)*Z/4096 ≤ ratio/8 := by
    have pp : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have p63 : (p:ℝ) ≤ 63 := by exact_mod_cast phi
    unfold ratio
    rw [div_div]
    apply (le_div_iff₀ (by positivity : 0 < (4*(p:ℝ))*8)).2
    have constant : (1001/690:ℝ)^3*(309/500)/4096*((4*(p:ℝ))*8) ≤ 1 := by
      linarith only [p63]
    calc
      _ = ((1001/690:ℝ)^3*(309/500)/4096*((4*(p:ℝ))*8))*Z := by ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right constant (Nat.cast_nonneg (α:=ℝ) Z)]
  have small : (T.card:ℝ)*(D:ℝ)^2 ≤ (ratio/8)*W*U := by
    refine spatial.trans ((mul_le_mul_of_nonneg_left decay (by positivity : 0 ≤ (1001/690:ℝ)^3*U)).trans ?_)
    dsimp only [W]
    calc
      _ = ((1001/690:ℝ)^3*(309/500)*Z/4096)*halfTableVolume n Z*U := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coefficient wm) un
  calc
    _ ≤ (147/40)*ratio*W*U + (ratio/8)*W*U := raw.trans (add_le_add sum_le small)
    _ = _ := by change _ = (19/5)*ratio*W*U; ring

#print axioms triple_cofactor_upper

end
end OppermannP2.D8SameBitTriples
