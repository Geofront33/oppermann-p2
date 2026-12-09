import WeightedOddEnergyTensor
import ShiftedIdentityMoments
import MonotoneAreaSum
import Batteries.Tactic.OpenPrivate

/-! Normalize the actual long norm before summing the diagonal by area. -/

namespace OppermannP2.WeightedAreaDiagonal

open Finset Real
open LegendreP2.FullScore (Cell)
open PrefixCrossedMomentsAudit (dyad G)
open private reciprocal_ray from ShiftedIdentityMoments
open private dyad_pos dyad_inv dyad_add dyad_rpow cast_axis from
  OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit

noncomputable section

def price (P N : ℕ) (r E : ℝ) : ℝ :=
  let Q := ((2*P:ℕ):ℝ)*N/r
  r/2*(6.27*WeightedOddBlock.diagonalBase P N E*WeightedOddTent.cutoffRoot N (1+5*Q)*
    Q^(1/2:ℝ)*min 1 (((11/5:ℝ)*Q)^(3/2:ℝ)))

def clipBound (a h : ℝ) : ℝ :=
  min 1 (((11/5:ℝ)/0.4949)^(3/2:ℝ)*dyad ((3/2:ℝ)*(a-h/2)))

def rootBound (i a h : ℝ) : ℝ :=
  sqrt (3.8+0.481*min ((a-i)*log 2) (2.81+max 0 (a-h/2)*log 2))

private theorem diag_product (P N : ℕ) {r E : ℝ} (hp : 0 < P) (hn : 0 < N)
    (rp : 0 < r) (E0 : 0 ≤ E) :
    let M := ((2*P:ℕ):ℝ)
    let Q := M*N/r
    r/2*6.27*WeightedOddBlock.diagonalBase P N E*sqrt Q =
      r*(6.27/8)*sqrt (1/2:ℝ)*sqrt M*sqrt (4*M*E)*(sqrt r)⁻¹ := by
  intro M Q
  have pp : 0 < (P:ℝ) := by exact_mod_cast hp
  have np : 0 < (N:ℝ) := by exact_mod_cast hn
  have mEq : M = 2*(P:ℝ) := by unfold M; push_cast; rfl
  have mp : 0 < M := by rw [mEq]; positivity
  have q0 : 0 ≤ Q := by unfold Q; positivity
  have d0 : 0 ≤ E*(P:ℝ)/(4*(N:ℝ)) := by positivity
  have s0 : 0 ≤ 4*M*E := by positivity
  have wp : 0 ≤ r/2*6.27*WeightedOddBlock.diagonalBase P N E*sqrt Q := by
    unfold WeightedOddBlock.diagonalBase
    positivity
  have v0 : 0 ≤ r*(6.27/8)*sqrt (1/2:ℝ)*sqrt M*sqrt (4*M*E)*(sqrt r)⁻¹ := by positivity
  have sexpr : (r/2*6.27*WeightedOddBlock.diagonalBase P N E*sqrt Q)^2 =
      (r*(6.27/8)*sqrt (1/2:ℝ)*sqrt M*sqrt (4*M*E)*(sqrt r)⁻¹)^2 := by
    unfold WeightedOddBlock.diagonalBase
    simp only [mul_pow,inv_pow,sq_sqrt d0,sq_sqrt q0,sq_sqrt mp.le,sq_sqrt s0,sq_sqrt rp.le,
      sq_sqrt (show (0:ℝ)≤1/2 by norm_num)]
    unfold Q
    rw [mEq]
    field_simp
    ring
  exact le_antisymm
    (le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) v0 sexpr.le)
    (le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) wp sexpr.ge)

theorem price_le (k : Cell) {h r E i : ℝ} (li : 0 < k.1)
    (rad : 0.4949*dyad (h/2) ≤ r) (E0 : 0 ≤ E) (iLo : i ≤ (k.1:ℝ)) :
    let M := ((2^k.1:ℕ):ℝ)
    let a := (k.1:ℝ)+k.2
    price (2^(k.1-1)) (2^k.2) r E ≤
      r*ShiftedIdentityMoments.diagonalFactor 0.4949 h*sqrt (1/2:ℝ)*
        (dyad ((k.1:ℝ)/2)*sqrt (4*M*E)*clipBound a h*rootBound i a h) := by
  intro M a
  let P : ℕ := 2^(k.1-1)
  let N : ℕ := 2^k.2
  have Pp : 0 < P := by dsimp [P]; positivity
  have Np : 0 < N := by dsimp [N]; positivity
  have peq : 2*P=2^k.1 := by
    have e : k.1-1+1=k.1 := by omega
    calc
      _ = (2:ℕ)^(k.1-1+1) := by unfold P; rw [pow_succ,mul_comm]
      _ = _ := congrArg (fun n : ℕ => (2:ℕ)^n) e
  have rp : 0 < r := (mul_pos (by norm_num) (dyad_pos (h/2))).trans_le rad
  let Q := M*N/r
  have q0 : 0 ≤ Q := by unfold Q M; positivity
  have area : Q ≤ dyad (a-h/2)/0.4949 := by
    have endpt := div_le_div_of_nonneg_left (show 0 ≤ M*(N:ℝ) by unfold M; positivity)
      (mul_pos (by norm_num) (dyad_pos (h/2))) rad
    refine endpt.trans_eq ?_
    have dy : dyad (a-h/2) = M*N*(dyad (h/2))⁻¹ := by
      unfold M N a
      rw [cast_axis,cast_axis,sub_eq_add_neg,dyad_add ((k.1:ℝ)+k.2),
        dyad_add (k.1:ℝ),←dyad_inv]
    rw [dy]
    field_simp [(dyad_pos (h/2)).ne']
  have root : WeightedOddTent.cutoffRoot N (1+5*Q) ≤ rootBound i a h := by
    have Nlog : log (N:ℝ) ≤ (a-i)*log 2 := by
      unfold N
      push_cast
      rw [log_pow]
      apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num))
      dsimp [a]
      linarith only [iLo]
    have areaExp : dyad (a-h/2) = exp ((a-h/2)*log 2) := by
      unfold dyad
      rw [rpow_def_of_pos (by norm_num),mul_comm]
    have other : max 0 ((a-h/2)*log 2) = max 0 (a-h/2)*log 2 := by
      rw [max_mul_of_nonneg _ _ (log_nonneg (by norm_num)),zero_mul]
    rw [areaExp] at area
    simpa only [rootBound,other] using WeightedOddTent.cutoff_root_of_area q0 Nlog area
  have clip : min 1 (((11/5:ℝ)*Q)^(3/2:ℝ)) ≤ clipBound a h := by
    unfold clipBound
    apply min_le_min_left
    have stretch := mul_le_mul_of_nonneg_left area (by norm_num : (0:ℝ) ≤ 11/5)
    rw [show (11/5:ℝ)*(dyad (a-h/2)/0.4949) = (11/5/0.4949)*dyad (a-h/2) by ring] at stretch
    refine (rpow_le_rpow (mul_nonneg (by norm_num) q0) stretch (by norm_num)).trans_eq ?_
    rw [mul_rpow (by norm_num) (dyad_pos _).le,dyad_rpow,mul_comm (a-h/2)]
  have Mroot : sqrt M = dyad ((k.1:ℝ)/2) := by
    unfold M
    rw [cast_axis,sqrt_eq_rpow,dyad_rpow]
    congr 1
    ring
  have radius := reciprocal_ray (by norm_num : (0:ℝ)<0.4949) rad (p:=1/2) (by norm_num)
  rw [←sqrt_eq_rpow] at radius
  have d := diag_product P N Pp Np rp E0
  rw [peq] at d
  change r/2*6.27*WeightedOddBlock.diagonalBase P N E*sqrt Q =
    r*(6.27/8)*sqrt (1/2:ℝ)*sqrt M*sqrt (4*M*E)*(sqrt r)⁻¹ at d
  have raw : price P N r E =
      (r/2*6.27*WeightedOddBlock.diagonalBase P N E*sqrt Q)*
      min 1 (((11/5:ℝ)*Q)^(3/2:ℝ))*WeightedOddTent.cutoffRoot N (1+5*Q) := by
    unfold price
    rw [peq]
    change _ * (_ * _ * _ * Q^(1/2:ℝ) * _) = _
    rw [←sqrt_eq_rpow]
    ring
  change price P N r E ≤ _
  rw [raw,d,Mroot]
  unfold ShiftedIdentityMoments.diagonalFactor
  rw [show -(1/2:ℝ)*h/2=-h/4 by ring] at radius
  calc
    _ ≤ r*(6.27/8)*sqrt (1/2:ℝ)*dyad ((k.1:ℝ)/2)*sqrt (4*M*E)*
          (0.4949^(-(1/2):ℝ)*dyad (-h/4))*clipBound a h*rootBound i a h := by
      have d0 := (dyad_pos ((k.1:ℝ)/2)).le
      have c0 : 0 ≤ min 1 (((11/5:ℝ)*Q)^(3/2:ℝ)) := by positivity
      have cb0 : 0 ≤ clipBound a h := c0.trans clip
      have r0 : 0 ≤ WeightedOddTent.cutoffRoot N (1+5*Q) := sqrt_nonneg _
      have dp0 := (dyad_pos (-h/4)).le
      gcongr
    _ = _ := by ring

#print axioms price_le

/-- The area mesh has one rounding cost. All actual pair indices with the
same total area use a geometric sum on the long index. -/
theorem compact_near_sum (T : Finset Cell) {h r : ℝ}
    (height : 1230 ≤ h) (rad : 0.4949*dyad (h/2) ≤ r)
    (E : Cell → ℝ) (energy0 : ∀ k ∈ T, 0 ≤ E k)
    (index : ∀ k ∈ T, 0 < k.1)
    (long : ∀ k ∈ T, (0.4444-16/1230)*h ≤ (k.1:ℝ) ∧ (k.1:ℝ) ≤ 0.4444*h)
    (area : ∀ k ∈ T, 0.49*h ≤ ((k.1+k.2:ℕ):ℝ) ∧ ((k.1+k.2:ℕ):ℝ) ≤ 0.55*h)
    (quote : ℕ → ℝ) (nn : 0 ≤ quote) (anti : AntitoneOn quote (Set.Iio 15))
    (frozen : ∀ k ∈ T,
      sqrt (4*((2^k.1:ℕ):ℝ)*E k)*clipBound ((k.1:ℝ)+k.2) h*
        rootBound ((0.4444-16/1230)*h) ((k.1:ℝ)+k.2) h ≤
      (h/1230)*quote (MonotoneAreaSum.bucket (0.55*h) (0.004*h) 15 (k.1+k.2))) :
    (∑ k ∈ T, price (2^(k.1-1)) (2^k.2) r (E k)) ≤
      r*(6.27/8)*sqrt (1/2:ℝ)*0.4949^(-(1/2):ℝ)*G (1/2)*dyad (-0.0278*h)*
        ((h/1230)*(0.004*h*(∑ i ∈ range 15,quote i)+quote 0)) := by
  let C := r*ShiftedIdentityMoments.diagonalFactor 0.4949 h*sqrt (1/2:ℝ)
  let quoteAt (k : Cell) := quote (MonotoneAreaSum.bucket (0.55*h) (0.004*h) 15 (k.1+k.2))
  have hp : 0 < h := by linarith only [height]
  have rp : 0 < r := (mul_pos (by norm_num) (dyad_pos (h/2))).trans_le rad
  have C0 : 0 ≤ C := by
    have dy := (dyad_pos (-h/4)).le
    unfold C ShiftedIdentityMoments.diagonalFactor
    positivity
  have enveloped (k : Cell) (hk : k ∈ T) :
      (k.1:ℝ) ≤ 0.4444*h ∧ 0.55*h-(15:ℝ)*(0.004*h) ≤ ((k.1+k.2:ℕ):ℝ) ∧
        ((k.1+k.2:ℕ):ℝ) ≤ 0.55*h :=
    ⟨(long k hk).2,by linarith only [(area k hk).1],(area k hk).2⟩
  have aggregate := MonotoneAreaSum.sum_weighted_area T
    (show 0 < 0.004*h by positivity) (by decide : 0 < (15:ℕ)) enveloped quote nn anti
  calc
    _ ≤ ∑ k ∈ T, C*((h/1230)*(dyad ((k.1:ℝ)/2)*quoteAt k)) := by
      apply sum_le_sum
      intro k hk
      refine (price_le k (index k hk) rad (energy0 k hk) (long k hk).1).trans ?_
      change C*(dyad ((k.1:ℝ)/2)*sqrt (4*((2^k.1:ℕ):ℝ)*E k)*
        clipBound ((k.1:ℝ)+k.2) h*rootBound ((0.4444-16/1230)*h) ((k.1:ℝ)+k.2) h) ≤ _
      have bound := mul_le_mul_of_nonneg_left (frozen k hk) (dyad_pos ((k.1:ℝ)/2)).le
      apply mul_le_mul_of_nonneg_left _ C0
      convert bound using 1 <;> ring
    _ ≤ C*((h/1230)*(G (1/2)*dyad (0.4444*h/2)*
        (0.004*h*(∑ i ∈ range 15,quote i)+quote 0))) := by
      rw [←mul_sum,←mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left aggregate (by positivity)) C0
    _ = _ := by
      unfold C ShiftedIdentityMoments.diagonalFactor
      rw [show -0.0278*h=-h/4+(0.4444*h/2) by ring,dyad_add]
      ring

#print axioms compact_near_sum

end
end OppermannP2.WeightedAreaDiagonal
