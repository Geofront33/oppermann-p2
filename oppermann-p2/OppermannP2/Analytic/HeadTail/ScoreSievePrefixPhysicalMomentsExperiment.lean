import OppermannP2.Analytic.HeadTail.ScoreSievePrefixBoxMomentsExperiment
import OppermannP2.Analytic.HeadTail.ScoreSievePrefixPairDensityExperiment

/-! Convert actual short integer supports to the two real scalar moments
used in the shortest-prefix experiment. The upper slice needs only a
factorization of each actual short input and uniform prime estimates. -/

namespace OppermannP2.ScoreSievePrefixPhysicalMomentsExperiment

open Finset Real
open LegendreP2.DyadicPrimeMass (Theta4)
open ScoreSievePrefixPairDensityExperiment
open ScoreSievePrefixBoxMomentsExperiment
open scoped BigOperators

noncomputable section

abbrev A : ℝ := 0.0875
abbrev sigma : ℝ := 0.018
abbrev g : ℝ := 0.55
abbrev physicalA : ℝ := A/1.0005

def base : ℝ := sqrt (2:ℝ)
def ratio : ℝ := base⁻¹

def slope (h : ℝ) : ℝ := 1.02/(((A-sigma)*h)*log 2-log 2)/(h*(A-sigma))
def endpointDebit (h : ℝ) : ℝ := 1.02/(((A-sigma)*h)*log 2-log 2)*(2/(((A-sigma)*h)*log 2)^3)

def shortDensity (S : (ℕ × ℕ) → Finset ℕ) (k : ℕ × ℕ) : ℝ :=
  (S k).card / (2:ℝ)^k.2

private theorem base_lt : 1 < base := by
  unfold base
  exact (lt_sqrt (by norm_num)).mpr (by norm_num)

private theorem base_pow (n : ℕ) : base^n = (2:ℝ)^((n:ℝ)/2) := by
  unfold base
  rw [sqrt_eq_rpow,← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring

/-- The main diagonal anchor covers every occupied finite set, with
only the single dyadic unit due to rounding the lower short cutoff. -/
theorem diagonal_physical {h : ℝ} (height : 1821 ≤ h) (T : Finset (ℕ × ℕ))
    (deg : ∀ k ∈ T, k.1+k.2 ≤ ⌊g*h⌋₊) (lo : ∀ k ∈ T, ⌊physicalA*h⌋₊ ≤ k.2) :
    (∑ k ∈ T, base^k.1) ≤ (2:ℝ)^((g-physicalA)*h/2+1/2)/((1-ratio)*(1-ratio)) := by
  by_cases he : T = ∅
  · rw [he,sum_empty]
    unfold ratio
    have r : base⁻¹ < 1 := inv_lt_one_of_one_lt₀ base_lt
    positivity
  obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr he
  have hh : 0 ≤ h := by linarith only [height]
  let D := ⌊g*h⌋₊
  let P := ⌊physicalA*h⌋₊
  have dp : P ≤ D := (lo k hk).trans ((Nat.le_add_left _ _).trans (deg k hk))
  have ae : (D:ℝ)-(P:ℝ) ≤ (g-physicalA)*h+1 := by
    have t1 := Nat.floor_le (show 0 ≤ g*h by positivity)
    have t2 := Nat.lt_floor_add_one (physicalA*h)
    change (D:ℝ) ≤ g*h at t1
    change physicalA*h < (P:ℝ)+1 at t2
    linarith only [t1,t2]
  have exponent : ((D-P:ℕ):ℝ)/2 ≤ (g-physicalA)*h/2+1/2 := by
    rw [Nat.cast_sub dp]
    calc
      _ ≤ ((g-physicalA)*h+1)/2 := div_le_div_of_nonneg_right ae (by norm_num)
      _ = _ := by ring
  have rat : ratio < 1 := inv_lt_one_of_one_lt₀ base_lt
  refine (diagonal_moment T base_lt deg lo).trans ?_
  rw [base_pow]
  have gap : 0 ≤ 1-ratio := sub_nonneg.mpr rat.le
  exact div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le (by norm_num) exponent)
    (mul_nonneg gap gap)

private theorem cell_density_le_one (S : (ℕ × ℕ) → Finset ℕ) (k : ℕ × ℕ)
    (subset : S k ⊆ Ico (2^k.2) (2*(2^k.2))) : shortDensity S k ≤ 1 := by
  have cap := card_le_card subset
  rw [Nat.card_Ico,two_mul,Nat.add_sub_cancel] at cap
  unfold shortDensity
  apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^k.2)).mpr
  rw [one_mul]
  exact_mod_cast cap

/-- The thin two-prime upper slice is affine in the integer distance
from the last short dyadic cell. Each box retains its own actual set. -/
theorem high_density_affine {h : ℝ} (height : 1821 ≤ h) (S : (ℕ × ℕ) → Finset ℕ)
    (k : ℕ × ℕ) (lo : (2*A-sigma)*h ≤ k.2) (hi : k.2 ≤ ⌊2*A*h⌋₊)
    (subset : S k ⊆ Ico (2^k.2) (2*(2^k.2))) (p q : ℕ → ℕ)
    (pair : ∀ m ∈ S k, p m * q m = m ∧ (p m).Prime ∧ (q m).Prime ∧
      log (p m:ℝ) ≤ A*(h*log 2) ∧ log (q m:ℝ) ≤ A*(h*log 2)) (theta : Theta4) :
    shortDensity S k ≤ slope h*((⌊2*A*h⌋₊-k.2:ℕ):ℝ) + (slope h + endpointDebit h) := by
  let L := h*log 2
  let ell := ((A-sigma)*h)*log 2
  let a := ((k.2:ℝ)-A*h)*log 2
  let b := A*L
  let N := (2:ℝ)^k.2
  have logp : 0 < log (2:ℝ) := by positivity
  have hp : 0 < h := by linarith only [height]
  have hconst : 0 < A-sigma := by norm_num
  have eh : 80 ≤ ell := by
    unfold ell
    have h := mul_le_mul height log_two_gt_d9.le (by linarith only [log_two_gt_d9]) hp.le
    norm_num [A,sigma] at h ⊢
    nlinarith only [h]
  have ea : ell ≤ a := by
    dsimp only [ell,a]
    exact mul_le_mul_of_nonneg_right (by linarith only [lo]) logp.le
  have kcap : (k.2:ℝ) ≤ 2*A*h := (by exact_mod_cast hi : (k.2:ℝ) ≤ ⌊2*A*h⌋₊).trans
    (Nat.floor_le (by positivity))
  have ab : a ≤ b := by unfold a b L; nlinarith only [mul_le_mul_of_nonneg_right kcap logp.le]
  have ep : 0 < ell := by linarith only [eh]
  have ed : 0 < ell-log 2 := by linarith only [eh,log_two_lt_d9]
  have ap : 0 < a := ep.trans_le ea
  have hv (m : ℕ) (hm : m∈S k) : N ≤ (m:ℝ) ∧ (m:ℝ)<2*N := by
    have h := mem_Ico.mp (subset hm)
    dsimp only [N]
    exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
  have pf (m : ℕ) (hm : m∈S k) : p m*q m=m ∧ (p m).Prime ∧ a≤log (p m:ℝ) ∧
      (q m).Prime ∧ a≤log (q m:ℝ) ∧ log (q m:ℝ)≤b := by
    obtain ⟨mul,pp,qp,pl,ql⟩ := pair m hm
    have pR : (0:ℝ) < p m := by exact_mod_cast pp.pos
    have qR : (0:ℝ) < q m := by exact_mod_cast qp.pos
    have logs := log_le_log (show 0 < N by positivity) (hv m hm).1
    rw [←show (p m:ℝ)*(q m:ℝ)=m by exact_mod_cast mul, log_mul pR.ne' qR.ne'] at logs
    unfold N at logs
    rw [log_pow] at logs
    have rowLog : a=(k.2:ℝ)*log 2-b := by unfold a b L; ring
    rw [rowLog]
    exact ⟨mul,pp,by linarith only [logs,ql],qp,by linarith only [logs,pl],ql⟩
  have card := density_of_two_primes theta (S k) p q (by positivity : 0 < N) (eh.trans ea) ab hv pf
  have k1 : (2*A*h-(k.2:ℝ)) ≤ ((⌊2*A*h⌋₊-k.2:ℕ):ℝ)+1 := by
    rw [Nat.cast_sub hi]
    have h := Nat.lt_floor_add_one (2*A*h)
    linarith only [h]
  have z : (b-a)/a ≤ (((⌊2*A*h⌋₊-k.2:ℕ):ℝ)+1)/(h*(A-sigma)) := by
    have e : b-a=(2*A*h-(k.2:ℝ))*log 2 := by unfold a b L; ring
    calc
      _ ≤ (b-a)/ell := div_le_div_of_nonneg_left (sub_nonneg.mpr ab) ep ea
      _ = (2*A*h-(k.2:ℝ))/(h*(A-sigma)) := by
        rw [e]
        unfold ell
        field_simp [logp.ne',hp.ne',hconst.ne']
      _ ≤ _ := div_le_div_of_nonneg_right k1 (by positivity)
  have error : (2:ℝ)/a^3 ≤ 2/ell^3 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos ep _) (pow_le_pow_left₀ ep.le ea _)
  have den : 1.02/(a-log 2) ≤ 1.02/(ell-log 2) :=
    div_le_div_of_nonneg_left (by norm_num) ed (sub_le_sub_right ea _)
  have cp : 0 ≤ (b-a)/a+2/a^3 := by positivity [sub_nonneg.mpr ab]
  have composed := mul_le_mul den (add_le_add z error) cp (by positivity)
  unfold shortDensity
  change ((S k).card:ℝ)/N ≤ _
  apply (div_le_iff₀ (by positivity : 0 < N)).mpr
  have eq : 1.02*N/(a-log 2)*((b-a)/a+2/a^3) =
      (1.02/(a-log 2)*((b-a)/a+2/a^3))*N := by ring
  refine (card.trans_eq eq).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine composed.trans_eq ?_
  unfold slope endpointDebit ell
  ring

/-- One positive moment for all actual occupied boxes; the high slice
pays only the affine density and the rest use density one. -/
theorem positive_physical {h : ℝ} (height : 1821 ≤ h) (T : Finset (ℕ × ℕ))
    (S : (ℕ × ℕ) → Finset ℕ) (theta : Theta4)
    (deg : ∀ k ∈ T, k.1+k.2 ≤ ⌊g*h⌋₊) (hi : ∀ k ∈ T, k.2 ≤ ⌊2*A*h⌋₊)
    (subset : ∀ k ∈ T, S k ⊆ Ico (2^k.2) (2*(2^k.2)))
    (pair : ∀ k ∈ T, (2*A-sigma)*h ≤ k.2 → ∃ p q : ℕ → ℕ, ∀ m ∈ S k,
      p m*q m=m ∧ (p m).Prime ∧ (q m).Prime ∧
        log (p m:ℝ) ≤ A*(h*log 2) ∧ log (q m:ℝ) ≤ A*(h*log 2)) :
    (∑ k ∈ T, shortDensity S k * base^(k.1+2*k.2)) ≤
      (2:ℝ)^((g+2*A)*h/2) *
        ((slope h*ratio/(1-ratio)^2+(slope h+endpointDebit h)/(1-ratio))/(1-ratio)) +
      (2:ℝ)^((g+2*A-sigma)*h/2)/((1-ratio)*(1-ratio)) := by
  classical
  let high (k : ℕ × ℕ) := (2*A-sigma)*h ≤ (k.2:ℝ)
  let D := ⌊g*h⌋₊
  let U := ⌊2*A*h⌋₊
  let W := ⌊(2*A-sigma)*h⌋₊
  have hh : 0 ≤ h := by linarith only [height]
  have H : 80 ≤ ((A-sigma)*h)*log 2 := by
    have h := mul_le_mul height log_two_gt_d9.le (by linarith only [log_two_gt_d9]) hh
    norm_num at h ⊢
    nlinarith only [h]
  have den : 0 < ((A-sigma)*h)*log 2-log 2 := by linarith only [H,log_two_lt_d9]
  have s0 : 0 ≤ slope h := by unfold slope; positivity
  have r0 : 0 ≤ endpointDebit h := by unfold endpointDebit; positivity
  have part := sum_filter_add_sum_filter_not T high (fun k => shortDensity S k*base^(k.1+2*k.2))
  rw [←part]
  apply add_le_add
  · have hot := weighted_positive_moment (T.filter high) (shortDensity S) (D:=D) (U:=U)
      base_lt s0 (add_nonneg s0 r0)
      (fun k hk => deg k (mem_filter.mp hk).1) (fun k hk => hi k (mem_filter.mp hk).1)
      (fun k hk => by
        have z := mem_filter.mp hk
        obtain ⟨p,q,pq⟩ := pair k z.1 z.2
        exact high_density_affine height S k z.2 (hi k z.1) (subset k z.1) p q pq theta)
    refine hot.trans ?_
    have exponent : ((D+U:ℕ):ℝ)/2 ≤ (g+2*A)*h/2 := by
      rw [Nat.cast_add]
      have d := Nat.floor_le (show 0 ≤ g*h by positivity)
      have u := Nat.floor_le (show 0 ≤ 2*A*h by positivity)
      change (D:ℝ) ≤ g*h at d
      change (U:ℝ) ≤ 2*A*h at u
      calc
        _ ≤ (g*h+2*A*h)/2 := div_le_div_of_nonneg_right (add_le_add d u) (by norm_num)
        _ = _ := by ring
    have rat : ratio<1 := inv_lt_one_of_one_lt₀ base_lt
    rw [base_pow]
    have gap : 0 ≤ 1-base⁻¹ := sub_nonneg.mpr (show base⁻¹ ≤ 1 from rat.le)
    have bpos : 0 ≤ base⁻¹ := by unfold base; positivity
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le (by norm_num) exponent)
      (div_nonneg (add_nonneg (div_nonneg (mul_nonneg s0 bpos) (sq_nonneg _))
        (div_nonneg (add_nonneg s0 r0) gap)) gap)
  · have cold := weighted_positive_moment (T.filter (fun k => ¬high k)) (shortDensity S)
      (D:=D) (U:=W) base_lt (show 0 ≤ (0:ℝ) by norm_num) (show 0 ≤ (1:ℝ) by norm_num)
      (fun k hk => deg k (mem_filter.mp hk).1)
      (fun k hk => Nat.le_floor (le_of_not_ge (mem_filter.mp hk).2))
      (fun k hk => by simpa only [zero_mul,zero_add] using cell_density_le_one S k (subset k (mem_filter.mp hk).1))
    refine cold.trans ?_
    have ex : ((D+W:ℕ):ℝ)/2 ≤ (g+2*A-sigma)*h/2 := by
      rw [Nat.cast_add]
      have d := Nat.floor_le (show 0 ≤ g*h by positivity)
      have w := Nat.floor_le (show 0 ≤ (2*A-sigma)*h by positivity)
      change (D:ℝ) ≤ g*h at d
      change (W:ℝ) ≤ (2*A-sigma)*h at w
      calc
        _ ≤ (g*h+(2*A-sigma)*h)/2 := div_le_div_of_nonneg_right (add_le_add d w) (by norm_num)
        _ = _ := by ring
    rw [base_pow]
    simp only [zero_mul,zero_div,zero_add,div_div,mul_one_div]
    have rat : ratio < 1 := inv_lt_one_of_one_lt₀ base_lt
    have gap : 0 ≤ 1-ratio := sub_nonneg.mpr rat.le
    exact div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le (by norm_num) ex)
      (mul_nonneg gap gap)

#print axioms diagonal_physical
#print axioms high_density_affine
#print axioms positive_physical

end
end OppermannP2.ScoreSievePrefixPhysicalMomentsExperiment
