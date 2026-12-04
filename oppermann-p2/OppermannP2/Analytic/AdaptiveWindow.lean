import OppermannP2.Analytic.AdaptiveSupport
import OppermannP2.Analytic.HalfTentRectangle
import OppermannP2.SieveMass

/-! Interpret an adaptive row on the actual translated half tent. The
cofactor and product axes here are the axes of the D5--D7 estimates. -/

namespace OppermannP2.AdaptiveWindow

open Finset AdaptiveBracket AdaptiveSupport
open LegendreP2.BlockSieve (divisor V)

noncomputable section

/-- The distinct integer divisors represented by a row's prime subsets. -/
def moduli (support : Finset (Finset ℕ)) : Finset ℕ := support.image divisor

/-- The signed coefficient of a squarefree modulus in an adaptive row. -/
def sign (d : ℕ) : ℝ := (-1 : ℝ)^d.primeFactors.card

theorem abs_sign (d : ℕ) : |sign d| = 1 := by simp [sign, abs_pow]

private theorem sum_moduli {support : Finset (Finset ℕ)}
    (prime : ∀ S ∈ support, ∀ p ∈ S, Nat.Prime p) (f : ℕ → ℝ) :
    ∑ d ∈ moduli support, f d = ∑ S ∈ support, f (divisor S) := by
  unfold moduli
  apply sum_image
  intro S hs T ht eq
  have h₁ := Nat.primeFactors_prod (prime S hs)
  have h₂ := Nat.primeFactors_prod (prime T ht)
  exact h₁.symm.trans ((congrArg Nat.primeFactors eq).trans h₂)

private theorem sign_divisor {S : Finset ℕ} (prime : ∀ p ∈ S, Nat.Prime p) :
    sign (divisor S) = (-1 : ℝ)^S.card := by
  simp only [sign, divisor, Nat.primeFactors_prod prime]

theorem evaluate_eq_moduli {support : Finset (Finset ℕ)} (m : ℕ)
    (prime : ∀ S ∈ support, ∀ p ∈ S, Nat.Prime p) :
    evaluate support m = ∑ d ∈ moduli support, if d ∣ m then sign d else 0 := by
  unfold evaluate
  rw [sum_moduli prime]
  exact sum_congr rfl fun S hs => by rw [sign_divisor (prime S hs)]

theorem harmonic_eq_moduli {support : Finset (Finset ℕ)}
    (prime : ∀ S ∈ support, ∀ p ∈ S, Nat.Prime p) :
    AdaptiveSupport.harmonic support = ∑ d ∈ moduli support, sign d / (d:ℝ) := by
  unfold AdaptiveSupport.harmonic
  rw [sum_moduli prime]
  exact sum_congr rfl fun S hs => by rw [sign_divisor (prime S hs), div_eq_mul_inv]

private def multipleMass (n A d : ℕ) : ℝ :=
  ∑ m ∈ SieveMass.halfInterval n A, if d ∣ m then halfTent n A m else 0

/-- The actual signed mass of multiples of a mark or a prime pair. -/
def signedMass (n A p : ℕ) (support : Finset (Finset ℕ)) : ℝ :=
  ∑ d ∈ moduli support, sign d * multipleMass n A (p*d)

theorem signedMass_eq_points {support : Finset (Finset ℕ)} (n A p : ℕ)
    (prime : ∀ S ∈ support, ∀ q ∈ S, Nat.Prime q) :
    signedMass n A p support = ∑ m ∈ SieveMass.halfInterval n A,
      if p ∣ m then evaluate support (m/p) * halfTent n A m else 0 := by
  unfold signedMass multipleMass
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  by_cases hp : p ∣ m
  · rw [ite_eq_left hp, evaluate_eq_moduli _ prime, sum_mul]
    apply sum_congr rfl
    intro d _
    by_cases hd : d ∣ m/p
    · rw [ite_eq_left hd, ite_eq_left ((Nat.dvd_div_iff_mul_dvd hp).mp hd)]
    · rw [ite_eq_right hd, ite_eq_right (mt (Nat.dvd_div_iff_mul_dvd hp).mpr hd), mul_zero, zero_mul]
  · rw [ite_eq_right hp]
    apply sum_eq_zero
    intro d _
    rw [ite_eq_right (fun h => hp ((dvd_mul_right p d).trans h)), mul_zero]

private theorem rough_equiv (z : ℝ) (m : ℕ) :
    LegendreP2.BlockSieve.Rough (Nat.primesBelow ⌈z⌉₊) m ↔ SieveMass.Rough z m := by
  constructor
  · intro h p pr divides
    exact le_of_not_gt fun below => h p (Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr below,pr⟩) divides
  · intro h p hp divides
    obtain ⟨below, pr⟩ := Nat.mem_primesBelow.mp hp
    exact (Nat.lt_ceil.mp below).not_ge (h _ pr divides)

theorem cofactor_bracket {z : ℝ} {rows : Bool → ℕ → Finset (Finset ℕ)}
    (n A p level : ℕ) (up : Bool) (brackets : Brackets (Nat.primesBelow ⌈z⌉₊) rows) :
    0 ≤ direction up *
      (signedMass n A p (rows up level) - SieveMass.cofactorMass n A p z) := by
  classical
  have prime (S : Finset ℕ) (hs : S ∈ rows up level) (q : ℕ) (hq : q ∈ S) : q.Prime :=
    (Nat.mem_primesBelow.mp ((brackets.supported up level S hs).1 hq)).2
  rw [signedMass_eq_points n A p prime, SieveMass.cofactorMass, ←sum_sub_distrib, mul_sum]
  apply sum_nonneg
  intro m _
  by_cases hp : p ∣ m
  · have bound := mul_nonneg (brackets.pointwise up level (m/p)) (show 0 ≤ halfTent n A m from le_max_left ..)
    rw [roughIndicator, rough_equiv, mul_assoc, sub_mul] at bound
    simp only [SieveMass.Survives, hp, true_and, ite_true]
    by_cases h : SieveMass.Rough z (m/p) <;> simpa [h] using bound
  · simp [SieveMass.Survives, hp]

/-- The complete signed expansion separates its reciprocal model from a
rectangle that can be subdivided into the archive's analytic boxes. -/
theorem weighted_expansion {support : Finset (Finset ℕ)} (n A : ℕ) (P : Finset ℕ)
    (w : ℕ → ℝ) (prime : ∀ S ∈ support, ∀ q ∈ S, Nat.Prime q) :
    (∑ p ∈ P, w p * signedMass n A p support) =
      (halfRadius n : ℝ) * (∑ p ∈ P, w p / (p:ℝ)) * AdaptiveSupport.harmonic support +
        halfTentRectangle n A P (moduli support) w sign := by
  rw [harmonic_eq_moduli prime]
  unfold signedMass halfTentRectangle halfTentDivisorDiscrepancy
  simp only [mul_sum, sum_mul]
  conv_rhs =>
    enter [1]
    rw [sum_comm]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro d _
  unfold multipleMass SieveMass.halfInterval
  rw [Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- One common statement for the weighted marked upper bound and the
weighted refund lower bound. Use the matching row for the chosen sign. -/
theorem weighted_cofactor_bound {z : ℝ} {rows : Bool → ℕ → Finset (Finset ℕ)}
    (n A level : ℕ) (up : Bool) (P : Finset ℕ) (w : ℕ → ℝ)
    (nonnegative : ∀ p ∈ P, 0 ≤ w p) (brackets : Brackets (Nat.primesBelow ⌈z⌉₊) rows) :
    direction up * ((∑ p ∈ P, w p * SieveMass.cofactorMass n A p z) -
      (halfRadius n : ℝ) * (∑ p ∈ P, w p / (p:ℝ)) * AdaptiveSupport.harmonic (rows up level)) ≤
      |halfTentRectangle n A P (moduli (rows up level)) w sign| := by
  let S := rows up level
  have prime (T : Finset ℕ) (ht : T ∈ S) (q : ℕ) (hq : q ∈ T) : q.Prime :=
    (Nat.mem_primesBelow.mp ((brackets.supported up level T ht).1 hq)).2
  have cmp : direction up * (∑ p ∈ P, w p * SieveMass.cofactorMass n A p z) ≤
      direction up * (∑ p ∈ P, w p * signedMass n A p S) := by
    simp only [mul_sum]
    apply sum_le_sum
    intro p hp
    have h := mul_nonneg (cofactor_bracket n A p level up brackets) (nonnegative p hp)
    dsimp only [S]
    linarith only [h]
  rw [weighted_expansion n A P w prime] at cmp
  calc
    _ ≤ direction up * halfTentRectangle n A P (moduli S) w sign := by linarith only [cmp]
    _ ≤ _ := by
      cases up
      · simpa only [direction, Bool.false_eq_true, ite_false, neg_one_mul] using neg_le_abs _
      · simpa only [direction, ite_true, one_mul] using le_abs_self _

/-- Charge the relative harmonic error and the spatial error against the
same actual cofactor mass. -/
theorem weighted_cofactor_error {z e : ℝ} {rows : Bool → ℕ → Finset (Finset ℕ)}
    (n A level : ℕ) (up : Bool) (P : Finset ℕ) (w : ℕ → ℝ)
    (nonnegative : ∀ p ∈ P, 0 ≤ w p) (brackets : Brackets (Nat.primesBelow ⌈z⌉₊) rows)
    (relative : direction up * (AdaptiveSupport.harmonic (rows up level) - V (Nat.primesBelow ⌈z⌉₊)) ≤
      V (Nat.primesBelow ⌈z⌉₊) * e) :
    let base := (halfRadius n : ℝ) * (∑ p ∈ P, w p / (p:ℝ)) * V (Nat.primesBelow ⌈z⌉₊)
    direction up * ((∑ p ∈ P, w p * SieveMass.cofactorMass n A p z) - base) ≤
      base * e + |halfTentRectangle n A P (moduli (rows up level)) w sign| := by
  let r := (halfRadius n : ℝ) * (∑ p ∈ P, w p / (p:ℝ))
  let H := AdaptiveSupport.harmonic (rows up level)
  let Vz := V (Nat.primesBelow ⌈z⌉₊)
  let q := ∑ p ∈ P, w p * SieveMass.cofactorMass n A p z
  let E := |halfTentRectangle n A P (moduli (rows up level)) w sign|
  have rn : 0 ≤ r := mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun p hp =>
    div_nonneg (nonnegative p hp) (Nat.cast_nonneg _))
  change direction up * (q-r*Vz) ≤ r*Vz*e+E
  calc
    _ = direction up * (q-r*H) + r*(direction up*(H-Vz)) := by ring
    _ ≤ E + r*(Vz*e) := add_le_add (weighted_cofactor_bound n A level up P w nonnegative brackets)
      (mul_le_mul_of_nonneg_left relative rn)
    _ = _ := by ring

private theorem orderedPairs_injective {R : Finset (ℕ×ℕ)}
    (ordered : ∀ a ∈ R, a.1.Prime ∧ a.2.Prime ∧ a.1 < a.2) :
    Set.InjOn (fun a : ℕ×ℕ => a.1*a.2) (↑R : Set (ℕ×ℕ)) := by
  intro a ha b hb eq
  change a.1*a.2 = b.1*b.2 at eq
  obtain ⟨pa,qa,aord⟩ := ordered a ha
  obtain ⟨pb,qb,bord⟩ := ordered b hb
  have dvd : a.1 ∣ b.1*b.2 := eq ▸ dvd_mul_right a.1 a.2
  rcases pa.dvd_mul.mp dvd with first | second
  · have h := (Nat.prime_dvd_prime_iff_eq pa pb).mp first
    have k := Nat.eq_of_mul_eq_mul_left pb.pos (by simpa only [h] using eq)
    exact Prod.ext h k
  · have h := (Nat.prime_dvd_prime_iff_eq pa qb).mp second
    have comm : b.2*a.2 = b.2*b.1 := by simpa only [h, Nat.mul_comm b.1 b.2] using eq
    have k := Nat.eq_of_mul_eq_mul_left qb.pos comm
    omega

/-- On a pair box, the product-axis lower sieve supplies an actual refund.
The lower sieve cutoff can be any common upper bound for the smaller primes. -/
theorem refund_lower {z e J Y : ℝ} {rows : Bool → ℕ → Finset (Finset ℕ)}
    (n A level : ℕ) (R : Finset (ℕ×ℕ)) (w : ℕ → ℝ)
    (ordered : ∀ a ∈ R, a.1.Prime ∧ a.2.Prime ∧ a.1 < a.2)
    (past : ∀ a ∈ R, (a.1:ℝ) < z)
    (credit : ∀ a ∈ R, 0 ≤ w (a.1*a.2) ∧
      w (a.1*a.2) ≤ max 0 (J-Y-(SievePointwise.score a.1+SievePointwise.score a.2)))
    (brackets : Brackets (Nat.primesBelow ⌈z⌉₊) rows)
    (relative : direction false * (AdaptiveSupport.harmonic (rows false level) - V (Nat.primesBelow ⌈z⌉₊)) ≤
      V (Nat.primesBelow ⌈z⌉₊) * e) :
    let P := R.image (fun a => a.1*a.2)
    let base := (halfRadius n : ℝ) * (∑ p ∈ P, w p / (p:ℝ)) * V (Nat.primesBelow ⌈z⌉₊)
    base*(1-e) - |halfTentRectangle n A P (moduli (rows false level)) w sign| ≤
      ∑ a ∈ R, SieveMass.pairRefundMass n A J Y a := by
  let P := R.image (fun a => a.1*a.2)
  have nonnegative (p : ℕ) (hp : p ∈ P) : 0 ≤ w p := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact (credit a ha).1
  have total : (∑ p ∈ P, w p * SieveMass.cofactorMass n A p z) ≤
      ∑ a ∈ R, SieveMass.pairRefundMass n A J Y a := by
    rw [show P = R.image (fun a => a.1*a.2) from rfl, sum_image (orderedPairs_injective ordered)]
    exact sum_le_sum fun a ha => SieveMass.pairRefund_bound n A J Y z _ a (past a ha) (credit a ha).2
  have bound := weighted_cofactor_error n A level false P w nonnegative brackets relative
  dsimp only at bound ⊢
  simp only [direction, Bool.false_eq_true, ite_false, neg_one_mul] at bound
  change _ ≤ ∑ a ∈ R, SieveMass.pairRefundMass n A J Y a
  linarith only [bound, total]

end
end OppermannP2.AdaptiveWindow
