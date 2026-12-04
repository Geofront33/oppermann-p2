import LegendreP2.GreavesFullWheelSeed
import OppermannP2.HalfWheelAddress
import OppermannP2.SieveMass

namespace OppermannP2

open scoped BigOperators

private theorem halfRadius_pos_of_large {n : ℕ} (hn : 2 ^ 48 ≤ n) :
    0 < (halfRadius n : ℝ) := by
  have h : 2 ≤ n := (by decide : 2 ≤ (2 : ℕ) ^ 48).trans hn
  exact_mod_cast (show 0 < halfRadius n by unfold halfRadius; omega)

/-- Normalized wheel mass, summed over the lattice of cofactors in the
allowed residue classes modulo 2310.  The tent has peak one. -/
noncomputable def halfWheelMass (n left divisor : ℕ) : ℝ :=
  (divisor : ℝ) / halfRadius n *
    ∑ k ∈ LegendreP2.Greaves.Wheel.Full.classes, ∑' j : ℤ,
      max 0 (1 - |((j : ℝ) * 2310 + (k : ℝ)) * divisor - (left + halfRadius n : ℕ)| /
        (halfRadius n : ℝ))

private noncomputable def integerTent (n left : ℕ) (m : ℤ) : ℝ :=
  max 0 (1 - |(m : ℝ) - (left + halfRadius n : ℕ)| / (halfRadius n : ℝ))

private theorem integerTent_zero {n left : ℕ} {m : ℤ}
    (hr : 0 < (halfRadius n : ℝ))
    (outside : ¬ ((left : ℤ) < m ∧ m < left + 2 * (halfRadius n : ℤ))) :
    integerTent n left m = 0 := by
  unfold integerTent
  apply max_eq_left
  have far : (halfRadius n : ℝ) ≤ |(m : ℝ) - (left + halfRadius n : ℕ)| := by
    push_cast
    by_cases below : m ≤ (left : ℤ)
    · have lo : (m : ℝ) ≤ left := by exact_mod_cast below
      linarith [neg_le_abs ((m : ℝ) - ((left : ℝ) + halfRadius n))]
    · have above : (left : ℤ) + 2 * (halfRadius n : ℤ) ≤ m := by omega
      have hi : (left : ℝ) + 2 * (halfRadius n : ℝ) ≤ m := by exact_mod_cast above
      linarith [le_abs_self ((m : ℝ) - ((left : ℝ) + halfRadius n))]
  exact sub_nonpos.mpr ((le_div_iff₀ hr).mpr (by simpa using far))

private def wheelPoint (d k : ℕ) (j : ℤ) : ℤ := (j * 2310 + k) * d

private theorem in_wheel_class {d k m : ℕ} (hd : 0 < d) (hk : k < 2310) :
    (m : ℤ) ∈ Set.range (wheelPoint d k) ↔ d ∣ m ∧ m / d % 2310 = k := by
  constructor
  · rintro ⟨j, hj⟩
    have nonneg : 0 ≤ j := by
      by_contra! h
      have upper : (j * 2310 + k : ℤ) < 0 := by omega
      have dp : (0 : ℤ) < d := by exact_mod_cast hd
      have neg := mul_neg_of_neg_of_pos upper dp
      change (j * 2310 + k) * d = (m : ℤ) at hj
      omega
    lift j to ℕ using nonneg
    change ((j : ℤ) * 2310 + k) * d = (m : ℤ) at hj
    have hm : (j * 2310 + k) * d = m := by exact_mod_cast hj
    subst m
    simp [Nat.mul_div_cancel _ hd, Nat.add_mod, Nat.mod_eq_of_lt hk]
  · rintro ⟨hm, hk'⟩
    refine ⟨(m / d / 2310 : ℕ), ?_⟩
    have rem := Nat.mod_add_div (m / d) 2310
    rw [hk'] at rem
    have point : (m / d / 2310 * 2310 + k) * d = m := by
      rw [show m / d / 2310 * 2310 + k = m / d by
        simpa [Nat.add_comm, Nat.mul_comm] using rem]
      exact Nat.div_mul_cancel hm
    unfold wheelPoint
    exact_mod_cast point

private theorem wheel_class_sum {n left d k : ℕ}
    (hr : 0 < (halfRadius n : ℝ)) (hd : 0 < d) (hk : k < 2310) :
    (∑' j : ℤ, integerTent n left (wheelPoint d k j)) =
      ∑ m ∈ SieveMass.halfInterval n left,
        if d ∣ m ∧ m / d % 2310 = k then halfTent n left m else 0 := by
  classical
  let f (m : ℤ) := if m ∈ Set.range (wheelPoint d k) then integerTent n left m else 0
  have dz : 0 < (d : ℤ) := by exact_mod_cast hd
  have injective : Function.Injective (wheelPoint d k) := by
    intro i j h
    unfold wheelPoint at h
    exact mul_right_cancel₀ (by decide : (2310 : ℤ) ≠ 0)
      (add_right_cancel (mul_right_cancel₀ dz.ne' h))
  have support : Function.support f ⊆ Set.range (wheelPoint d k) := by
    intro m hm
    by_contra! h
    exact hm (ite_eq_right h)
  have naturalSupport : Function.support f ⊆ Set.range (fun m : ℕ => (m : ℤ)) := by
    intro m hm
    refine ⟨m.toNat, Int.toNat_of_nonneg ?_⟩
    by_contra! h
    have zero := integerTent_zero (n := n) (left := left) (m := m) hr (by omega)
    exact hm (by simp [f, zero])
  calc
    _ = ∑' j : ℤ, f (wheelPoint d k j) := by
      apply tsum_congr
      intro j
      simp [f]
    _ = ∑' j : ℤ, f j := injective.tsum_eq support
    _ = ∑' m : ℕ, f m := ((Nat.cast_injective (R := ℤ)).tsum_eq naturalSupport).symm
    _ = ∑ m ∈ SieveMass.halfInterval n left, f m := by
      apply tsum_eq_sum
      intro m hm
      have outside : ¬((left : ℤ) < m ∧ m < left + 2 * (halfRadius n : ℤ)) := by
        rintro ⟨lo, hi⟩
        exact hm (Finset.mem_Ioo.mpr ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩)
      simp [f, integerTent_zero hr outside]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m _
      exact if_congr (in_wheel_class hd hk) (by simp [integerTent, halfTent]) rfl

private theorem rough_twelve_iff (k : ℕ) : SieveMass.Rough 12 k ↔
    k % 2310 ∈ LegendreP2.Greaves.Wheel.residues 2310 LegendreP2.Greaves.Wheel.Full.primes := by
  classical
  have prime_list (p : ℕ) : p ∈ LegendreP2.Greaves.Wheel.Full.primes ↔ p.Prime ∧ p < 12 := by
    constructor
    · simp only [LegendreP2.Greaves.Wheel.Full.primes, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl | rfl | rfl) <;> decide
    · rintro ⟨pr, bound⟩
      interval_cases p <;> first | decide | exact False.elim ((by decide : ¬Nat.Prime _) pr)
  simp only [SieveMass.Rough, LegendreP2.Greaves.Wheel.residues, Finset.mem_filter,
    Finset.mem_range, Nat.mod_lt _ (by decide : 0 < 2310), true_and]
  have period (p : ℕ) (hp : p ∈ LegendreP2.Greaves.Wheel.Full.primes) : p ∣ 2310 := by
    simp only [LegendreP2.Greaves.Wheel.Full.primes, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  constructor
  · intro rough p hp divides
    obtain ⟨prime, small⟩ := (prime_list p).mp hp
    have lower := rough p prime ((Nat.dvd_mod_iff (period p hp)).mp divides)
    have lowerNat : 12 ≤ p := by exact_mod_cast lower
    omega
  · intro survives p prime divides
    by_contra! small
    have smallNat : p < 12 := by exact_mod_cast small
    have hp := (prime_list p).mpr ⟨prime, smallNat⟩
    exact survives p hp ((Nat.dvd_mod_iff (period p hp)).mpr divides)

/-- The wheel's lattice mass is the actual half-interval cofactor sum
for the cutoff just above 11. -/
theorem halfWheelMass_actual {n left d : ℕ} (hn : 2 ≤ n) (hd : 0 < d) :
    halfWheelMass n left d = (d : ℝ) / halfRadius n * SieveMass.cofactorMass n left d 12 := by
  classical
  have hr : 0 < (halfRadius n : ℝ) := by
    exact_mod_cast (show 0 < halfRadius n by unfold halfRadius; omega)
  unfold halfWheelMass LegendreP2.Greaves.Wheel.Full.classes
  apply congrArg ((d : ℝ) / halfRadius n * ·)
  rw [Finset.sum_image (Set.injOn_of_injective (Nat.cast_injective (R := ℤ)))]
  calc
    _ = ∑ k ∈ LegendreP2.Greaves.Wheel.residues 2310 LegendreP2.Greaves.Wheel.Full.primes,
        ∑ m ∈ SieveMass.halfInterval n left,
          if d ∣ m ∧ m / d % 2310 = k then halfTent n left m else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      have bound := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      simpa [integerTent, wheelPoint] using wheel_class_sum (left := left) hr hd bound
    _ = _ := by
      rw [Finset.sum_comm, SieveMass.cofactorMass]
      apply Finset.sum_congr rfl
      intro m _
      by_cases div : d ∣ m
      · simp only [div, true_and, SieveMass.Survives, rough_twelve_iff]
        simp only [Finset.sum_ite_eq]
      · simp [div, SieveMass.Survives]

private theorem halfWheelMass_eq {n left divisor : ℕ}
    (hr : 0 < (halfRadius n : ℝ)) (hd : 0 < (divisor : ℝ)) :
    halfWheelMass n left divisor =
      LegendreP2.Greaves.Wheel.mass 2310 LegendreP2.Greaves.Wheel.Full.classes
        ((halfRadius n : ℝ) / divisor) (((left + halfRadius n : ℕ) : ℝ) / divisor) /
        ((halfRadius n : ℝ) / divisor) ^ 2 := by
  let b := (halfRadius n : ℝ) / divisor
  let c := ((left + halfRadius n : ℕ) : ℝ) / divisor
  have hb : 0 < b := div_pos hr hd
  have term (j k : ℤ) :
      max 0 (1 - |((j : ℝ) * 2310 + (k : ℝ)) * divisor - (left + halfRadius n : ℕ)| /
        (halfRadius n : ℝ)) = max 0 (b - |(j : ℝ) * 2310 + ((k : ℝ) - c)|) / b := by
    have phase :
        ((j : ℝ) * 2310 + (k : ℝ)) * divisor - (left + halfRadius n : ℕ) =
          ((j : ℝ) * 2310 + ((k : ℝ) - c)) * divisor := by
      dsimp [c]
      field_simp
      ring
    rw [phase, abs_mul, abs_of_pos hd, ← max_div_div_right hb.le, zero_div]
    congr 1
    dsimp [b]
    field_simp
  unfold halfWheelMass
  simp only [term, tsum_div_const, ← Finset.sum_div]
  change (divisor : ℝ) / halfRadius n *
    (LegendreP2.Greaves.Wheel.mass 2310 LegendreP2.Greaves.Wheel.Full.classes b c / b) =
    LegendreP2.Greaves.Wheel.mass 2310 LegendreP2.Greaves.Wheel.Full.classes b c / b ^ 2
  have ratio : (divisor : ℝ) / halfRadius n = b⁻¹ := by
    dsimp [b]; rw [inv_div]
  conv_lhs => rw [ratio]
  field_simp

/-- The verified 2310 wheel gives a signed enclosure for the half-interval
cofactor at any address admitted by the rounded dyadic grid. -/
theorem halfWheel_enclosure {n left divisor a master address word : ℕ}
    (hn : 2 ^ 48 ≤ n) (hd : 0 < divisor) (hmaster : a ≤ master)
    (height : 2 ^ a ≤ ((n + 1) ^ 2 - 1) ^ 4)
    (addressLimit : address ≤ 2 * master + 48)
    (encoded : divisor ^ 16 * 2 ^ (2 * (master - a) + 16) ≤ 2 ^ address)
    (rounded : (2 : ℝ) ^ 43 * halfWheelGrid master address + 1 ≤ word) :
    (2 : ℝ) ^ 43 * halfWheelMass n left divisor ≤
        LegendreP2.Greaves.Wheel.Full.positive ((word + 1) / 2) ∧
      -((2 : ℝ) ^ 43 * halfWheelMass n left divisor) ≤
        LegendreP2.Greaves.Wheel.Full.negative ((word + 1) / 2) := by
  have hr := halfRadius_pos_of_large hn
  have hd' : 0 < (divisor : ℝ) := by exact_mod_cast hd
  have gridScale : (LegendreP2.Grid.Q : ℝ) = (2 : ℝ) ^ 43 := by norm_num [LegendreP2.Grid.Q]
  have grid := halfWheelRadius hn hd hmaster height addressLimit encoded rounded
  have bound := LegendreP2.Greaves.Wheel.Full.ceilings
    (div_pos hr hd') (((left + halfRadius n : ℕ) : ℝ) / divisor)
    (x := (word + 1) / 2) (by rwa [gridScale])
  rw [halfWheelMass_eq hr hd']
  constructor
  · simpa only [gridScale, mul_div_assoc] using bound.1
  · simpa only [gridScale, mul_div_assoc] using bound.2

/-- The exact integer entry used by the dyadic replay, including its
extra fixed-point unit for the half-interval radius. -/
def halfWheelWord (master address : ℕ) : ℕ :=
  LegendreP2.Grid.upper (8 * (address : ℤ) - 16 * (master : ℤ)) + 1

theorem halfWheelWord_bound (master address : ℕ) :
    (2 : ℝ) ^ 43 * halfWheelGrid master address + 1 ≤ halfWheelWord master address := by
  have grid := LegendreP2.Grid.upper_bound (8 * (address : ℤ) - 16 * (master : ℤ))
  have exponent : (((8 * (address : ℤ) - 16 * (master : ℤ) : ℤ) : ℝ) / 128) =
      ((address : ℝ) - 2 * master) / 16 := by push_cast; ring
  rw [LegendreP2.Cutpoints.edge, exponent] at grid
  have rounded := add_le_add_right grid (1 : ℝ)
  simpa only [halfWheelWord, halfWheelGrid, LegendreP2.Grid.Q,
    Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
    add_comm (1 : ℝ)] using rounded

theorem halfWheelSeed_enclosure {n left divisor a master address : ℕ}
    (hn : 2 ^ 48 ≤ n) (hd : 0 < divisor) (hmaster : a ≤ master)
    (height : 2 ^ a ≤ ((n + 1) ^ 2 - 1) ^ 4)
    (addressLimit : address ≤ 2 * master + 48)
    (encoded : divisor ^ 16 * 2 ^ (2 * (master - a) + 16) ≤ 2 ^ address) :
    (2 : ℝ) ^ 43 * halfWheelMass n left divisor ≤
        LegendreP2.Greaves.Wheel.Full.positive ((halfWheelWord master address + 1) / 2) ∧
      -((2 : ℝ) ^ 43 * halfWheelMass n left divisor) ≤
        LegendreP2.Greaves.Wheel.Full.negative ((halfWheelWord master address + 1) / 2) :=
  halfWheel_enclosure hn hd hmaster height addressLimit encoded (halfWheelWord_bound master address)

/-- One-sided errors from the certified wheel, in units of 1/Q.
The Boolean selects the upper bound when true. -/
def halfWheelError (upper : Bool) (master address : ℕ) : ℕ :=
  let y := (halfWheelWord master address + 1) / 2
  let Q : ℤ := LegendreP2.Grid.Q
  let numerator := if upper then 2310 * LegendreP2.Greaves.Wheel.Full.positive y - 480 * Q
    else 480 * Q + 2310 * LegendreP2.Greaves.Wheel.Full.negative y
  (LegendreP2.FiniteSieve.ceilZ numerator 480).toNat

private theorem halfWheelError_round (value : ℤ) :
    (value : ℝ) / 480 ≤ ((LegendreP2.FiniteSieve.ceilZ value 480).toNat : ℝ) := by
  have h := LegendreP2.FiniteSieve.ceilZ_bound value (by decide : 0 < (480 : ℕ))
  have castBound : LegendreP2.FiniteSieve.ceilZ value 480 ≤
      ↑((LegendreP2.FiniteSieve.ceilZ value 480).toNat) := by omega
  exact (by simpa using h : (value : ℝ) / 480 ≤ (LegendreP2.FiniteSieve.ceilZ value 480 : ℝ)).trans
    (by exact_mod_cast castBound)

/-- The D1 seed bounds the normalized actual cofactor mass at the first
cutoff. The wheel data and grid rounding are kernel-checked. -/
theorem halfWheelSeed_actual {n left divisor a master address : ℕ}
    (hn : 2 ^ 48 ≤ n) (hd : 0 < divisor) (hmaster : a ≤ master)
    (height : 2 ^ a ≤ ((n + 1) ^ 2 - 1) ^ 4)
    (addressLimit : address ≤ 2 * master + 48)
    (encoded : divisor ^ 16 * 2 ^ (2 * (master - a) + 16) ≤ 2 ^ address) :
    let normalized := SieveMass.normalizedCofactorMass n left divisor 12;
    let Q := (2 : ℝ) ^ 43;
    -(halfWheelError false master address : ℝ) / Q ≤ normalized / (480 / 2310) - 1 ∧
      normalized / (480 / 2310) - 1 ≤ (halfWheelError true master address : ℝ) / Q := by
  let y := (halfWheelWord master address + 1) / 2
  have nTwo : 2 ≤ n := (by decide : 2 ≤ (2 : ℕ) ^ 48).trans hn
  have gridScale : (LegendreP2.Grid.Q : ℝ) = (2 : ℝ) ^ 43 := by norm_num [LegendreP2.Grid.Q]
  have result := halfWheelSeed_enclosure (left := left) hn hd hmaster height addressLimit encoded
  rw [halfWheelMass_actual nTwo hd] at result
  have upper := halfWheelError_round
    (2310 * LegendreP2.Greaves.Wheel.Full.positive y - 480 * (LegendreP2.Grid.Q : ℤ))
  have lower := halfWheelError_round
    (480 * (LegendreP2.Grid.Q : ℤ) + 2310 * LegendreP2.Greaves.Wheel.Full.negative y)
  push_cast at upper lower
  rw [gridScale] at upper lower
  dsimp [halfWheelError, y] at upper lower ⊢
  have qPos : 0 < (2 : ℝ) ^ 43 := by positivity
  unfold SieveMass.normalizedCofactorMass
  constructor
  · rw [div_le_iff₀ qPos]
    linarith only [result.2, lower]
  · rw [le_div_iff₀ qPos]
    linarith only [result.1, upper]

end OppermannP2
