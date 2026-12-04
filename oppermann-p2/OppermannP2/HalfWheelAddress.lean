import OppermannP2.DyadicBand

namespace OppermannP2

/-- The real quantity enclosed by a dyadic wheel grid entry, before the
extra unit reserved for rounding the half-interval radius. -/
noncomputable def halfWheelGrid (master address : ℕ) : ℝ :=
  (2 : ℝ) ^ (((address : ℝ) - 2 * master) / 16)

private theorem halfWheelGrid_power (master address : ℕ) :
    halfWheelGrid master address ^ 16 * (2 : ℝ) ^ (2 * master) = 2 ^ address := by
  unfold halfWheelGrid
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  push_cast
  rw [show ((address : ℝ) - 2 * master) / 16 * 16 + 2 * master = address by ring,
    Real.rpow_natCast]

/-- The offset of 16 in the D1 table pays for halving the tent radius.
The next fixed-point unit covers the difference between the actual
radius and the radius obtained from the lower dyadic height. -/
theorem halfWheelAddress {n a master divisor address : ℕ}
    (hn : 2 ^ 48 ≤ n) (hmaster : a ≤ master)
    (height : 2 ^ a ≤ ((n + 1) ^ 2 - 1) ^ 4)
    (addressLimit : address ≤ 2 * master + 48)
    (encoded : divisor ^ 16 * 2 ^ (2 * (master - a) + 16) ≤ 2 ^ address) :
    (divisor : ℝ) / halfRadius n ≤ halfWheelGrid master address + 1 / (2 : ℝ) ^ 43 := by
  let u := halfWheelGrid master address
  let N : ℝ := (n : ℝ) + 1
  let radius : ℝ := (halfRadius n : ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos (by norm_num) _
  have huMax : u ≤ 8 := by
    have bound : (address : ℝ) ≤ 2 * (master : ℝ) + 48 := by exact_mod_cast addressLimit
    have expBound : ((address : ℝ) - 2 * master) / 16 ≤ 3 := by linarith
    change (2 : ℝ) ^ (((address : ℝ) - 2 * master) / 16) ≤ 8
    calc
      _ ≤ (2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) expBound
      _ = 8 := by rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have hheight : (2 : ℝ) ^ (2 * a) ≤ N ^ 16 := by
    have below := height.trans
      (Nat.pow_le_pow_left (Nat.sub_le ((n + 1) ^ 2) 1) 4)
    rw [← pow_mul] at below
    have doubled := Nat.pow_le_pow_left below 2
    rw [← pow_mul, ← pow_mul, Nat.mul_comm a 2] at doubled
    change (2 : ℕ) ^ (2 * a) ≤ (n + 1) ^ 16 at doubled
    dsimp [N]
    exact_mod_cast doubled
  have hencoded : (divisor : ℝ) ^ 16 * (2 : ℝ) ^ (2 * (master - a) + 16) ≤
      (2 : ℝ) ^ address := by exact_mod_cast encoded
  have scaled : (2 * (divisor : ℝ)) ^ 16 * (2 : ℝ) ^ (2 * master) ≤
      (2 : ℝ) ^ address * N ^ 16 := calc
    _ = ((divisor : ℝ) ^ 16 * (2 : ℝ) ^ (2 * (master - a) + 16)) *
          (2 : ℝ) ^ (2 * a) := by
      have exponent : 16 + 2 * master = (2 * (master - a) + 16) + 2 * a := by omega
      rw [mul_pow]
      calc
        _ = (divisor : ℝ) ^ 16 * (2 : ℝ) ^ (16 + 2 * master) := by rw [pow_add]; ring
        _ = _ := by rw [exponent, pow_add]; ring
    _ ≤ _ := mul_le_mul hencoded hheight (by positivity) (by positivity)
  have base : 2 * (divisor : ℝ) ≤ u * N := by
    have p : 0 < (2 : ℝ) ^ (2 * master) := by positivity
    rw [← halfWheelGrid_power master address] at scaled
    change _ ≤ u ^ 16 * _ * _ at scaled
    rw [mul_right_comm (u ^ 16), ← mul_pow] at scaled
    have powBound := (mul_le_mul_iff_of_pos_right p).mp scaled
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 16 ≠ 0)).mp powBound
  have hR : n - 1 ≤ 2 * halfRadius n := by unfold halfRadius; omega
  have hWidth : N ≤ 2 * radius + 2 := by
    have lengthBound : n + 1 ≤ 2 * halfRadius n + 2 := by unfold halfRadius; omega
    dsimp [N, radius]
    exact_mod_cast lengthBound
  have lengthMin : 2 ^ 47 ≤ 2 * halfRadius n := by
    have compare : 2 ^ 47 + 1 ≤ (2 : ℕ) ^ 48 := by decide
    omega
  have lengthMinReal : (2 : ℝ) ^ 47 ≤ 2 * radius := by
    dsimp [radius]
    exact_mod_cast lengthMin
  have hr : 0 < radius := by
    have positive : (0 : ℝ) < 2 ^ 47 := by positivity
    linarith only [positive.trans_le lengthMinReal]
  have hError : 16 ≤ (2 * radius) / (2 : ℝ) ^ 43 := by
    rw [le_div_iff₀ (by positivity)]
    convert lengthMinReal using 1
    norm_num
  change (divisor : ℝ) / radius ≤ u + 1 / (2 : ℝ) ^ 43
  rw [div_le_iff₀ hr]
  have next := mul_le_mul_of_nonneg_left hWidth hu.le
  linarith only [base, next, huMax, hError, show
    2 * ((u + 1 / (2 : ℝ) ^ 43) * radius) =
      u * (2 * radius + 2) - 2 * u + (2 * radius) / (2 : ℝ) ^ 43 by ring]

/-- The rounded word encloses the ratio between the denominator and the
radius used for the wheel, after division by the modulus. -/
theorem halfWheelRadius {n a master divisor address word : ℕ}
    (hn : 2 ^ 48 ≤ n) (divisorPositive : 0 < divisor) (hmaster : a ≤ master)
    (height : 2 ^ a ≤ ((n + 1) ^ 2 - 1) ^ 4)
    (addressLimit : address ≤ 2 * master + 48)
    (encoded : divisor ^ 16 * 2 ^ (2 * (master - a) + 16) ≤ 2 ^ address)
    (rounded : (2 : ℝ) ^ 43 * halfWheelGrid master address + 1 ≤ word) :
    (2 : ℝ) ^ 43 ≤ 2 * ((halfRadius n : ℝ) / divisor) * (((word + 1) / 2 : ℕ) : ℝ) := by
  let y := (word + 1) / 2
  have radiusPositive : 0 < halfRadius n := by
    have lower : 2 ≤ n := (by decide : 2 ≤ (2 : ℕ) ^ 48).trans hn
    unfold halfRadius
    omega
  have wordBound : word ≤ 2 * y := by dsimp [y]; omega
  have modulusBound := halfWheelAddress hn hmaster height addressLimit encoded
  have rd : (0 : ℝ) < (halfRadius n : ℝ) := by exact_mod_cast radiusPositive
  have scale : (0 : ℝ) < (2 : ℝ) ^ 43 := by positivity
  have cWord : (word : ℝ) ≤ 2 * (y : ℝ) := by exact_mod_cast wordBound
  have upper : (2 : ℝ) ^ 43 * (divisor : ℝ) ≤ 2 * (y : ℝ) * (halfRadius n : ℝ) := by
    calc
      _ ≤ ((2 : ℝ) ^ 43 * halfWheelGrid master address + 1) * (halfRadius n : ℝ) := by
        have := (div_le_iff₀ rd).mp modulusBound
        calc
          _ ≤ (2 : ℝ) ^ 43 * ((halfWheelGrid master address + 1 / (2 : ℝ) ^ 43) *
              (halfRadius n : ℝ)) := mul_le_mul_of_nonneg_left this scale.le
          _ = _ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (rounded.trans cWord) rd.le
  have pd : (0 : ℝ) < divisor := by exact_mod_cast divisorPositive
  change _ ≤ 2 * ((halfRadius n : ℝ) / divisor) * (y : ℝ)
  rw [show 2 * ((halfRadius n : ℝ) / divisor) * (y : ℝ) =
    (2 * (y : ℝ) * (halfRadius n : ℝ)) / divisor by ring, le_div_iff₀ pd]
  exact upper

/-- The integer index used to read a wheel bound is a lower bound for
128 times the true radius after factoring out the modulus. -/
theorem halfWheelIndex {n a master divisor address word : ℕ}
    (hn : 2 ^ 48 ≤ n) (divisorPositive : 0 < divisor) (hmaster : a ≤ master)
    (height : 2 ^ a ≤ ((n + 1) ^ 2 - 1) ^ 4)
    (addressLimit : address ≤ 2 * master + 48)
    (encoded : divisor ^ 16 * 2 ^ (2 * (master - a) + 16) ≤ 2 ^ address)
    (rounded : (2 : ℝ) ^ 43 * halfWheelGrid master address + 1 ≤ word) :
    ((64 * (2 : ℕ) ^ 43 / ((word + 1) / 2) : ℕ) : ℝ) / 128 ≤
      (halfRadius n : ℝ) / divisor := by
  let y := (word + 1) / 2
  let j := 64 * (2 : ℕ) ^ 43 / y
  let radius := (halfRadius n : ℝ) / divisor
  have hy : 0 < (y : ℝ) := by
    have gridPos : 0 < halfWheelGrid master address := Real.rpow_pos_of_pos (by norm_num) _
    have wordPos : 0 < (word : ℝ) := lt_of_lt_of_le (by positivity) rounded
    exact_mod_cast (show 0 < y by
      have : 0 < word := by exact_mod_cast wordPos
      dsimp [y]; omega)
  have hj : j * y ≤ 64 * (2 : ℕ) ^ 43 := Nat.div_mul_le_self _ _
  have hjReal : (j : ℝ) * (y : ℝ) ≤ 64 * (2 : ℝ) ^ 43 := by exact_mod_cast hj
  have hRadius : (2 : ℝ) ^ 43 ≤ 2 * radius * (y : ℝ) :=
    halfWheelRadius hn divisorPositive hmaster height addressLimit encoded rounded
  change (j : ℝ) / 128 ≤ radius
  apply (mul_le_mul_iff_of_pos_right hy).mp
  linarith only [hjReal, hRadius, show (j : ℝ) / 128 * (y : ℝ) = (j : ℝ) * y / 128 by ring]

end OppermannP2
