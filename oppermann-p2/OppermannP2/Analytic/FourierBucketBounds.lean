import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Bound the reciprocal mass of an arithmetic block by its two
endpoints. The distant Fourier blocks then need two divisions each. -/

namespace OppermannP2.FourierBucketBounds

open Finset

private theorem reciprocal_secant {a b x : ℝ} (ap : 0 < a) (lo : a ≤ x) (hi : x ≤ b) :
    1/x ≤ (a+b-x)/(a*b) := by
  have xp := ap.trans_le lo
  have bp := xp.trans_le hi
  apply (div_le_div_iff₀ xp (mul_pos ap bp)).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

/-- Arithmetic-block reciprocal mass, with `count+1` terms. This is the
trapezoid of the two endpoint reciprocals times the number of terms. -/
theorem reciprocal_arithmetic_sum_le {a step : ℝ} (ap : 0 < a) (sp : 0 ≤ step) (count : ℕ) :
    ∑ i ∈ range (count+1), 1/(a+step*(i:ℝ)) ≤
      (count+1:ℕ)*(1/a+1/(a+step*(count:ℝ)))/2 := by
  let b := a+step*(count:ℝ)
  let f (i : ℕ) := 1/(a+step*(i:ℝ))
  let S := range (count+1)
  have swap : (∑ i ∈ S, f (count-i)) = ∑ i ∈ S, f i := by
    simpa only [S, Nat.add_sub_cancel] using sum_range_reflect f (count+1)
  have pair (i : ℕ) (hi : i ∈ S) : f i+f (count-i) ≤ 1/a+1/b := by
    have inRange : i ≤ count := by simpa [S, Nat.lt_succ_iff] using hi
    have lo (k : ℕ) : a ≤ a+step*(k:ℝ) := le_add_of_nonneg_right (mul_nonneg sp (Nat.cast_nonneg _))
    have up (k : ℕ) (hk : k ≤ count) : a+step*(k:ℝ) ≤ b := by
      dsimp [b]
      gcongr
    have one := reciprocal_secant ap (lo i) (up i inRange)
    have two := reciprocal_secant ap (lo (count-i)) (up (count-i) (Nat.sub_le ..))
    have eq : (a+step*(i:ℝ)) + (a+step*((count-i:ℕ):ℝ)) = a+b := by
      dsimp [b]
      rw [Nat.cast_sub inRange]
      ring
    have endpoints : 1/a+1/b = (a+b)/(a*b) := by
      have bp : 0 < b := ap.trans_le (lo count)
      field_simp
      ring
    calc
      _ ≤ (a+b-(a+step*(i:ℝ)))/(a*b) + (a+b-(a+step*((count-i:ℕ):ℝ)))/(a*b) :=
        add_le_add one two
      _ = _ := by rw [endpoints, ← add_div]; congr 1; linarith only [eq]
  have total := sum_le_sum (s:=S) (fun i hi => pair i hi)
  rw [sum_add_distrib, swap, sum_const, nsmul_eq_mul] at total
  simp only [S, card_range] at total
  change (∑ i ∈ range (count+1), f i) ≤ _
  linarith only [total]

section Grouping

variable {ι κ : Type*} [DecidableEq κ]

/-- The grouped mass is the sum of the coefficients with the same
frequency address. -/
def blockMass (S : Finset ι) (address : ι → κ) (f : ι → ℝ) (v : κ) : ℝ :=
  ∑ i ∈ S.filter (fun i => address i = v), f i

private theorem sum_blocks (S : Finset ι) (address : ι → κ) (f : ι → ℝ) (w : κ → ℝ) :
    (∑ i ∈ S, f i*w (address i)) = ∑ v ∈ S.image address, blockMass S address f v*w v := by
  symm
  simp only [blockMass, sum_mul]
  calc
    _ = ∑ v ∈ S.image address, ∑ i ∈ S with address i = v, f i * w (address i) := by
      exact sum_congr rfl (fun v _ => sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2]))
    _ = _ := sum_fiberwise_of_maps_to (fun i => mem_image_of_mem address) _

/-- Replacing the shift multiplier by its upper envelope on a block
gives a convolution only of the grouped masses. -/
theorem triple_block_majorant (A B C : Finset ι) (address : ι → κ)
    (a b c : ι → ℝ) (w : ι → ι → ι → ℝ) (upper : κ → κ → κ → ℝ)
    (an : ∀ x ∈ A, 0 ≤ a x) (bn : ∀ y ∈ B, 0 ≤ b y) (cn : ∀ z ∈ C, 0 ≤ c z)
    (dom : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, w x y z ≤ upper (address x) (address y) (address z)) :
    (∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C, a x*b y*c z*w x y z) ≤
    ∑ p ∈ A.image address, ∑ q ∈ B.image address, ∑ r ∈ C.image address,
      blockMass A address a p * blockMass B address b q * blockMass C address c r * upper p q r := by
  calc
    _ ≤ ∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C, a x*b y*c z*upper (address x) (address y) (address z) :=
      sum_le_sum (fun x hx => sum_le_sum (fun y hy => sum_le_sum (fun z hz =>
        mul_le_mul_of_nonneg_left (dom x hx y hy z hz) (mul_nonneg (mul_nonneg (an x hx) (bn y hy)) (cn z hz)))))
    _ = ∑ x ∈ A, a x * ∑ y ∈ B, b y * ∑ z ∈ C, c z * upper (address x) (address y) (address z) := by
      simp_rw [mul_sum, mul_assoc]
    _ = ∑ x ∈ A, a x * ∑ y ∈ B, b y * ∑ r ∈ C.image address,
        blockMass C address c r * upper (address x) (address y) r := by
      refine sum_congr rfl fun x _ => congrArg (a x * ·) (sum_congr rfl fun y _ => ?_)
      exact congrArg (b y * ·) (sum_blocks C address c (upper (address x) (address y)))
    _ = ∑ x ∈ A, a x * ∑ q ∈ B.image address, blockMass B address b q *
        ∑ r ∈ C.image address, blockMass C address c r * upper (address x) q r := by
      refine sum_congr rfl fun x _ => congrArg (a x * ·) ?_
      exact sum_blocks B address b (fun q =>
        ∑ r ∈ C.image address, blockMass C address c r * upper (address x) q r)
    _ = ∑ p ∈ A.image address, blockMass A address a p * ∑ q ∈ B.image address,
        blockMass B address b q * ∑ r ∈ C.image address, blockMass C address c r * upper p q r :=
      sum_blocks A address a (fun p => ∑ q ∈ B.image address,
        blockMass B address b q * ∑ r ∈ C.image address, blockMass C address c r * upper p q r)
    _ = _ := by
      simp_rw [mul_sum, mul_assoc]

end Grouping

/-- Center the unsigned index to the nearest block, then restore the
sign. Ties may choose either of the two neighboring centers. -/
def frequencyBlock (width : ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k then ((k.natAbs + width/2)/width : ℕ) else -(((k.natAbs + width/2)/width : ℕ):ℤ)

theorem frequencyBlock_error (width : ℕ) (positive : 0 < width) (k : ℤ) :
    |k-(width:ℤ)*frequencyBlock width k| ≤ ((width/2:ℕ):ℤ) := by
  let d := k.natAbs
  let q := (d+width/2)/width
  let r := (d+width/2)%width
  have identity : (r:ℤ)+(width:ℤ)*q = (d:ℤ)+(width/2:ℕ) := by
    exact_mod_cast Nat.mod_add_div (d+width/2) width
  have remainder := Nat.mod_lt (d+width/2) positive
  have signed : |(d:ℤ)-(width:ℤ)*q| ≤ ((width/2:ℕ):ℤ) := by
    apply abs_le.mpr
    have low : (0:ℤ) ≤ (r:ℤ) := Int.natCast_nonneg _
    have high : (r:ℤ) < width := by exact_mod_cast remainder
    omega
  unfold frequencyBlock
  split_ifs with sign
  · simpa only [q, d, Int.natAbs_of_nonneg sign] using signed
  · have nk : (d:ℤ) = -k := by
      simpa only [Int.natAbs_neg, d] using Int.natAbs_of_nonneg (neg_nonneg.mpr (le_of_not_ge sign))
    change |k-(width:ℤ)*(-(q:ℤ))| ≤ _
    rw [mul_neg, sub_neg_eq_add, show k+(width:ℤ)*q = -((d:ℤ)-(width:ℤ)*q) by rw [nk]; ring, abs_neg]
    exact signed

theorem frequencyBlock_triple_error (width : ℕ) (positive : 0 < width) (i j k : ℤ) :
    |(i+j+k)-(width:ℤ)*(frequencyBlock width i + frequencyBlock width j + frequencyBlock width k)|
      ≤ 3 * ((width/2:ℕ):ℤ) := by
  let err (a : ℤ) := a-(width:ℤ)*frequencyBlock width a
  have equality : (i+j+k)-(width:ℤ)*
      (frequencyBlock width i + frequencyBlock width j + frequencyBlock width k) =
      (err i + err j) + err k := by dsimp [err]; ring
  rw [equality]
  calc
    _ ≤ |err i + err j| + |err k| := abs_add_le _ _
    _ ≤ |err i| + |err j| + |err k| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by
      have hi := frequencyBlock_error width positive i
      have hj := frequencyBlock_error width positive j
      have hk := frequencyBlock_error width positive k
      change |err i| ≤ _ at hi
      change |err j| ≤ _ at hj
      change |err k| ≤ _ at hk
      omega

/-- The finite frequency correction combines a decreasing reciprocal
term and an increasing linear term on the same sum-frequency window. -/
theorem shift_envelope_on_window {lo hi d reciprocal linear : ℝ}
    (loPos : 0 < lo) (loD : lo ≤ d) (dHi : d ≤ hi)
    (reciprocalNonneg : 0 ≤ reciprocal) (linearNonneg : 0 ≤ linear) :
    min 1 (reciprocal/d + linear*d) ≤ min 1 (reciprocal/lo + linear*hi) :=
  min_le_min_left _ (add_le_add (div_le_div_of_nonneg_left reciprocalNonneg loPos loD)
    (mul_le_mul_of_nonneg_left dHi linearNonneg))

#print axioms reciprocal_arithmetic_sum_le
#print axioms triple_block_majorant
#print axioms frequencyBlock_triple_error
#print axioms shift_envelope_on_window

end OppermannP2.FourierBucketBounds
