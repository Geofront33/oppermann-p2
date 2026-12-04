import OppermannP2.Analytic.AdaptiveWords
import OppermannP2.Analytic.TailA8Upstream

/-! The adaptive D9 recurrence uses the same degree-eighteen reciprocal packets
as C++ `arithmetic/marked.hpp` and `prime_mass_coeff.hpp` through score 248. -/

namespace OppermannP2.AdaptiveCoefficients

open Finset LegendreP2 BlockSieve Rosser.Groups DyadicRosserSchedule AdaptiveWords
open scoped Classical

/-- The exact, bank, and corrected Büthe packets all refer to the actual
prime score bucket. The first D9 row uses the prefix ending at 190. -/
theorem packet_sound (root : ExplicitPrimeEstimates.ThetaRoot) {v : ℕ} (hv : v ≤ 248) :
    (packet v).Sound (bucket v) := by
  unfold packet bucket
  split_ifs with hs hb
  · exact smallPacket_sound hs
  · exact (show v-1+1=v by omega) ▸ bankPacket_sound (k:=v-1) (by omega) (by omega)
  · exact (show v-1+1=v by omega) ▸ TailA8Sound.correctedButhePacket_sound
      (TailA8Upstream.butheA8_of_thetaRoot root) (k:=v-1) (by omega) (by omega)

/-- All words consumed by an adaptive recurrence step bound their exact
real coefficients, truncation loss, and reciprocal Euler factor. -/
theorem step_coefficients (root : ExplicitPrimeEstimates.ThetaRoot) {v order : ℕ}
    (hv : v ≤ 248) (ho : order < 18) :
    (∀ i ∈ range (order+1), coeff (bucket v) i ≤ value ((packet v).ell i)) ∧
    (V (bucket v))⁻¹ ≤ value (packet v).rho ∧
    (-1:ℝ)^order * (partialSum (bucket v) order - V (bucket v)) ≤
      value ((packet v).fail (order+1)) := by
  have sound := packet_sound root hv
  exact ⟨fun i hi => sound.coeff i (by have := mem_range.mp hi; omega),
    sound.product, sound.failure order ho⟩

/-- The first marked bin of the archived A=1956 row uses cutoff score 190
and upper level 828. The terminal step only reads orders 0, 2, and 4. -/
theorem firstColumn_words :
    (packet 190).ell 0 = 281474976710656 ∧
    (packet 190).ell 1 = 1485361887455 ∧
    (packet 190).ell 2 = 3919175983 ∧
    (packet 190).ell 3 = 6893917 ∧
    (packet 190).ell 4 = 9095 ∧
    (packet 190).fail 1 = 1481449703086 ∧
    (packet 190).fail 3 = 6884833 ∧
    (packet 190).fail 5 = 10 ∧
    (packet 190).rho = 282964264680159 := by
  decide +kernel

/-- The coefficient words at the end of the actual first D9 prefix. -/
theorem firstColumn_coefficients (root : ExplicitPrimeEstimates.ThetaRoot) :
    let B := bucket 190
    (∀ i ∈ range 5, coeff B i ≤ value ((packet 190).ell i)) ∧
    (V B)⁻¹ ≤ value 282964264680159 ∧
    (∀ order ∈ ({0,2,4} : Finset ℕ),
      (-1:ℝ)^order * (partialSum B order - V B) ≤ value ((packet 190).fail (order+1))) := by
  refine ⟨(step_coefficients root (by decide : 190 ≤ 248) (by decide : 4 < 18)).1, ?_, ?_⟩
  · rw [←firstColumn_words.2.2.2.2.2.2.2.2]
    exact (packet_sound root (by decide : 190 ≤ 248)).product
  · intro order ho
    exact (packet_sound root (by decide : 190 ≤ 248)).failure order (by simp at ho; omega)

/-- The deficit-weighted recurrence takes the smaller of the ordinary
coefficient and the directed product of previous coefficient and mass. -/
def weighted (ordinary : Packet) (mass : ℕ) : ℕ → ℕ
  | 0 => unit
  | i+1 => min (ordinary.ell (i+1)) (Elementary.up (weighted ordinary mass i * mass) (unit*(i+1)))

/-- Convert a one-prime deficit mass bound into every coefficient needed
by an adaptive support update. The ordinary cap uses the same physical block. -/
theorem weighted_sound {B : Finset ℕ} {ordinary : Packet} (sound : ordinary.Sound B)
    (weight : ℕ → ℝ) (point : ∀ p ∈ B, 0 ≤ weight p ∧ weight p ≤ (p:ℝ)⁻¹)
    {mass : ℕ} (massBound : (∑ p ∈ B, weight p) ≤ value mass) {i : ℕ} (hi : i ≤ 18) :
    AdaptiveSupport.totalWeight weight (B.powersetCard i) ≤ value (weighted ordinary mass i) := by
  have s : (0:ℝ) < unit := by norm_num [unit]
  have comp (j : ℕ) (hj : j ≤ 18) : Elementary.e B weight j ≤ value (ordinary.ell j) := by
    apply le_trans _ (sound.coeff j hj)
    rw [Elementary.coeff_eq]
    apply sum_le_sum
    intro S hS
    have hs := (mem_powersetCard.mp hS).1
    exact prod_le_prod₀ (fun p hp => (point p (hs hp)).1) (fun p hp => (point p (hs hp)).2)
  change Elementary.e B weight i ≤ value (weighted ordinary mass i)
  induction i with
  | zero => simp [Elementary.e, weighted, value]
  | succ i ih =>
    have old := ih (by omega)
    have ord := comp (i+1) hi
    unfold weighted
    simp only [value, Nat.cast_min, ← min_div_div_right s.le]
    apply le_min ord
    have pointCap (p : ℕ) (hp : p∈B) : weight p ≤ 1 :=
      (point p hp).2.trans (inv_le_one_of_one_le₀ (by exact_mod_cast (sound.prime p hp).one_le))
    have each := (Elementary.adjacent_bounds B weight i (M:=1)
      (fun p hp => ⟨(point p hp).1,pointCap p hp⟩)).2
    have rhs := mul_le_mul massBound old
      (sum_nonneg (fun S hS => prod_nonneg (fun p hp => (point p ((mem_powersetCard.mp hS).1 hp)).1)))
      (div_nonneg (Nat.cast_nonneg mass) s.le)
    have next := each.trans rhs
    have pos : (0:ℝ) < (i+1:ℕ) := Nat.cast_pos.mpr (Nat.succ_pos i)
    have base : Elementary.e B weight (i+1) ≤
        value mass * value (weighted ordinary mass i) / (((i+1:ℕ):ℝ)) :=
      (le_div_iff₀ pos).mpr ((mul_comm ..).le.trans next)
    have ceil := DyadicBlockMachine.coeff_up (weighted ordinary mass i * mass) (unit * (i+1)) (by positivity)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at ceil
    calc
      _ ≤ value mass * value (weighted ordinary mass i) / (i+1) := by simpa only [Nat.cast_add, Nat.cast_one] using base
      _ = (((weighted ordinary mass i : ℕ):ℝ)*mass/((unit:ℝ)*(i+1)))/unit := by
        unfold value
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right ceil s.le

end OppermannP2.AdaptiveCoefficients
