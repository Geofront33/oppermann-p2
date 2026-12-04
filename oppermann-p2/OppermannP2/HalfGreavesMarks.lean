import OppermannP2.HalfGreavesSquare
import OppermannP2.Analytic.ExplicitPrimeEstimates
import LegendreP2.GreavesMarkSum

/-! Sum the physical Greaves cell prices without a Dusart premise. The
existing integer suffix words are justified by the one-sided reciprocal
error from the two Chebyshev inequalities. -/

namespace OppermannP2.HalfGreaves

open Finset Real
open LegendreP2.Cutpoints
open LegendreP2.MarkBuckets (bucket bucket_eq envelope total)
open LegendreP2.PrimeMass (abel_upper bin_eq)
open LegendreP2.DusartReduction (D)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot mixed_difference_upper)
open private step from LegendreP2.MarkBuckets
open private bucket_iff bucket_sub partition small_cell from LegendreP2.GreavesMarkSum

noncomputable section

private theorem base_edge : edge 2816 = (2:ℝ)^22 := by
  norm_num [edge, show (2816:ℝ)/128 = (22:ℕ) by norm_num, Real.rpow_natCast]

private theorem loglog_edge {y : ℝ} (hy : 0 < y) :
    log (log (edge y)) = log y - log 128 + log (log 2) := by
  rw [edge, Real.log_rpow (by norm_num), Real.log_mul (by positivity) (by positivity),
    Real.log_div hy.ne' (by norm_num)]

/-- Bound the running reciprocal-prime error from score 2816 with the
exact rational headroom already present in the integer suffix words. -/
theorem mark_prefix_error (theta : Theta4) (root : ThetaRoot) (k : ℕ) :
    cumulative ⌊edge (2816+k : ℕ)⌋₊ - cumulative ⌊edge (2816 : ℕ)⌋₊ -
      (log (2816+k : ℕ) - log (2816 : ℕ)) ≤ 400000/(69*22)^3 := by
  have e0 : edge (2816:ℕ) = (2:ℝ)^22 := by exact base_edge
  have lower : edge (2816:ℕ) ≤ edge (2816+k:ℕ) := by
    unfold edge
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right 2816 k) (by norm_num)
  have loglo : (15:ℝ) ≤ log (edge (2816:ℕ)) := by
    rw [e0, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_gt_d9]
  have sqlo : (2048:ℝ) ≤ sqrt (edge (2816:ℕ)) := by
    rw [e0]
    exact (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have a := mixed_difference_upper theta root (a := edge (2816:ℕ))
    (b := edge (2816+k:ℕ)) (by rw [e0]; norm_num) lower
    (by norm_num) loglo (by norm_num) sqlo
  unfold D at a
  rw [loglog_edge (by positivity), loglog_edge (by norm_num)] at a
  have hm : (2:ℝ)/(15*2048)+0.00001874 ≤ 400000/(69*22)^3 := by norm_num
  linarith only [a, hm]

/-- The exact reciprocal prefix bound used by the marked-prime words. -/
def MarkPrefixBound : Prop :=
  ∀ k : ℕ,
    cumulative ⌊edge (2816+k : ℕ)⌋₊ - cumulative ⌊edge (2816 : ℕ)⌋₊ -
      (log (2816+k : ℕ) - log (2816 : ℕ)) ≤ 400000/(69*22)^3

/-- Physical reciprocal-prime buckets with a decreasing price envelope.
The proof uses the checked prefix error and the archived Abel identity. -/
theorem mark_upper_of_prefix (prefixError : MarkPrefixBound) (K : ℕ) (w : ℕ → ℝ)
    (hpos : ∀ k ≤ K, 0 ≤ w k) (hmono : ∀ k < K, w (k+1) ≤ w k) :
    (∑ k ∈ range K, w k * (∑ p ∈ bucket (2816+k) (2816+(k+1)), (1:ℝ)/p)) ≤
      (∑ k ∈ range K, w k/(2816+k : ℕ)) + w 0*(400000/(69*22)^3) := by
  let A (k : ℕ) := cumulative ⌊edge (2816+k : ℕ)⌋₊
  let L (k : ℕ) := log (2816+k : ℕ)
  let E (k : ℕ) := A k-A 0-(L k-L 0)
  let err : ℝ := 400000/(69*22)^3
  have running (k : ℕ) : E k ≤ err := by simpa [E, A, L, err] using prefixError k
  have abel := abel_upper K w E err hmono (fun k _ => running k)
  have e0 : E 0 = 0 := by simp [E]
  rw [e0, sub_zero] at abel
  have tail := mul_nonneg (hpos K le_rfl) (sub_nonneg.mpr (running K))
  have each (k : ℕ) (hk : k < K) : w k*(L (k+1)-L k) ≤ w k/(2816+k : ℕ) := by
    have pos : 0 < ((2816+k:ℕ):ℝ) := by positivity
    have ps : 0 < ((2816+(k+1):ℕ):ℝ) := by positivity
    have hl := Real.log_le_sub_one_of_pos (div_pos ps pos)
    rw [Real.log_div ps.ne' pos.ne'] at hl
    have hdiff : ((2816+(k+1):ℕ):ℝ)/(2816+k : ℕ) - 1 = 1/(2816+k : ℕ) := by
      field_simp
      push_cast
      ring
    rw [hdiff] at hl
    simpa [L, div_eq_mul_inv] using mul_le_mul_of_nonneg_left hl (hpos k hk.le)
  have hs := sum_le_sum (s := range K) (fun k h => each k (mem_range.mp h))
  have unfoldBin (k : ℕ) :
      (∑ p ∈ bucket (2816+k) (2816+(k+1)), (1:ℝ)/p) = A (k+1)-A k := by
    rw [bucket_eq _ _ (by omega) (by omega)]
    apply bin_eq
    apply Nat.floor_mono
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast (by omega : 2816+k ≤ 2816+(k+1))
  simp_rw [unfoldBin]
  have splitSum : (∑ k ∈ range K, w k*(A (k+1)-A k)) =
      (∑ k ∈ range K, w k*(E (k+1)-E k))+(∑ k ∈ range K, w k*(L (k+1)-L k)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    dsimp [E]
    ring
  rw [splitSum]
  dsimp only [err] at abel
  linear_combination abel + hs + tail

theorem mark_upper (theta : Theta4) (root : ThetaRoot) (K : ℕ) (w : ℕ → ℝ)
    (hpos : ∀ k ≤ K, 0 ≤ w k) (hmono : ∀ k < K, w (k+1) ≤ w k) :
    (∑ k ∈ range K, w k * (∑ p ∈ bucket (2816+k) (2816+(k+1)), (1:ℝ)/p)) ≤
      (∑ k ∈ range K, w k/(2816+k : ℕ)) + w 0*(400000/(69*22)^3) :=
  mark_upper_of_prefix (mark_prefix_error theta root) K w hpos hmono

/-- The exact suffix-ceiling expression from greaves.cpp applies to
the cell budgets using the same rational headroom. -/
theorem marked_suffix_of_prefix (prefixError : MarkPrefixBound) (K : ℕ) (f : ℕ → ℕ)
    (price : ℕ → ℕ → ℝ)
    (cell : ∀ k < K, ∀ p ∈ bucket (2816+k) (2816+(k+1)), price k p ≤ f k) :
    (∑ k ∈ range K, ∑ p ∈ bucket (2816+k) (2816+(k+1)), price k p/p) ≤ total K f := by
  let w (k : ℕ) : ℝ := envelope K f k
  have mono' (k : ℕ) (hk : k < K) : w (k+1) ≤ w k := by
    dsimp [w]
    exact_mod_cast step f hk ▸ (le_max_right (f k) (envelope K f (k+1)))
  have mass := mark_upper_of_prefix prefixError K w (fun _ _ => Nat.cast_nonneg _) mono'
  have lhs :
      (∑ k ∈ range K, ∑ p ∈ bucket (2816+k) (2816+(k+1)), price k p/p) ≤
        ∑ k ∈ range K, w k * (∑ p ∈ bucket (2816+k) (2816+(k+1)), (1:ℝ)/p) := by
    apply sum_le_sum
    intro k hk
    have hk' := mem_range.mp hk
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    rw [← div_eq_mul_one_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have henv : f k ≤ envelope K f k := by rw [step f hk']; exact le_max_left ..
    exact (cell k hk' p hp).trans (by dsimp [w]; exact_mod_cast henv)
  apply (lhs.trans mass).trans
  unfold total
  push_cast
  apply add_le_add
  · exact sum_le_sum fun k _ => by simpa [w] using
      LegendreP2.FiniteTriangle.up_real (envelope K f k) (2816+k) (by omega)
  · have h := LegendreP2.FiniteTriangle.up_real (400000*envelope K f 0) ((69*22)^3) (by norm_num)
    push_cast at h
    dsimp only [w]
    convert h using 1
    ring

theorem marked_suffix (theta : Theta4) (root : ThetaRoot) (K : ℕ) (f : ℕ → ℕ)
    (price : ℕ → ℕ → ℝ)
    (cell : ∀ k < K, ∀ p ∈ bucket (2816+k) (2816+(k+1)), price k p ≤ f k) :
    (∑ k ∈ range K, ∑ p ∈ bucket (2816+k) (2816+(k+1)), price k p/p) ≤ total K f :=
  marked_suffix_of_prefix (mark_prefix_error theta root) K f price cell

private theorem score_lt_edge {p : ℕ} (hp : p.Prime) (Y : ℝ) :
    LegendreP2.Greaves.score p < Y ↔ (p:ℝ) < edge Y := by
  unfold LegendreP2.Greaves.score edge
  rw [← Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ) < 2)
    (by exact_mod_cast hp.pos)]
  constructor <;> intro h <;> linarith

private theorem fee_nonneg {n a p : ℕ} {z Y : ℝ} (hz : 0 < z)
    (rough : (256:ℝ) ≤ LegendreP2.Greaves.score z) : 0 ≤ fee n a p z Y := by
  classical
  unfold fee weightedMultiples
  apply sum_nonneg
  intro m hm
  split_ifs
  · apply mul_nonneg (peak_nonneg n a m)
    apply LegendreP2.Greaves.charge_nonneg
    intro q hq
    exact rough.trans (LegendreP2.Greaves.score_mono hz
      ((SievePointwise.mem_halfSupport.mp hm).2 q
        (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)))
  · exact le_rfl

def markPrice (Q n a p : ℕ) (z Y : ℝ) : ℝ :=
  (p:ℝ) * ((Q:ℝ) / (2 * halfRadius n : ℕ)) * fee n a p z Y / Y

/-- Each price word bounds the actual half-window mark in its score cell.
Combining these words uses exact small-prime mass and the checked large
suffix. The small-prime mass can also be replaced by any larger certified
integer cell mass. -/
theorem markSum_sound_of_prefix (prefixError : MarkPrefixBound)
    {Q n a bits Y : ℕ} (hq : 0 < Q) (bitsMin : 2 ≤ bits)
    (low : 128*bits ≤ 2816) (high : 2816 ≤ Y) (cost : ℕ → ℕ)
    (prices : ∀ k, 128*bits ≤ k → k < Y → ∀ p ∈ bucket k (k+1),
      markPrice Q n a p ((2:ℝ)^bits) Y ≤ cost k) :
    (Q:ℝ) / (2 * halfRadius n : ℕ) *
      (∑ p ∈ markedPrimes n a ((2:ℝ)^bits) Y, fee n a p ((2:ℝ)^bits) Y) / Y ≤
      LegendreP2.Greaves.markSum Q (128*bits) Y cost := by
  let Z := 128*bits
  let z := (2:ℝ)^bits
  let f := fun p => markPrice Q n a p z Y / p
  have ez : edge (Z:ℕ) = z := by
    dsimp [Z, z, edge]
    push_cast
    rw [show 128*(bits:ℝ)/128 = (bits:ℝ) by ring, Real.rpow_natCast]
  have subset : markedPrimes n a z Y ⊆ bucket Z Y := by
    intro p hp
    obtain ⟨hl, hu⟩ := mem_filter.mp hp
    obtain ⟨_, pr, bot⟩ := mem_filter.mp hl
    exact bucket_iff.mpr ⟨pr, ez.symm ▸ bot, (score_lt_edge pr Y).mp hu⟩
  have nn (p : ℕ) : 0 ≤ f p := by
    have hz : 0 < z := by dsimp [z]; positivity
    have rough : (256:ℝ) ≤ LegendreP2.Greaves.score z := by
      rw [score_pow_two]
      exact_mod_cast (by omega : 256 ≤ 128*bits)
    have fee := fee_nonneg (n := n) (a := a) (p := p) (Y := Y) hz rough
    dsimp [f, markPrice]
    positivity
  have dll :
      (Q:ℝ) / (2 * halfRadius n : ℕ) * (∑ p ∈ markedPrimes n a z Y, fee n a p z Y) / Y =
        ∑ p ∈ markedPrimes n a z Y, f p := by
    rw [mul_sum, sum_div]
    apply sum_congr rfl
    intro p hp
    have hp' : p.Prime := (bucket_iff.mp (subset hp)).1
    have pp : (p:ℝ) ≠ 0 := by exact_mod_cast hp'.ne_zero
    dsimp only [f, markPrice]
    field_simp [pp]
  have sm := sum_le_sum (s := range (2816-Z)) (fun j hj =>
    small_cell hq (fun p => markPrice Q n a p z Y) (cost (Z+j))
      (prices (Z+j) (by dsimp [Z]; omega) (by have := mem_range.mp hj; dsimp [Z] at *; omega)))
  have big := marked_suffix_of_prefix prefixError (Y-2816) (fun j => cost (2816+j))
    (fun _ p => markPrice Q n a p z Y)
    (fun j hj p hp => prices (2816+j) (by omega) (by omega) p hp)
  have se := partition Z (2816-Z) f
  have be := partition 2816 (Y-2816) f
  rw [Nat.add_sub_of_le low] at se
  rw [Nat.add_sub_of_le high] at be
  rw [dll]
  apply (sum_le_sum_of_subset_of_nonneg subset (fun p _ _ => nn p)).trans
  rw [← bucket_sub low high f, ← se, ← be, LegendreP2.Greaves.markSum, Nat.cast_add, Nat.cast_sum]
  exact add_le_add sm big

theorem markSum_sound (theta : Theta4) (root : ThetaRoot)
    {Q n a bits Y : ℕ} (hq : 0 < Q) (bitsMin : 2 ≤ bits)
    (low : 128*bits ≤ 2816) (high : 2816 ≤ Y) (cost : ℕ → ℕ)
    (prices : ∀ k, 128*bits ≤ k → k < Y → ∀ p ∈ bucket k (k+1),
      markPrice Q n a p ((2:ℝ)^bits) Y ≤ cost k) :
    (Q:ℝ) / (2 * halfRadius n : ℕ) *
      (∑ p ∈ markedPrimes n a ((2:ℝ)^bits) Y, fee n a p ((2:ℝ)^bits) Y) / Y ≤
      LegendreP2.Greaves.markSum Q (128*bits) Y cost :=
  markSum_sound_of_prefix (mark_prefix_error theta root) hq bitsMin low high cost prices


end

end OppermannP2.HalfGreaves
