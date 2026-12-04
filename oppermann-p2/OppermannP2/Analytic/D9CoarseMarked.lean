import OppermannP2.Analytic.D9CoarseGeometry

/-! Sum the individually quoted modulus bits for one ordinary marked-prime row. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget BrunFourier D9Terminal
open D9TerminalFirst (primeDensityWord)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign sieveSign_abs_le)
open HalfTable (halfTableVolume)
open LegendreP2.DyadicPrimeMass (Theta4)
open private D9Terminal.prime_box D9Terminal.modulus_box D9Terminal.prime_count D9Terminal.prime_mem
  D9Terminal.unitWeight D9Terminal.unitWeight_abs D9Terminal.mark_word_pos D9Terminal.covers
  D9Terminal.normalization from OppermannP2.Analytic.D9TerminalSpatial
open private BrunMarkedAdapter.rescale_prime_axis from OppermannP2.Analytic.BrunMarkedAdapter

set_option maxHeartbeats 1200000

private theorem nonnegative (w : ℕ) : 0 ≤ value w := by unfold value; positivity

def markedWord (anchor : Anchor) (i j : ℕ) (density : ℕ → ℕ) (methods : ℕ → Method) : ℕ :=
  productWord (markWord anchor i) (∑ r ∈ Icc 0 (lastBit j),
    productWord (normalizationWord anchor) ((methods r).word (density r) (primeDensityWord i)))

private theorem sum_words {idx : Finset ℕ} (f : ℕ → ℕ) :
    (∑ r ∈ idx, value (f r)) = value (∑ r ∈ idx, f r) := by
  simp [value, Finset.sum_div]

theorem marked_sound {anchor : Anchor} {n A i j a : ℕ}
    (theta : Theta4) (wide : 160 ≤ anchor.cutoff) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (hi : i ∈ anchor.bits) (validLevel : 9 ≤ j) (density : ℕ → ℕ) (methods : ℕ → Method)
    (densities : ∀ r ∈ Icc 0 (lastBit j), ((moduliInBit anchor j r).card:ℝ) ≤ value (density r)*(2:ℝ)^r)
    (checked : ∀ r ∈ Icc 0 (lastBit j), (methods r).valid i r a) :
    |halfTentRectangle n A (upperModuli anchor.cutoff j) (primesInBit anchor i) sieveSign (weight anchor.mark)| ≤
      value (markedWord anchor i j density methods)*halfTableVolume n anchor.cutoff := by
  let P := primesInBit anchor i
  let D := upperModuli anchor.cutoff j
  let W := value (markWord anchor i)
  let S := sqrt ((n:ℝ)^2+2*n)
  let V := halfTableVolume n anchor.cutoff
  let normalization : ℝ := (31:ℝ)/50*anchor.cutoff
  let words (r : ℕ) := (methods r).word (density r) (primeDensityWord i)
  let boxes := Icc 0 (lastBit j)
  let weights := D9Terminal.unitWeight anchor i
  have volume := volume_nonneg anchor n
  have Wp : 0 < W := D9Terminal.mark_word_pos hi
  have Sp : 0 < S := by
    have npos : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
    dsimp [S]
    positivity
  have pieces := BrunLedger.modulus_partition n A D P boxes sieveSign weights
    (fun _ hd => D9Terminal.covers validLevel hd)
  have cell (r : ℕ) (hr : r ∈ boxes) :
      |halfTentRectangle n A (moduliInBit anchor j r) P sieveSign weights| ≤ value (words r)*S := by
    have q := D9Terminal.prime_count theta wide hi
    push_cast at q
    refine (div_le_iff₀ Sp).mp ((methods r).sound (checked r hr) hn hA score P (moduliInBit anchor j r)
      weights sieveSign (D9Terminal.prime_box wide hi) (D9Terminal.modulus_box r)
      (fun _ hp => (D9Terminal.prime_mem wide hi hp).1) (fun _ hp => D9Terminal.unitWeight_abs wide hi hp)
      (fun d _ => sieveSign_abs_le d) q (densities r hr))
  have norm : S ≤ normalization*V := D9Terminal.normalization theta wide hn
  have normWord : normalization ≤ value (normalizationWord anchor) := by
    have h := fractionWord_sound (248*anchor.cutoff) 400 (by decide)
    unfold normalizationWord normalization
    convert h using 1
    push_cast
    ring
  have fee (r : ℕ) : value (words r)*normalization ≤
      value (productWord (normalizationWord anchor) (words r)) := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right normWord (nonnegative _)).trans (productWord_sound _ _)
  have scaled : |halfTentRectangle n A D P sieveSign (weight anchor.mark)| =
      W*|halfTentRectangle n A D P sieveSign weights| := by
    rw [BrunMarkedAdapter.rescale_prime_axis n A D P sieveSign (weight anchor.mark) W Wp.ne',
      abs_mul, abs_of_nonneg Wp.le]
    rfl
  change (∑ r ∈ boxes, halfTentRectangle n A (moduliInBit anchor j r) P sieveSign weights) = _ at pieces
  have priceSum : |halfTentRectangle n A D P sieveSign weights| ≤
      value (∑ r ∈ boxes, productWord (normalizationWord anchor) (words r))*V := by
    rw [← pieces, ← sum_words]
    have each (r : ℕ) (hr : r ∈ boxes) := calc
      |halfTentRectangle n A (moduliInBit anchor j r) P sieveSign weights| ≤ value (words r)*S := cell r hr
      _ ≤ value (words r)*(normalization*V) := mul_le_mul_of_nonneg_left norm (nonnegative _)
      _ = (value (words r)*normalization)*V := by ring
      _ ≤ value (productWord (normalizationWord anchor) (words r))*V :=
        mul_le_mul_of_nonneg_right (fee r) volume
    exact ((abs_sum_le_sum_abs _ _).trans (sum_le_sum each)).trans_eq (Finset.sum_mul ..).symm
  rw [scaled]
  apply (mul_le_mul_of_nonneg_left priceSum Wp.le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (productWord_sound _ _) volume

#print axioms marked_sound

end OppermannP2.D9CoarseProfile
