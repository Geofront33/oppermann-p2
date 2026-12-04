import OppermannP2.Analytic.D9CoarseMarked

/-! Turn a total over runs into the integer debit for one marked prime bit. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget BrunFourier D9Terminal
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open HalfTable (halfTableVolume)
open LegendreP2.DyadicPrimeMass (Theta4)
open private D9Terminal.unitWeight D9Terminal.mark_word_pos D9Terminal.covers
  D9Terminal.normalization from OppermannP2.Analytic.D9TerminalSpatial
open private BrunMarkedAdapter.rescale_prime_axis from OppermannP2.Analytic.BrunMarkedAdapter

theorem marked_sound_of_real_total {anchor : Anchor} {n A i j : ℕ} {fee : ℝ} (theta : Theta4)
    (wide : 160≤anchor.cutoff) (hn : 1999≤n) (hi : i∈anchor.bits) (validLevel : 9≤j)
    (total : (∑ r∈Icc 0 (lastBit j), |halfTentRectangle n A (moduliInBit anchor j r)
      (primesInBit anchor i) sieveSign (D9Terminal.unitWeight anchor i)|/sqrt ((n:ℝ)^2+2*n)) ≤ fee) :
    |halfTentRectangle n A (upperModuli anchor.cutoff j) (primesInBit anchor i) sieveSign (weight anchor.mark)| ≤
      value (markWord anchor i)*(value (normalizationWord anchor)*fee)*halfTableVolume n anchor.cutoff := by
  let P := primesInBit anchor i
  let D := upperModuli anchor.cutoff j
  let W := value (markWord anchor i)
  let S := sqrt ((n:ℝ)^2+2*n)
  let V := halfTableVolume n anchor.cutoff
  let norm : ℝ := (31:ℝ)/50*anchor.cutoff
  let boxes := Icc 0 (lastBit j)
  let weights := D9Terminal.unitWeight anchor i
  let cells (r : ℕ) := halfTentRectangle n A (moduliInBit anchor j r) P sieveSign weights
  have Wp : 0<W := D9Terminal.mark_word_pos hi
  have Sp : 0<S := by
    have pos : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
    dsimp [S]
    positivity
  have pieces : (∑ r∈boxes, cells r)=halfTentRectangle n A D P sieveSign weights :=
    BrunLedger.modulus_partition n A D P boxes sieveSign weights (fun _ hd => D9Terminal.covers validLevel hd)
  change (∑ r∈boxes, |cells r|/S)≤fee at total
  have fee_nonnegative : 0 ≤ fee := (sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) Sp.le).trans total
  rw [←sum_div] at total
  have sumBound : (∑ r∈boxes, |cells r|)≤fee*S := (div_le_iff₀ Sp).mp total
  have normalized : S≤norm*V := D9Terminal.normalization theta wide hn
  have normWord : norm≤value (normalizationWord anchor) := by
    have bound := fractionWord_sound (248*anchor.cutoff) 400 (by decide)
    unfold normalizationWord norm
    convert bound using 1
    push_cast
    ring
  have Vpos : 0≤V := volume_nonneg anchor n
  have price : |halfTentRectangle n A D P sieveSign weights|≤
      (value (normalizationWord anchor)*fee)*V := calc
    _ ≤ fee*S := by rw [←pieces]; exact (abs_sum_le_sum_abs _ _).trans sumBound
    _ ≤ fee*(norm*V) := mul_le_mul_of_nonneg_left normalized fee_nonnegative
    _ = (norm*fee)*V := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right normWord fee_nonnegative) Vpos
  have scaled : |halfTentRectangle n A D P sieveSign (weight anchor.mark)|=
      W*|halfTentRectangle n A D P sieveSign weights| := by
    rw [BrunMarkedAdapter.rescale_prime_axis n A D P sieveSign (weight anchor.mark) W Wp.ne',
      abs_mul,abs_of_nonneg Wp.le]
    rfl
  rw [scaled]
  exact (mul_le_mul_of_nonneg_left price Wp.le).trans_eq (mul_assoc _ _ _).symm

theorem marked_sound_of_total {anchor : Anchor} {n A i j debit : ℕ} (theta : Theta4)
    (wide : 160≤anchor.cutoff) (hn : 1999≤n) (hi : i∈anchor.bits) (validLevel : 9≤j)
    (total : (∑ r∈Icc 0 (lastBit j), |halfTentRectangle n A (moduliInBit anchor j r)
      (primesInBit anchor i) sieveSign (D9Terminal.unitWeight anchor i)|/sqrt ((n:ℝ)^2+2*n)) ≤ value debit) :
    |halfTentRectangle n A (upperModuli anchor.cutoff j) (primesInBit anchor i) sieveSign (weight anchor.mark)| ≤
      value (productWord (markWord anchor i) (productWord (normalizationWord anchor) debit))*
        halfTableVolume n anchor.cutoff := by
  refine (marked_sound_of_real_total theta wide hn hi validLevel total).trans ?_
  apply mul_le_mul_of_nonneg_right _ (volume_nonneg anchor n)
  exact (mul_le_mul_of_nonneg_left (productWord_sound _ _) (D9Terminal.mark_word_pos hi).le).trans
    (productWord_sound _ _)

#print axioms marked_sound_of_real_total
#print axioms marked_sound_of_total

end OppermannP2.D9CoarseProfile
