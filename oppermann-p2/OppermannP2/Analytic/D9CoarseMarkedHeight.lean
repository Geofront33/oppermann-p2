import OppermannP2.Analytic.D9CoarseMethodHeight
import OppermannP2.Analytic.D9RunMarked
import OppermannP2.Analytic.D9TerminalSpatialCertificate

/-! Reuse a checked coarse marked ledger at a larger height. Rounding the
new height factor costs at most one outward unit per marked bit. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget D9Terminal
open D9TerminalFirst (primeDensityWord)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign sieveSign_abs_le)
open HalfTable (halfTableVolume)
open LegendreP2.DyadicPrimeMass (Theta4)
open private D9Terminal.prime_box D9Terminal.modulus_box D9Terminal.prime_count D9Terminal.prime_mem
  D9Terminal.unitWeight D9Terminal.unitWeight_abs from OppermannP2.Analytic.D9TerminalSpatial
open private D9Terminal.productWord_ceil from OppermannP2.Analytic.D9TerminalSpatialCertificate

theorem marked_sound_height {anchor : Anchor} {n A i j H : ℕ}
    (theta : Theta4) (wide : 160 ≤ anchor.cutoff) (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (height : anchor.height≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈anchor.bits) (validLevel : 9≤j)
    (density : ℕ→ℕ) (method : ℕ→Method)
    (densities : ∀ r∈Icc 0 (lastBit j), ((moduliInBit anchor j r).card:ℝ)≤value (density r)*(2:ℝ)^r)
    (checked : ∀ r∈Icc 0 (lastBit j), (method r).valid i r (4*anchor.height)) :
    |halfTentRectangle n A (upperModuli anchor.cutoff j) (primesInBit anchor i) sieveSign
        (weight anchor.mark)| ≤
      value (productWord (heightWord (H-anchor.height)) (markedWord anchor i j density method))*
        halfTableVolume n anchor.cutoff := by
  let box := Icc 0 (lastBit j)
  let word (r : ℕ) := (method r).word (density r) (primeDensityWord i)
  let g := heightDecay (4*anchor.height) (4*H)
  have g_nonnegative : 0≤g := (heightDecay_pos ..).le
  have value_positive (k : ℕ) : 0≤value k := by unfold value; positivity
  have prime_counts := D9Terminal.prime_count theta wide hi
  push_cast at prime_counts
  have total :
      (∑ r∈box, |halfTentRectangle n A (moduliInBit anchor j r) (primesInBit anchor i) sieveSign
        (D9Terminal.unitWeight anchor i)|/sqrt ((n:ℝ)^2+2*n)) ≤ g*(∑ r∈box,value (word r)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro r hr
    exact (method r).sound_height (checked r hr) hn side height score _ _ _ _
      (D9Terminal.prime_box wide hi) (D9Terminal.modulus_box r)
      (fun _ hp => (D9Terminal.prime_mem wide hi hp).1) (fun _ hp => D9Terminal.unitWeight_abs wide hi hp)
      (fun _ _ => sieveSign_abs_le _) prime_counts (densities r hr)
  have subtotal : value (normalizationWord anchor)*(∑ r∈box,value (word r)) ≤
      value (∑ r∈box, productWord (normalizationWord anchor) (word r)) := by
    rw [mul_sum]
    have sum_values :
        value (∑ r∈box, productWord (normalizationWord anchor) (word r)) =
          ∑ r∈box, value (productWord (normalizationWord anchor) (word r)) := by
      unfold value
      rw [Nat.cast_sum,sum_div]
    rw [sum_values]
    exact sum_le_sum (fun _ _ => productWord_sound _ _)
  have anchored :
      value (markWord anchor i)*(value (normalizationWord anchor)*(∑ r∈box,value (word r))) ≤
        value (markedWord anchor i j density method) :=
    (mul_le_mul_of_nonneg_left subtotal (value_positive _)).trans (productWord_sound _ _)
  have priced :
      value (markWord anchor i)*(value (normalizationWord anchor)*(g*(∑ r∈box,value (word r)))) ≤
        value (productWord (heightWord (H-anchor.height)) (markedWord anchor i j density method)) := by
    calc
      _ = g*(value (markWord anchor i)*(value (normalizationWord anchor)*(∑ r∈box,value (word r)))) := by ring
      _ ≤ g*value (markedWord anchor i j density method) := mul_le_mul_of_nonneg_left anchored g_nonnegative
      _ ≤ value (heightWord (H-anchor.height))*value (markedWord anchor i j density method) :=
        mul_le_mul_of_nonneg_right (heightWord_sound height) (value_positive _)
      _ ≤ _ := productWord_sound _ _
  exact (marked_sound_of_real_total theta wide hn hi validLevel total).trans
    (mul_le_mul_of_nonneg_right priced (D9Terminal.volume_nonneg anchor n))

theorem sum_height_words_le {ι : Type*} (s : Finset ι) (word : ι→ℕ) {w bound : ℕ}
    (paid : (∑ i∈s,word i)≤bound) :
    (∑ i∈s,productWord w (word i)) ≤ productWord w bound+s.card := by
  have u : (0:ℝ)<unit := by norm_num
  have sum_idx : (((∑ i∈s,word i):ℕ):ℝ)≤bound := by exact_mod_cast paid
  have ceil : (w:ℝ)*bound/unit≤productWord w bound := by
    have product := productWord_sound w bound
    have scaled := mul_le_mul_of_nonneg_right product u.le
    unfold value at scaled
    convert scaled using 1 <;> field_simp [u.ne']
  have bound_real : (((∑ i∈s, productWord w (word i)):ℕ):ℝ) ≤
      ((productWord w bound+s.card:ℕ):ℝ) := by
    rw [Nat.cast_sum,Nat.cast_add]
    calc
      _ ≤ ∑ i∈s, ((w:ℝ)*word i/unit+1) := sum_le_sum fun _ _ => D9Terminal.productWord_ceil w _
      _ = (w:ℝ)*((∑ i∈s,word i):ℕ)/unit+s.card := by
        rw [sum_add_distrib,←sum_div,←mul_sum,←Nat.cast_sum]
        simp
      _ ≤ _ := add_le_add
        ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sum_idx (Nat.cast_nonneg _)) u.le).trans ceil) le_rfl
  exact_mod_cast bound_real

#print axioms marked_sound_height
#print axioms sum_height_words_le

end OppermannP2.D9CoarseProfile
