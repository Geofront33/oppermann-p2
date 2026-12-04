import OppermannP2.Analytic.AdaptiveWindow
import OppermannP2.Analytic.AdaptiveWords
import OppermannP2.FineD9

/-! Verified analytic transfer for the first marked bit of the score 1956
D9 row. The relative and spatial error words enter separately. -/

namespace OppermannP2.AdaptiveFirstMark

open Finset
open LegendreP2.BlockSieve (V)
open LegendreP2.DyadicPrimeMass (boundary Theta4)
open AdaptiveWords (profileValue)
open HalfTable (scale halfTableVolume quarterPrefix)

noncomputable section

def marks : Finset ℕ := FinePrimeMass.block 760 768
def weight (p : ℕ) : ℝ := 1 - SievePointwise.score p / 955

private theorem score_bound {p : ℕ} (hp : p ∈ marks) : SievePointwise.score p ≤ 192 := by
  simpa only [Nat.cast_ofNat, show (768:ℝ)/4 = 192 by norm_num] using
    FineD9.block_score (by decide : 16 < 760) (by decide : 760 ≤ 768) hp

private theorem weight_nonneg {p : ℕ} (hp : p ∈ marks) : 0 ≤ weight p := by
  unfold weight
  linarith only [score_bound hp]

/-- The reciprocal mass of the first marked bin after applying its label weight. -/
theorem reciprocal_word (theta : Theta4) : (∑ p ∈ marks, weight p/(p:ℝ)) ≤ profileValue 73855810852 := by
  have mass := FinePrimeMass.rounded_mark_block_score theta
    (Q := scale) (a := 760) (b := 768) (Y := 955) (by decide) (by decide) (by decide) (by decide) (by decide)
  have check : FinePrimeMass.weightedUpper scale 760 768 (4*955) = 73855810852 := by decide +kernel
  rw [check] at mass
  calc
    _ ≤ (73855810852:ℝ)/(scale : ℝ) := by
      apply (le_div_iff₀ (by norm_num [scale] : (0:ℝ) < scale)).mpr
      simpa only [mul_comm, marks, weight, Nat.cast_ofNat] using mass
    _ = _ := by norm_num [scale, profileValue]

/-- The exact harmonic word for this column, given the directed error word. -/
theorem harmonic_word (theta : Theta4) :
    (∑ p ∈ marks, weight p/(p:ℝ)) * (1+profileValue 69165974158) ≤ profileValue 74436558361 := by
  exact (mul_le_mul_of_nonneg_right (reciprocal_word theta) (by unfold profileValue; positivity)).trans
    (by norm_num [profileValue])

/-- Convert the two archive words for the first column into the actual
D9 marker bound at either translated half. -/
theorem cofactor_word (theta : Theta4) (n A spatialWord : ℕ)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows)
    (relative : AdaptiveSupport.harmonic (rows true 828) - V (quarterPrefix 190) ≤
      V (quarterPrefix 190) * profileValue 69165974158)
    (rect : |halfTentRectangle n A marks (AdaptiveWindow.moduli (rows true 828)) weight AdaptiveWindow.sign| ≤
      profileValue spatialWord * halfTableVolume n 190) :
    (scale:ℝ) * ∑ p ∈ marks, max 0 ((955:ℝ)-SievePointwise.score p) *
      SieveMass.cofactorMass n A p (boundary 190) ≤
      ((74436558361 + spatialWord : ℕ):ℝ)*955*halfTableVolume n 190 := by
  let W := halfTableVolume n 190
  let m := ∑ p ∈ marks, weight p/(p:ℝ)
  let g := ∑ p ∈ marks, weight p * SieveMass.cofactorMass n A p (boundary 190)
  have bn : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _)
    (LegendreP2.BlockSieve.V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)).le
  have h := AdaptiveWindow.weighted_cofactor_error (z := boundary 190) n A 828 true marks weight
    (fun _ p => weight_nonneg p) brackets
    (by simpa only [AdaptiveBracket.direction, ite_true, one_mul, HalfTable.quarterPrefix] using relative)
  simp only [AdaptiveBracket.direction, ite_true, one_mul] at h
  have raw : g ≤ W * (m*(1+profileValue 69165974158)) + profileValue spatialWord * W := by
    change g - (halfRadius n : ℝ)*m*V (quarterPrefix 190) ≤
      (halfRadius n : ℝ)*m*V (quarterPrefix 190)*profileValue 69165974158 + _ at h
    calc
      g ≤ (halfRadius n : ℝ)*m*V (quarterPrefix 190) +
          ((halfRadius n : ℝ)*m*V (quarterPrefix 190)*profileValue 69165974158 +
          |halfTentRectangle n A marks (AdaptiveWindow.moduli (rows true 828)) weight AdaptiveWindow.sign|) := by
        linarith only [h]
      _ ≤ (halfRadius n : ℝ)*m*V (quarterPrefix 190) +
          ((halfRadius n : ℝ)*m*V (quarterPrefix 190)*profileValue 69165974158 + profileValue spatialWord*W) :=
        add_le_add le_rfl (add_le_add le_rfl rect)
      _ = _ := by unfold W halfTableVolume; ring
  have priced : g ≤ W * profileValue 74436558361 + profileValue spatialWord * W :=
    raw.trans (add_le_add (mul_le_mul_of_nonneg_left (harmonic_word theta) bn) le_rfl)
  have charge : ∀ p ∈ marks, max 0 ((955:ℝ)-SievePointwise.score p) = 955*weight p := by
    intro p hp
    rw [max_eq_right (by linarith only [score_bound hp])]
    unfold weight
    ring
  calc
    _ = (scale:ℝ)*955*g := by
      unfold g
      conv_rhs => rw [mul_assoc, mul_sum]
      congr 1
      apply sum_congr rfl
      intro p hp
      rw [charge p hp, mul_assoc]
    _ ≤ (scale:ℝ)*955*(W*profileValue 74436558361 + profileValue spatialWord*W) :=
      mul_le_mul_of_nonneg_left priced (by positivity)
    _ = _ := by
      change (scale:ℝ)*955*(W*profileValue 74436558361 + profileValue spatialWord*W) =
        ((74436558361 + spatialWord : ℕ):ℝ)*955*W
      norm_num [scale, profileValue]
      ring

end
end OppermannP2.AdaptiveFirstMark
