import OppermannP2.Analytic.D9HeightEnvelope
import OppermannP2.Analytic.D9DualComponentDecay
import Mathlib.Analysis.Convex.Jensen

/-! Compare two outward-rounded geometric spatial charges at the endpoints. -/

namespace OppermannP2.D9Terminal

open Finset
open HalfTable (scale)
open BrunBudget (ceilDiv dual_decay_of_bounds)
open private ceil_upper from OppermannP2.Analytic.D9HeightEnvelope
open FineD9 (initialWord)

theorem height_dual_envelope_ge_min
    {left right x intercept slope slow fast q r : ℝ}
    (left_le : left ≤ x) (le_right : x ≤ right)
    (slow_ratio : 0 < q) (fast_ratio : 0 < r)
    (slow_charge : 0 ≤ slow) (fast_charge : 0 ≤ fast) :
    min (intercept-slope*left-slow*q^left-fast*r^left)
      (intercept-slope*right-slow*q^right-fast*r^right) ≤
        intercept-slope*x-slow*q^x-fast*r^x := by
  have affine : ConcaveOn ℝ Set.univ (fun h : ℝ => intercept-slope*h) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b _ _ weights
    simp only [smul_eq_mul]
    calc
      a*(intercept-slope*x)+b*(intercept-slope*y) =
          (a+b)*intercept-slope*(a*x+b*y) := by ring
      _ = intercept-slope*(a*x+b*y) := by rw [weights,one_mul]
      _ ≤ _ := le_rfl
  have first := (convexOn_rpow_left slow_ratio).smul slow_charge
  have second := (convexOn_rpow_left fast_ratio).smul fast_charge
  have comparison := (affine.sub (first.add second)).min_le_of_mem_Icc (Set.mem_univ left)
    (Set.mem_univ right) ⟨left_le,le_right⟩
  simpa only [Pi.sub_apply,Pi.add_apply,smul_eq_mul,sub_add_eq_sub_sub] using comparison

noncomputable def fastEnvelopeRatio : ℝ := 13/20

/-- Round the two spatial components directly at the new height. -/
def dualSpatialWord (d slow fast : ℕ) : ℕ :=
  ceilDiv (slow*193^d) (250^d)+ceilDiv (fast*13^d) (20^d)

private theorem rounded_power_bounds (w a b d : ℕ) (hb : 0 < b) :
    (w:ℝ)*((a:ℝ)/b)^d ≤ (ceilDiv (w*a^d) (b^d):ℝ) ∧
    (ceilDiv (w*a^d) (b^d):ℝ) ≤ (w:ℝ)*((a:ℝ)/b)^d+1 := by
  have den : 0 < b^d := pow_pos hb _
  have exact_value : (w:ℝ)*((a:ℝ)/b)^d = ((w*a^d:ℕ):ℝ)/(b^d:ℕ) := by
    push_cast
    rw [div_pow,mul_div_assoc]
  rw [exact_value]
  refine ⟨?_,ceil_upper den⟩
  apply (div_le_iff₀ (Nat.cast_pos.mpr den)).2
  have rounded := (ceilDiv_le_iff_le_mul den).mp (le_rfl : ceilDiv (w*a^d) (b^d) ≤ _)
  rw [Nat.mul_comm (b^d) (ceilDiv (w*a^d) (b^d))] at rounded
  exact_mod_cast rounded

theorem dualSpatialWord_bounds (d slow fast : ℕ) :
    (slow:ℝ)*envelopeRatio^d+(fast:ℝ)*fastEnvelopeRatio^d ≤ (dualSpatialWord d slow fast:ℝ) ∧
    (dualSpatialWord d slow fast:ℝ) ≤
      (slow:ℝ)*envelopeRatio^d+(fast:ℝ)*fastEnvelopeRatio^d+2 := by
  unfold dualSpatialWord envelopeRatio fastEnvelopeRatio
  push_cast
  have slowBounds := rounded_power_bounds slow 193 250 d (by decide)
  have fastBounds := rounded_power_bounds fast 13 20 d (by decide)
  refine ⟨add_le_add ?_ ?_,?_⟩
  · exact_mod_cast slowBounds.1
  · exact_mod_cast fastBounds.1
  · linarith only [slowBounds.2,fastBounds.2]

/-- Simultaneously round and aggregate all marked words. Each marked bit
costs at most two rounding units. -/
theorem sum_dualSpatialWord_le {ι : Type*} (marks : Finset ι) (slow fast : ι → ℕ)
    (d cap part : ℕ) (total : (∑ i∈marks, (slow i+fast i:ℕ)) ≤ cap)
    (fast_bound : part ≤ (∑ i∈marks, fast i)) :
    ((∑ i∈marks, dualSpatialWord d (slow i) (fast i):ℕ):ℝ) ≤
      ((cap:ℝ)-part)*envelopeRatio^d+(part:ℝ)*fastEnvelopeRatio^d+2*(marks.card:ℝ) := by
  let q := envelopeRatio^d
  let r := fastEnvelopeRatio^d
  have nonnegative : 0 ≤ q := pow_nonneg (by norm_num [envelopeRatio]) _
  have order : r ≤ q := pow_le_pow_left₀ (by norm_num [fastEnvelopeRatio])
    (by norm_num [envelopeRatio,fastEnvelopeRatio]) _
  have words := sum_le_sum (s:=marks) fun i _ => (dualSpatialWord_bounds d (slow i) (fast i)).2
  change (∑ i∈marks, (dualSpatialWord d (slow i) (fast i):ℝ)) ≤
    (∑ i∈marks, ((slow i:ℝ)*q+(fast i:ℝ)*r+2)) at words
  rw [sum_add_distrib,sum_add_distrib,←sum_mul,←sum_mul] at words
  simp only [sum_const,nsmul_eq_mul] at words
  have whole : (∑ i∈marks, (slow i:ℝ))+(∑ i∈marks, (fast i:ℝ)) ≤ (cap:ℝ) := by
    rw [←sum_add_distrib]
    exact_mod_cast total
  have portion : (part:ℝ) ≤ (∑ i∈marks, (fast i:ℝ)) := by exact_mod_cast fast_bound
  have shared := dual_decay_of_bounds nonnegative order whole portion
  rw [Nat.cast_sum]
  change (∑ i∈marks, (dualSpatialWord d (slow i) (fast i):ℝ)) ≤
    ((cap:ℝ)-part)*q+(part:ℝ)*r+2*(marks.card:ℝ)
  linarith only [words,shared]

noncomputable def dualEnvelopeMargin
    (B Y anchor harmonic late squares refund slow fast rounding : ℕ) (d : ℝ) : ℝ :=
  (B:ℝ)*(3*Y-4*((anchor:ℝ)+1))/Y-harmonic-late-squares+refund-rounding-2
    -(4*(B:ℝ)/Y)*d-(slow:ℝ)*envelopeRatio^d-(fast:ℝ)*fastEnvelopeRatio^d

/-- The two endpoint margins bound the integer margin throughout the panel
once the integer spatial word has a rounded two-power upper bound. -/
theorem integer_margin_of_dual_subinterval_endpoints
    {B Y anchor l u h harmonic late squares refund slow fast rounding budget reserve : ℕ}
    (anchored : anchor ≤ l) (inside : l ≤ h) (below : h ≤ u)
    (live : 0 < Y) (fit : 4*(h+1) ≤ 3*Y) (base_normal : B ≤ scale)
    (spatial : (budget:ℝ) ≤ (slow:ℝ)*envelopeRatio^(h-anchor) +
      (fast:ℝ)*fastEnvelopeRatio^(h-anchor)+rounding)
    (left : (reserve:ℝ) < dualEnvelopeMargin B Y anchor harmonic late squares refund slow fast rounding
      (l-anchor:ℕ))
    (right : (reserve:ℝ) < dualEnvelopeMargin B Y anchor harmonic late squares refund slow fast rounding
      (u-anchor:ℕ)) :
    (reserve:ℤ) < ((B*initialWord (4*(h+1)) Y/scale:ℕ):ℤ) -
      ((harmonic+budget+late:ℕ):ℤ) - squares+refund := by
  let d := h-anchor
  have bound :
      min (dualEnvelopeMargin B Y anchor harmonic late squares refund slow fast rounding (l-anchor:ℕ))
        (dualEnvelopeMargin B Y anchor harmonic late squares refund slow fast rounding (u-anchor:ℕ)) ≤
          dualEnvelopeMargin B Y anchor harmonic late squares refund slow fast rounding d := by
    unfold dualEnvelopeMargin
    exact height_dual_envelope_ge_min (by exact_mod_cast Nat.sub_le_sub_right inside anchor)
      (by exact_mod_cast Nat.sub_le_sub_right below anchor)
      (by norm_num [envelopeRatio]) (by norm_num [fastEnvelopeRatio])
      (Nat.cast_nonneg slow) (Nat.cast_nonneg fast)
  have positive := (lt_min left right).trans_le bound
  have gross := initial_payout_lower live fit base_normal
  have height_eq : (h:ℝ)=(anchor:ℝ)+d := by
    dsimp [d]
    rw [Nat.cast_sub (anchored.trans inside)]
    ring
  have payout_eq : (B:ℝ)*(3*Y-((4*(h+1):ℕ):ℝ))/Y =
      (B:ℝ)*(3*Y-4*((anchor:ℝ)+1))/Y-(4*(B:ℝ)/Y)*d := by
    push_cast
    rw [height_eq]
    ring
  rw [payout_eq] at gross
  unfold dualEnvelopeMargin at positive
  rw [Real.rpow_natCast,Real.rpow_natCast] at positive
  change (budget:ℝ) ≤ (slow:ℝ)*envelopeRatio^d+(fast:ℝ)*fastEnvelopeRatio^d+rounding at spatial
  have real : (reserve:ℝ) < ((B*initialWord (4*(h+1)) Y/scale:ℕ):ℝ) -
      ((harmonic+budget+late:ℕ):ℝ) - squares+refund := by
    push_cast
    linarith only [positive,gross,spatial]
  apply (Int.cast_lt (R:=ℝ)).mp
  simpa only [Int.cast_sub,Int.cast_add,Int.cast_natCast] using real

#print axioms dualSpatialWord_bounds
#print axioms sum_dualSpatialWord_le
#print axioms integer_margin_of_dual_subinterval_endpoints

end OppermannP2.D9Terminal
