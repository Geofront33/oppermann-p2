import PositiveNarrowScalar
import Batteries.Tactic.OpenPrivate

namespace OppermannP2.PositiveNarrowVector

open Finset Real PositiveNarrowScalar
open PrefixCrossedMomentsAudit (dyad)
open ScoreSieveDirectedTranscendentals (expUpper expUpper_sound)
open private dyad_add dyad_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit

noncomputable section

def anchorLowerLog : ℚ := 1230*0.6931471803
def anchorTop (k : ℕ) : ℚ := 0.0528+((k:ℚ)+1)/1230
def anchorStart (k : ℕ) : ℚ := 0.3916+min ((k:ℚ)-16) 0/1230
def startRank (k : ℕ) : ℕ := ⌈anchorStart k/anchorTop k⌉₊
def markStart (k r : ℕ) : ℚ := max 0.124 (anchorStart k-(r:ℚ)*anchorTop k)
def markCost (u : ℚ) : ℚ := (1-(263/125:ℚ)*u)^2/u
def moment (k r : ℕ) : ℚ := (massRat k)^r/(r.factorial:ℚ)
def expEval (k : ℕ) : ℚ := (expUpper (massRat k) 2 16 10000000000:ℚ)/10000000000
def markedDegree (k : ℕ) : ℚ := ∑ t∈range 12,moment k (t+1)*markCost (markStart k (t+1))

def plainEval (k : ℕ) : ℚ := 4*moment k (startRank k)*expEval k
def markedEval (k : ℕ) : ℚ := 2.004/anchorLowerLog*
  (markedDegree k+moment k 13*expEval k*markCost 0.124)

private def plainWords : Array ℕ := #[
  1,169,710,1977,4394,8473,14812,24109,37159,54873,78284,108560,147022,195158,
  254646,1221082,1501360,1828185,2207243,2644846,3148021,3724294,4382757,5132999,
  5985951,6953893,8050674,9291942,10695431,12281297,14072532,37942874,42526409,
  47614798,53268687,59557909,66563344,74379158,83113022,92896913,103882758,116253016]
private def markedWords : Array ℕ := #[
  480374,691272,862149,1014439,1156476,1292617,1425535,1557070,1688594,1821204,
  1955828,2093285,2234332,2379686,2530049,2686117,2848599,3033693,3226195,3427657,
  3638709,3859911,4092077,4335880,4592093,4861542,5145115,5443771,5758548,6090575,
  6441087,6811435,7203109,7617750,8057181,8523435,9018783,9545787,10107208,10706462,
  11347222,12033774]

def plainRoot (k : ℕ) : ℚ := (plainWords[k]! : ℚ)/100000000
def markedRoot (k : ℕ) : ℚ := (markedWords[k]! : ℚ)/100000000
def density (k : ℕ) : ℚ := min (1/2) ((massRat k)^2)
def energy (k : ℕ) : ℚ := 1.414213563*(0.896*plainRoot k+markedRoot k)/1.644
def q : ℚ := 0.707106782

theorem density_nonneg (k : ℕ) : 0 ≤ (density k:ℝ) := by
  unfold density
  push_cast
  exact le_min (by norm_num : (0:ℝ)≤1/2) (sq_nonneg (massRat k:ℝ))

theorem energy_nonneg (k : ℕ) : 0 ≤ (energy k:ℝ) := by
  exact_mod_cast (show 0 ≤ energy k by unfold energy plainRoot markedRoot; positivity)

private def rowValid (k : ℕ) : Bool :=
  decide (|(massRat k)/4| ≤ 1 ∧ plainEval k ≤ (plainRoot k)^2 ∧ markedEval k ≤ (markedRoot k)^2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedRows : (List.range 42).all rowValid = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedTotal : (∑ k∈range 42,density k*(energy k+1/256)*q^k)+
    q^42/(1-q) ≤ (0.001345:ℚ) := by decide +kernel

theorem exponential_cap {k : ℕ} (h : k < 42) : exp (massRat k:ℝ) ≤ (expEval k:ℝ) := by
  have checked := of_decide_eq_true (List.all_eq_true.mp checkedRows k (List.mem_range.mpr h))
  simpa only [expEval,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Nat.cast_ofNat] using
    expUpper_sound (massRat k) 2 16 10000000000 (by decide) (by decide)
      (show |massRat k/(2:ℚ)^2| ≤ 1 by norm_num; exact checked.1)

theorem price_cap {k : ℕ} (h : k < 42) {x y : ℝ}
    (px : x ≤ (plainEval k:ℝ)) (py : y ≤ (markedEval k:ℝ)) :
    sqrt 2*(0.896*sqrt x+sqrt y)/1.644 ≤ (energy k:ℝ) := by
  have checked := of_decide_eq_true (List.all_eq_true.mp checkedRows k (List.mem_range.mpr h))
  have x2 : x ≤ (plainRoot k:ℝ)^2 := px.trans (by exact_mod_cast checked.2.1)
  have y2 : y ≤ (markedRoot k:ℝ)^2 := py.trans (by exact_mod_cast checked.2.2)
  have px' : 0 ≤ (plainRoot k:ℝ) := by unfold plainRoot; positivity
  have py' : 0 ≤ (markedRoot k:ℝ) := by unfold markedRoot; positivity
  have x' : sqrt x ≤ (plainRoot k:ℝ) := (sqrt_le_sqrt x2).trans_eq (sqrt_sq px')
  have y' : sqrt y ≤ (markedRoot k:ℝ) := (sqrt_le_sqrt y2).trans_eq (sqrt_sq py')
  have sqrt2 : sqrt 2 ≤ 1.414213563 := (sqrt_le_sqrt (by norm_num : (2:ℝ)≤1.414213563^2)).trans_eq
    (sqrt_sq (by norm_num))
  unfold energy
  push_cast
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul sqrt2 (add_le_add (mul_le_mul_of_nonneg_left x' (by norm_num)) y')
    (by positivity) (by norm_num)

private theorem ratio_bound : dyad (-(1/2:ℝ)) ≤ (q:ℝ) := by
  have square : dyad (-(1/2:ℝ))^2 = 1/2 := by
    rw [pow_two,←dyad_add,show -(1/2:ℝ)+ -(1/2:ℝ)= -1 by norm_num]
    unfold dyad
    rw [rpow_neg_one]
    norm_num
  have q0 : (0:ℝ) ≤ q := by norm_num [q]
  apply le_of_not_gt
  intro c
  have w := pow_lt_pow_left₀ c q0 (by decide : (2:ℕ)≠0)
  rw [square] at w
  norm_num [q] at w

private theorem geom_bound : PrefixCrossedMomentsAudit.G (1/2) ≤ (1-(q:ℝ))⁻¹ := by
  unfold PrefixCrossedMomentsAudit.G
  have q1 : 0 < 1-(q:ℝ) := by norm_num [q]
  simp only [one_div]
  have den := sub_le_sub_left ratio_bound 1
  simpa only [one_div] using (inv_le_inv₀ (q1.trans_le den) q1).mpr den

private theorem dyad_bound (k : ℕ) : dyad (-(k:ℝ)/2) ≤ (q:ℝ)^k := by
  have e : dyad (-(k:ℝ)/2) = (dyad (-(1/2:ℝ)))^k := by
    unfold dyad
    rw [show -(k:ℝ)/2 = -(1/2:ℝ)*(k:ℝ) by ring,
      rpow_mul (by norm_num : (0:ℝ)≤2),rpow_natCast]
  rw [e]
  exact pow_le_pow_left₀ (dyad_pos _).le ratio_bound k

theorem scalar_cap :
    (∑ k∈range 42,(density k:ℝ)*((energy k:ℝ)+dyad (-(16:ℝ)/2))*dyad (-(k:ℝ)/2))+
      dyad (-(42:ℝ)/2)*PrefixCrossedMomentsAudit.G (1/2) ≤ 0.001345 := by
  have cut : dyad (-(16:ℝ)/2) = 1/256 := by
    unfold dyad
    rw [show -(16:ℝ)/2 = (-8:ℤ) by norm_num,rpow_intCast]
    norm_num
  rw [cut]
  have s : (∑ k∈range 42,(density k:ℝ)*((energy k:ℝ)+1/256)*dyad (-(k:ℝ)/2)) ≤
      ∑ k∈range 42,(density k:ℝ)*((energy k:ℝ)+1/256)*(q:ℝ)^k := by
    apply sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_left (dyad_bound k)
      (mul_nonneg (density_nonneg k) (add_nonneg (energy_nonneg k) (by norm_num)))
  have g0 : 0 ≤ (1-(q:ℝ))⁻¹ := by norm_num [q]
  have t := mul_le_mul (dyad_bound 42) geom_bound
    (by unfold PrefixCrossedMomentsAudit.G
        have q1 : (q:ℝ) < 1 := by norm_num [q]
        exact inv_nonneg.mpr (sub_nonneg.mpr (ratio_bound.trans q1.le)))
    (show 0 ≤ (q:ℝ)^42 by norm_num [q])
  refine (add_le_add s t).trans ?_
  have bound := (Rat.cast_le (K:=ℝ)).mpr checkedTotal
  rw [show ((0.001345:ℚ):ℝ) = 0.001345 by norm_num] at bound
  simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one,
    Rat.cast_sub,Rat.cast_sum,Rat.cast_inv,div_eq_mul_inv] using bound

/-- The checked vector prices any occupied support once the near-corner
norms and the two deeper fallbacks are supplied. -/
theorem occupied_sum (T : Finset (ℕ×ℕ)) {h : ℝ}
    (valid : ∀ x∈T,(x.2:ℝ) ≤ 0.1584*h ∧ (x.1:ℝ)+x.2 ≤ 0.55*h)
    (weight : ℕ×ℕ → ℝ)
    (cap : ∀ x∈T, let k := ⌊0.1584*h-(x.2:ℝ)⌋₊
      weight x ≤ if k<42 then (density k:ℝ)*
        (if ⌊0.55*h-(x.2:ℝ)-(x.1:ℝ)⌋₊ < 16 then (energy k:ℝ) else 1) else 1) :
    (∑ x∈T,weight x*dyad ((x.1:ℝ)/2+x.2)) ≤
      dyad (0.3542*h)*PrefixCrossedMomentsAudit.G (1/2)*0.001345 := by
  have base := PositiveNarrowRay.crossed_positive T valid 16 42
    (fun k => (density k:ℝ)) (fun k => (energy k:ℝ)) density_nonneg energy_nonneg weight cap
  have G0 : 0 ≤ PrefixCrossedMomentsAudit.G (1/2) := by
    unfold PrefixCrossedMomentsAudit.G
    have q1 : (q:ℝ) < 1 := by norm_num [q]
    exact inv_nonneg.mpr (sub_nonneg.mpr (ratio_bound.trans q1.le))
  have exactExponent : (0.55*h+0.1584*h)/2 = 0.3542*h := by ring
  rw [exactExponent] at base
  exact base.trans (mul_le_mul_of_nonneg_left scalar_cap (mul_nonneg (dyad_pos _).le G0))

#print axioms exponential_cap
#print axioms price_cap
#print axioms scalar_cap
#print axioms occupied_sum

end
end OppermannP2.PositiveNarrowVector
