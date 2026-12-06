import OppermannP2.Analytic.AdaptiveD9VariablePairSpatial
import OppermannP2.Analytic.D8AffineMoments

/-! The D6 cost of a complete group of D8 boxes with one product bit.
Only two affine moments of each density input enter the grouped bound. -/

namespace OppermannP2.D8GroupedSpatial

open Finset Real
open AdaptivePairD6Rectangle (density)
open AdaptivePairD6Prices
open AdaptivePairD6AggregatePrice (prefixPrice)
open AdaptiveLaneDensity (bin)
open AdaptiveWindow (moduli)
open AdaptivePairRestrictedSpatial (leftPrimes rightPrimes)
open HalfTable (halfTableVolume quarterPrefix)
open LegendreP2.DyadicPrimeMass (Theta4)
open private restricted_box_bound from OppermannP2.Analytic.AdaptivePairRestrictedSpatial

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 600000

private theorem density_nn (p : ℕ) : 0 ≤ density p := by unfold density; positivity

/-- The part of the expanded-axis price shared by all columns in a group. -/
def primeFactor (a p t : ℕ) : ℝ :=
  2.55*0.77*AdaptivePairD6Prices.diag a p t + 6.60*0.62*√(density p)*pos a p t +
    27.82*0.71*(density p)^(1/4:ℝ)*neg a p t

theorem primeFactor_nonneg (a p t : ℕ) : 0 ≤ primeFactor a p t := by
  have d := density_nn p
  unfold primeFactor AdaptivePairD6Prices.diag pos neg BrunBudget.binaryPower
  positivity

private theorem factor_left (a p t : ℕ) (u : ℝ) :
    leftPrice a p t u = primeFactor a p t*√(density p*u) := by
  rw [sqrt_mul (density_nn p)]
  unfold leftPrice leftDiag leftPos leftNeg primeFactor
  ring

/-- The two affine inputs to Cauchy–Schwarz, after the common envelope
replaces the individual square roots. -/
def densityMoment {ι : Type*} (I : Finset ι) (w u : ι → ℝ) : ℝ :=
  √(∑ i∈I, w i)*√(∑ i∈I, w i*u i)

private theorem group_roots {ι : Type*} (I : Finset ι)
    (w u : ι → ℝ) (wn : ∀ i, 0 ≤ w i) (un : ∀ i, 0 ≤ u i) :
    ∑ i∈I, w i*√(u i) ≤ densityMoment I w u := by
  have bound := D8AffineMoments.weighted_cauchy I w (fun _ => 1) u wn (fun _ => zero_le_one) un
  simpa only [one_mul, mul_one, densityMoment] using bound

/-- The only spatial inputs specific to an individual column. -/
def lane (p q : ℕ) (eta : ℕ → ℝ) : ℕ → ℝ :=
  fun k => if k = 0 then density p*density q else density p*(density q*eta k)

def enlarged (a p T : ℕ) (u : ℕ → ℝ) : ℝ :=
  (7/2:ℝ)*0.867*primeFactor a p (T-15)*u 0 +
    (18/25:ℝ)*0.867*
      ∑ k ∈ Icc 1 15, (primeFactor a p (T-k)*u (2*k-1) +
        primeFactor a p (T-k+1)*u (2*k))

/-- The individual budget before grouping. The low- and high-product
bit roots at lag k have arguments u and u/2 respectively. -/
def boxPrice (Z a p q T : ℕ) (eta : ℕ → ℝ) : ℝ :=
  (62*(Z:ℝ)/100)*enlarged a p T (fun i =>
    √(if i = 0 then lane p q eta 0
      else if Odd i then lane p q eta ((i+1)/2)
      else lane p q eta (i/2)/2))

theorem boxPrice_nonneg (Z a p q T : ℕ) (eta : ℕ → ℝ) : 0 ≤ boxPrice Z a p q T eta := by
  unfold boxPrice
  apply mul_nonneg (by positivity)
  let f (i : ℕ) := √(if i = 0 then lane p q eta 0
    else if Odd i then lane p q eta ((i+1)/2) else lane p q eta (i/2)/2)
  change 0 ≤ enlarged a p T f
  unfold enlarged
  apply add_nonneg
  · exact mul_nonneg (mul_nonneg (by norm_num) (primeFactor_nonneg ..)) (sqrt_nonneg _)
  · exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => add_nonneg
      (mul_nonneg (primeFactor_nonneg ..) (sqrt_nonneg _))
      (mul_nonneg (primeFactor_nonneg ..) (sqrt_nonneg _)))

/-- The same expanded-axis price is valid on distinct bits and on a
complete square of one prime bit. -/
theorem normalizedPrice_le_enlarged (a p q B T : ℕ) (large : 15 ≤ B)
    (productBit : T = q+B) (eta : ℕ → ℝ) :
    (7/2:ℝ)*prefixPrice a p (q+(B-15)) (density q) +
      (∑ k ∈ Icc 1 15, selectedPrice a p (q+(B-k)) (density q*eta k)) ≤
    enlarged a p T (fun i =>
      √(if i = 0 then lane p q eta 0
        else if Odd i then lane p q eta ((i+1)/2) else lane p q eta (i/2)/2)) := by
  let f (i : ℕ) : ℝ := √(if i = 0 then lane p q eta 0
    else if Odd i then lane p q eta ((i+1)/2) else lane p q eta (i/2)/2)
  change _ ≤ enlarged a p T f
  have pre : (7/2:ℝ)*prefixPrice a p (q+(B-15)) (density q) ≤
      (7/2:ℝ)*0.867*primeFactor a p (T-15)*f 0 := by
    have ht : q+(B-15)=T-15 := by omega
    rw [ht, prefixPrice]
    simpa only [factor_left, mul_assoc, f, lane, ite_true, ite_eq_left rfl] using
      mul_le_mul_of_nonneg_left (min_le_left (0.867*leftPrice a p (T-15) (density q))
        (rightPrice a p (T-15) (density q))) (by norm_num : (0:ℝ) ≤ 7/2)
  have tail (k : ℕ) (hk : k ∈ Icc 1 15) :
      selectedPrice a p (q+(B-k)) (density q*eta k) ≤
        (18/25:ℝ)*0.867*(primeFactor a p (T-k)*f (2*k-1)+primeFactor a p (T-k+1)*f (2*k)) := by
    have kp := (mem_Icc.mp hk).1
    have ht : q+(B-k)=T-k := by have := (mem_Icc.mp hk).2; omega
    rw [ht]
    refine ((min_le_right ..).trans (min_le_left ..)).trans_eq ?_
    unfold jointLeftPrice
    rw [factor_left, factor_left]
    have f1 : f (2*k-1) = √(density p*(density q*eta k)) := by
      have odd : Odd (2*k-1) := ⟨k-1, by omega⟩
      simp only [f, ite_eq_right (by omega : 2*k-1 ≠ 0), ite_eq_left odd,
        show (2*k-1+1)/2=k by omega, lane, ite_eq_right (by omega : k≠0)]
    have f2 : f (2*k) = √(density p*(density q*eta k)/2) := by
      have odd : ¬Odd (2*k) := by rintro ⟨u, hu⟩; omega
      simp only [f, ite_eq_right (by omega : 2*k ≠ 0), ite_eq_right odd,
        show 2*k/2=k by omega, lane, ite_eq_right (by omega : k≠0)]
    rw [f1, f2, show density p*(density q*eta k/2)=density p*(density q*eta k)/2 by ring]
  unfold enlarged
  rw [mul_sum]
  exact add_le_add pre (sum_le_sum tail)

/-- The grouped replacement for the directed D6 rectangle word. It
works simultaneously for the full box and all of its fine slices. -/
theorem spatial_le_boxPrice (theta : Theta4) {n A a Z p q level T : ℕ}
    (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (height : 2^a ≤ (n^2+2*n)^4) (zlo : 190 ≤ Z)
    (pmin : 47 ≤ p) (pq : p < q) (large : 15 ≤ level/4)
    (multiple : level%8=0) (productBit : T = q+level/4)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix (AdaptivePairHarmonic.cut p)) rows)
    {P Q : Finset ℕ} (left : P ⊆ leftPrimes p) (right : Q ⊆ rightPrimes q)
    (eta : ℕ → ℝ) (counts : ∀ k ∈ Icc 1 15,
      ((bin (rows false level) (level/4-k)).card:ℝ) ≤ eta k*(2:ℝ)^(level/4-k:ℕ)) :
    |halfTentRectangle n A ((P ×ˢ Q).image (fun r => (r.1*r.2:ℕ)))
      (moduli (rows false level)) (fun _ => 1) AdaptiveWindow.sign| ≤
      boxPrice Z a p q T eta * halfTableVolume n Z := by
  let X := AdaptivePairD6Prices.height n
  let V := halfTableVolume n Z
  let K := 62*(Z:ℝ)/100
  let f (i : ℕ) : ℝ := √(if i = 0 then lane p q eta 0
    else if Odd i then lane p q eta ((i+1)/2) else lane p q eta (i/2)/2)
  let cost := |halfTentRectangle n A ((P ×ˢ Q).image (fun r => (r.1*r.2:ℕ)))
      (moduli (rows false level)) (fun _ => 1) AdaptiveWindow.sign|
  have xp : 0 < X := by
    unfold X AdaptivePairD6Prices.height
    have : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have vp : 0 ≤ V := by
    unfold V halfTableVolume
    exact mul_nonneg (Nat.cast_nonneg _)
      (LegendreP2.BlockSieve.V_pos (fun _ h => (HalfTable.mem_quarterPrefix.mp h).1)).le
  have norm : X ≤ K*V := by
    have base := ExplicitPrimeEstimates.half_normalization (n:=n) (Z:=Z) theta hn (by omega)
    change sqrt (((n^2+2*n:ℕ):ℝ)) ≤ (31:ℝ)/50*Z*halfTableVolume n Z at base
    rw [show (31:ℝ)/50*Z = K by dsimp [K]; ring] at base
    simpa only [X,V,AdaptivePairD6Prices.height,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using base
  have bound := restricted_box_bound theta hn hA height pmin pq large
    (by omega : level ≤ 4*(level/4)) brackets left right eta counts
  have spatial : cost/X ≤ enlarged a p T f :=
    bound.trans (normalizedPrice_le_enlarged a p q (level/4) T large productBit eta)
  have en : 0 ≤ enlarged a p T f := (div_nonneg (abs_nonneg _) xp.le).trans spatial
  change cost ≤ (K*enlarged a p T f)*V
  calc
    _ ≤ enlarged a p T f*X := (div_le_iff₀ xp).mp spatial
    _ ≤ enlarged a p T f*(K*V) := mul_le_mul_of_nonneg_left norm en
    _ = _ := by ring

/-- Take the common spatial budget of the whole column group. -/
def groupPrice (Z a p T : ℕ) (I : Finset ℕ) (w : ℕ → ℝ) (eta : ℕ → ℕ → ℝ) : ℝ :=
  (62*(Z:ℝ)/100)*enlarged a p T (fun i =>
    densityMoment I w (fun q => if i = 0 then lane p q (eta q) 0
      else if Odd i then lane p q (eta q) ((i+1)/2) else lane p q (eta q) (i/2)/2))

theorem sum_boxPrice_le (Z a p T : ℕ) (I : Finset ℕ) (w : ℕ → ℝ) (eta : ℕ → ℕ → ℝ)
    (wn : ∀ q, 0 ≤ w q) (en : ∀ q k, 0 ≤ eta q k) :
    ∑ q ∈ I, w q*boxPrice Z a p q T (eta q) ≤ groupPrice Z a p T I w eta := by
  let cap (i q : ℕ) : ℝ := if i = 0 then lane p q (eta q) 0
    else if Odd i then lane p q (eta q) ((i+1)/2) else lane p q (eta q) (i/2)/2
  have laneNN (q k : ℕ) : 0 ≤ lane p q (eta q) k := by
    unfold lane
    split_ifs
    · exact mul_nonneg (density_nn _) (density_nn _)
    · exact mul_nonneg (density_nn _) (mul_nonneg (density_nn _) (en _ _))
  have nonneg (i q : ℕ) : 0 ≤ cap i q := by
    dsimp [cap]
    split_ifs
    · exact laneNN _ _
    · exact laneNN _ _
    · exact div_nonneg (laneNN _ _) (by norm_num)
  have each (i : ℕ) := group_roots I w (cap i) wn (nonneg i)
  have common (i : ℕ) (c : ℝ) (nn : 0 ≤ c) :
      (∑ q ∈ I, w q*(c*√(cap i q))) ≤ c*densityMoment I w (cap i) := by
    simp_rw [mul_left_comm (w _), ← mul_sum]
    exact mul_le_mul_of_nonneg_left (each i) nn
  let K := 62*(Z:ℝ)/100
  let pref := (7/2:ℝ)*0.867*primeFactor a p (T-15)
  let a₀ := (18/25:ℝ)*0.867
  let low (k : ℕ) := primeFactor a p (T-k)
  let high (k : ℕ) := primeFactor a p (T-k+1)
  have low_nn (k : ℕ) : 0 ≤ low k := primeFactor_nonneg _ _ _
  have high_nn (k : ℕ) : 0 ≤ high k := primeFactor_nonneg _ _ _
  have diagSum :
      (∑ q ∈ I, w q*(∑ k ∈ Icc 1 15,
        (low k*√(cap (2*k-1) q)+high k*√(cap (2*k) q)))) ≤
        ∑ k ∈ Icc 1 15, (low k*densityMoment I w (cap (2*k-1))+
          high k*densityMoment I w (cap (2*k))) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro k _
    simp_rw [mul_add, sum_add_distrib]
    exact add_le_add (common (2*k-1) (low k) (low_nn k))
      (common (2*k) (high k) (high_nn k))
  have eq :
      ∑ q∈I, w q*boxPrice Z a p q T (eta q) = K *
        ((∑ q∈I,w q*(pref*√(cap 0 q)))+
          a₀*(∑ q∈I,w q*(∑ k∈Icc 1 15,
            (low k*√(cap (2*k-1) q)+high k*√(cap (2*k) q))))) := by
    unfold boxPrice enlarged
    simp only [K,pref,a₀,low,high,cap]
    simp_rw [mul_left_comm (w _) (62*(Z:ℝ)/100), ← mul_sum, mul_add, sum_add_distrib,
      mul_left_comm (w _) ((18/25:ℝ)*0.867), ← mul_sum]
    ring
  rw [eq]
  have prefNN : 0 ≤ pref := mul_nonneg (by norm_num) (primeFactor_nonneg ..)
  exact mul_le_mul_of_nonneg_left (add_le_add (common 0 pref prefNN)
    (mul_le_mul_of_nonneg_left diagSum (by norm_num [a₀]))) (by dsimp [K]; positivity)

/-- Along one parity the weighted square root has only the initial
weight and its common increment as affine coefficients. -/
theorem affine_densityMoment {ι : Type*} (I : Finset ι) (w u : ι → ℝ) {x : ℝ}
    (wn : ∀ i, 0 ≤ w i) (xn : 0 ≤ x) :
    densityMoment I (fun i => w i+x) u =
      √(((∑ i∈I,w i)+(I.card:ℝ)*x)*((∑ i∈I,w i*u i)+(∑ i∈I,u i)*x)) := by
  unfold densityMoment
  rw [← sqrt_mul (sum_nonneg (fun i _ => add_nonneg (wn i) xn))]
  have wSum : (∑ i∈I, (w i+x)) = (∑ i∈I,w i)+(I.card:ℝ)*x := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have uSum : (∑ i∈I, (w i+x)*u i) = (∑ i∈I,w i*u i)+(∑ i∈I,u i)*x := by
    simp_rw [add_mul, sum_add_distrib, ← mul_sum, mul_comm x]
  rw [wSum, uSum]

#print axioms spatial_le_boxPrice
#print axioms sum_boxPrice_le
#print axioms affine_densityMoment

end
end OppermannP2.D8GroupedSpatial
