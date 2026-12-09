import ShiftedIdentityGroup
import ShiftedIdentityScalar
import Batteries.Tactic.OpenPrivate

/-! The actual low-mark identity-fold remainder on the full lower ray.
The phase collision and the positive short-axis density remain separate
until the final sum in units of the Euler volume. -/
namespace OppermannP2.ShiftedIdentityRay

open Finset Real TentTailCount
open LegendreP2.DyadicPrimeMass (Theta4)
open LegendreP2.FullScore (Cell)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSieveShiftedMass (triangularMean shiftWidth mean_const mean_mono)
open HeadTailAddresses (addressSize)
open EulerScoreLaw (law)
open TailHeight (height2 height2_log)
open PrefixCrossedMomentsAudit (dyad)
open ShiftedIdentityGroup (contribution density density_le density_nonneg)
open ShiftedIdentityMoments (diagonalBudget positiveBudget)
open ShiftedIdentityScalar (fee weighted_diagonal weighted_positive_tapered taper taper_at_start)
open private dyad_pos dyad_rpow cast_axis from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private tailFee window_nonneg from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit

noncomputable section

private theorem abs_mean_le {W : ℕ} {f : ℕ → ℝ} {price : ℝ} (W0 : 0 < W)
    (uniform : ∀ u < W, ∀ v < W, |f (u+v)| ≤ price) :
    |triangularMean W f| ≤ price := by
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [← mean_const W0 (-price)]
    exact mean_mono (fun u hu v hv => (abs_le.mp (uniform u hu v hv)).1)
  · rw [← mean_const W0 price]
    exact mean_mono (fun u hu v hv => (abs_le.mp (uniform u hu v hv)).2)

set_option maxHeartbeats 1000000 in
/-- Any selected short-axis subfamily spends the same aggregate price
with its own reciprocal density, independently of the comparison chart. -/
theorem price_on_ray_tapered {n A B : ℕ} {terminal : ℕ → ℤ}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (height : 1398 ≤ height2 n) (length : 0.99*sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (choices : ∀ p ∈ ordinarySet (reference n),∃ w > 0,(terminal p,w) ∈ law p)
    (T : Finset Cell) (covered : T ⊆ OccupiedSupport.boxes n 0 terminal) (rho : Cell → ℝ)
    (rho_nonneg : ∀ k∈T, 0 ≤ rho k)
    (rho_le : ∀ k∈T, rho k ≤ ((OccupiedSupport.shortAxis n 0 terminal k.2).card:ℝ)/dyad k.2) :
    let r : ℝ := halfRadius (B-A)
    let V := Volume.sieveVolume (cutoff n)
    fee (height2 n) * (∑ k∈T, ShiftedIdentityTensor.boxPrice (2^k.1) (2^k.2)
      (reference n) r (rho k)) ≤
      (0.003103949+0.002446013*taper (height2 n)+0.000000000001)*(r*V) := by
  intro r V
  let h := height2 n
  let L := logReference n
  let F := fee h
  let P (k : Cell) := ShiftedIdentityTensor.positivePrice (2^k.1) (2^k.2) (reference n) r (rho k)
  let D (k : Cell) := ShiftedIdentityTensor.diagonalPrice (2^k.1) (2^k.2) r
  let I (k : Cell) := ImprovedIdentityInverse.normalizedPrice (2^k.1) (2^k.2) (reference n) r (rho k)
  have Lmin : 968 ≤ L := ShiftedWindowAt968.log_floor height
  have lp : 0 < L := by linarith only [Lmin]
  have r0 : 0 ≤ r := Nat.cast_nonneg _
  have v0 : 0 ≤ V := (Volume.sieveVolume_pos _).le
  have F0 : 0 ≤ F := ShiftedIdentityScalar.fee_nonneg height
  have Lh : L = h*log 2 := (height2_log n).symm
  obtain ⟨xp,_,_,_,radius⟩ := ShiftedWindowAt968.window_parameters hn ha hab hb Lmin length
  have X : reference n = dyad h := by
    unfold dyad
    rw [rpow_def_of_pos (by norm_num),mul_comm,← Lh,exp_log xp]
  have root : sqrt (reference n) = dyad (h/2) := by
    rw [X,sqrt_eq_rpow,dyad_rpow]
    congr 1
    ring
  rw [root] at radius
  have feeRead : F = 1.644*HeadTailBoxKernel.tailFee 1
      (ScoreSieveWordMasks.comparisonCost (addressSize n)) := by
    unfold F fee addressSize
    rw [height2_log]
  have feeFold : F = tailFee (ScoreSieveWordMasks.comparisonCost (addressSize n)) := by
    rw [feeRead]
    unfold HeadTailBoxKernel.tailFee tailFee
    simp only [ite_true]
    ring
  have rho1 (k : Cell) (hk : k ∈ T) : rho k ≤ 1 := by
    apply (rho_le k hk).trans
    apply (div_le_iff₀ (dyad_pos _)).mpr
    rw [one_mul,←cast_axis]
    have card := card_le_card (OccupiedWindowDensity.short_axis_box (s:=0) k.2
      (le_trans (by norm_num) Lmin) choices)
    rw [Nat.card_Ico,show 2*2^k.2 - 2^k.2 = (2:ℕ)^k.2 by omega] at card
    exact_mod_cast card
  obtain ⟨pricedD,pricedP⟩ := ShiftedIdentityMoments.sum_diagonal_positive theta xp
    (le_trans (by norm_num) Lmin) choices T covered rho rho_nonneg rho_le radius
  have inv := FeeWeightedInverse.weighted_occupied_from_window theta xp height length choices covered
    rho_nonneg rho1
  change r*tailFee (ScoreSieveWordMasks.comparisonCost (addressSize n))*(∑ k∈T,I k) ≤ _ at inv
  rw [←feeFold,mul_comm r F] at inv
  have vol := ShiftedMainGeometry.volume_lower_at_968 theta Lmin
  have volumeFit : (1:ℝ) ≤ V*(((31/250:ℝ)/0.56)*L) := by
    change (14/25:ℝ) < V*((31/250:ℝ)*L) at vol
    calc
      _ = (14/25)*(1/0.56) := by norm_num
      _ ≤ (V*((31/250:ℝ)*L))*(1/0.56) := mul_le_mul_of_nonneg_right vol.le (by norm_num)
      _ = _ := by ring
  have credit {x cap : ℝ} (x0 : 0 ≤ x) (hit : ((31/250:ℝ)/0.56)*L*F*x ≤ cap) :
      F*r*x ≤ cap*(r*V) := by
    calc
      _ = F*r*x*1 := (mul_one _).symm
      _ ≤ F*r*x*(V*(((31/250:ℝ)/0.56)*L)) := mul_le_mul_of_nonneg_left volumeFit (by positivity)
      _ = ((31/250:ℝ)/0.56*L*F*x)*(r*V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hit (by positivity)
  have d0 : 0 ≤ diagonalBudget h := by
    have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤1398).trans height
    have dy := (dyad_pos (-0.02705*h)).le
    unfold diagonalBudget HeadTailLowScalar.diagonalWidth HeadTailLowScalar.diagonalRoot
    positivity
  have p0 : 0 ≤ positiveBudget h := by
    have dy := (dyad_pos (-0.021925*h)).le
    have win : 0 ≤ HeadTailWindowMoment.windowMoment (1/2) 0.1041 0.0132 h 0.0005 := by
      apply window_nonneg (by norm_num)
      unfold HeadTailWindowMoment.lowerEdge
      rw [mul_assoc,←Lh]
      linarith only [Lmin]
    unfold positiveBudget
    positivity
  have dcap := weighted_diagonal height
  have pcap := weighted_positive_tapered height
  rw [←Lh] at dcap pcap
  have dpaid := (mul_le_mul_of_nonneg_left pricedD (by positivity : 0 ≤ F*r)).trans (credit d0 dcap)
  have ppaid := (mul_le_mul_of_nonneg_left pricedP (by positivity : 0 ≤ F*r)).trans (credit p0 pcap)
  calc
    _ = F*r*(∑ k∈T,D k)+F*r*(∑ k∈T,P k)+F*r*(∑ k∈T,I k) := by
      simp only [ShiftedIdentityTensor.boxPrice,D,P,I,sum_add_distrib,←mul_sum]
      ring
    _ ≤ 0.003103949*(r*V)+(0.002446013*taper h)*(r*V)+0.000000000001*(r*V) :=
      add_le_add (add_le_add dpaid ppaid) inv
    _ = _ := by ring

theorem price_on_ray {n A B : ℕ} {terminal : ℕ → ℤ}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (height : 1398 ≤ height2 n) (length : 0.99*sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (choices : ∀ p ∈ ordinarySet (reference n),∃ w > 0,(terminal p,w) ∈ law p)
    (T : Finset Cell) (covered : T ⊆ OccupiedSupport.boxes n 0 terminal) (rho : Cell → ℝ)
    (rho_nonneg : ∀ k∈T, 0 ≤ rho k)
    (rho_le : ∀ k∈T, rho k ≤ ((OccupiedSupport.shortAxis n 0 terminal k.2).card:ℝ)/dyad k.2) :
    let r : ℝ := halfRadius (B-A)
    let V := Volume.sieveVolume (cutoff n)
    fee (height2 n) * (∑ k∈T, ShiftedIdentityTensor.boxPrice (2^k.1) (2^k.2)
      (reference n) r (rho k)) ≤ 0.00555*(r*V) := by
  intro r V
  refine (price_on_ray_tapered theta hn ha hab hb height length choices T covered rho rho_nonneg rho_le).trans ?_
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) (Volume.sieveVolume_pos _).le)
  linarith only [taper_at_start height]

set_option maxHeartbeats 1000000 in
/-- All four column groups and the shared shift average on any subset
of the original occupied boxes with a nonzero long dyadic index. -/
theorem identity_on_ray_tapered {n A B : ℕ} {terminal : ℕ → ℤ} {includeEmpty : Bool}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (height : 1398 ≤ height2 n) (length : 0.99*sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (choices : ∀ p ∈ ordinarySet (reference n),∃ w > 0,(terminal p,w) ∈ law p)
    (T : Finset Cell) (covered : T ⊆ OccupiedSupport.boxes n 0 terminal) (long : ∀ k ∈ T, 0 < k.1)
    (chart : Cell → ℕ → ShiftedTailTransport.Cuts n includeEmpty) :
    let r : ℝ := halfRadius (B-A)
    let V := Volume.sieveVolume (cutoff n)
    let W := shiftWidth (logReference n)
    (∑ k ∈ T,|triangularMean W (fun s => contribution n A B s terminal k (chart k s))|) ≤
      (0.003103949+0.002446013*taper (height2 n)+0.000000000001)*(r*V) := by
  intro r V W
  have Lmin := ShiftedWindowAt968.log_floor height
  obtain ⟨_,wide,_,_,_⟩ := ShiftedWindowAt968.window_parameters hn ha hab hb Lmin length
  have large : 3 ≤ cutoff n := by
    change (3:ℝ) ≤ exp ((31/250:ℝ)*logReference n)
    exact (show (3:ℝ) ≤ (31/250:ℝ)*logReference n+1 by linarith only [Lmin]).trans (add_one_le_exp _)
  have W0 : 0 < W := by simp [W,shiftWidth]
  have feeRead : fee (height2 n) = 1.644*HeadTailBoxKernel.tailFee 1
      (ScoreSieveWordMasks.comparisonCost (addressSize n)) := by
    unfold fee addressSize
    rw [height2_log]
  calc
    _ ≤ ∑ k∈T, fee (height2 n) *
        ShiftedIdentityTensor.boxPrice (2^k.1) (2^k.2) (reference n) r (density n terminal k) := by
      apply sum_le_sum
      intro k hk
      apply abs_mean_le W0
      intro a _ b _
      rw [feeRead]
      exact ShiftedIdentityGroup.identity_box theta hn ha hab hb wide Lmin large choices (covered hk) (long k hk)
        (chart k (a+b))
    _ ≤ _ := by
      rw [← mul_sum]
      exact price_on_ray_tapered theta hn ha hab hb height length choices T covered _ (fun k _ => density_nonneg n terminal k)
        (fun k _ => density_le n terminal k)

#print axioms price_on_ray
#print axioms identity_on_ray_tapered

end
end OppermannP2.ShiftedIdentityRay
