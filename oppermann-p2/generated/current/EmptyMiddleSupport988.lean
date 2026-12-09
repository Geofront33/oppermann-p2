import EmptyMiddleSplitTensor
import EmptyMiddleRay1230
import OddSmallPairMass

/-! The common two-prime short corner at the 988 anchor. Empty long
columns use one density whether their area is full or geometrically smaller. -/
namespace OppermannP2.EmptyMiddleSupport988

open Finset Real
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open OddSmallPairMass (card_of_pair)
open private integralRadius from OppermannP2.Analytic.ExplicitPrimeEstimates

theorem pair_product_fits {h : ℝ} {j p q : ℕ} (height : 988 ≤ h)
    (near : (0.162:ℝ)*h-j ≤ 16) (pp : 0 < p) (qp : 0 < q)
    (lp : log (p:ℝ) ≤ (0.054*h+(0.162*h-j))*log 2)
    (lq : log (q:ℝ) ≤ (0.054*h+(0.162*h-j))*log 2) : 2*(p*q) ≤ 2^j := by
  have logs : (1:ℝ)+2*(0.054*h+(0.162*h-j)) ≤ j := by linarith only [height,near]
  have mul := mul_le_mul_of_nonneg_right logs (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have cast : (2:ℝ)*((p:ℝ)*q) ≤ (2:ℝ)^j := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),log_pow]
    linarith only [mul,lp,lq]
  exact_mod_cast cast

open TentTailCount (reference logReference cutoff)
open TailHeight (height2 height2_log)
open ScoreSievePhysicalAxes (ordinarySet)
open ShiftedTailTransport (tailRowsAt)
open OccupiedNarrowBandEnergy (band gap deficit upperLog upper_log)
open private short_read_at from ShiftedTailTransport

theorem actual_short_card {n : ℕ} {k : LegendreP2.FullScore.Cell} {terminal : ℕ → ℤ}
    (height : 988 ≤ height2 n) (near : (0.162:ℝ)*height2 n-k.2 ≤ 16)
    (large : 3 ≤ cutoff n)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈EulerScoreLaw.law q) :
    ((tailRowsAt n 0.442 terminal k).card:ℝ) ≤
      ((2^k.2:ℕ):ℝ)*HeadTailPairDensity.mass (band n 0.442 k.2)^2/2 := by
  let S := tailRowsAt n 0.442 terminal k
  let P := band n 0.442 k.2
  let N : ℕ := 2^k.2
  have scale : logReference n = height2 n*log 2 := (height2_log n).symm
  have axis : log (N:ℝ)=(k.2:ℝ)*log 2 := by dsimp [N]; push_cast; rw [log_pow]
  have hL : 1 ≤ logReference n := by
    rw [scale]
    have lower := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    linarith only [lower,Real.log_two_gt_d9]
  have top : exp ((31/250:ℝ)*logReference n) < (N:ℝ) := by
    rw [←exp_log (by unfold N; positivity : 0 < (N:ℝ)),scale,axis]
    apply exp_lt_exp.mpr
    have edge : (31/250:ℝ)*height2 n < k.2 := by linarith only [height,near]
    simpa only [mul_assoc] using mul_lt_mul_of_pos_right edge (log_pos (by norm_num : (1:ℝ)<2))
  have info (m : ℕ) (hm : m∈S) := short_read_at large hm
  have support : HeadTailPairDensity.PairSupport P S := by
    intro m hm
    have left : (N:ℝ) ≤ m := by exact_mod_cast (mem_Ico.mp (info m hm).2.1).1
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_filter.mp hm).1
    obtain ⟨inside,_⟩ := mem_filter.mp hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp inside
    exact OccupiedWindowDensity.pair_above_cutoff_at hL
      (by norm_num : (0.442:ℝ) ≤ 0.467) choices ha top left
  have prime (p : ℕ) (hp : p∈P) := (HeadTailPairDensity.mem_primeBand.mp hp).1
  have high (p : ℕ) (hp : p∈P) :
      log (p:ℝ) ≤ (0.054*height2 n+(0.162*height2 n-k.2))*log 2 := by
    have bound := upper_log n 0.442 k.2 p hp
    unfold upperLog deficit gap at bound
    rw [scale,show log ((2^k.2:ℕ):ℝ)=(k.2:ℝ)*log 2 from axis] at bound
    norm_num only [ScoreSieveDyadicBudget.gross] at bound
    convert bound using 1; ring
  exact card_of_pair S P (fun m hm => ⟨(mem_Ico.mp (info m hm).2.1).1,
      (mem_Ico.mp (info m hm).2.1).2,(info m hm).2.2.1⟩) prime
    (fun p hp q hq _ => pair_product_fits height near (prime p hp).pos (prime q hq).pos
      (high p hp) (high q hq)) support

/-- The only finite sum needed by the reduced empty-middle density. -/
def nearMass (k : ℕ) : ℚ :=
  (2*((k:ℚ)+1)+0.001)/(53.352-((k:ℚ)+1)-0.001)+0.0002

theorem actual_near_mass {n j slot : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 988 ≤ height2 n) (finite : slot < 16)
    (nonneg : 0 ≤ (0.162:ℝ)*height2 n-j) (near : (0.162:ℝ)*height2 n-j < slot+1) :
    NarrowBandEnergy.harmonic (band n 0.442 j) ≤ (nearMass slot:ℝ) := by
  let loss := (0.162:ℝ)*height2 n-j
  let mid := (0.054:ℝ)*height2 n
  let a := (mid-loss)*log 2-EulerScoreLaw.delta
  let z := (mid+loss)*log 2
  let floor := (53.352:ℝ)-((slot:ℝ)+1)-0.001
  let bandSpan := 2*((slot:ℝ)+1)+0.001
  have small : (slot:ℝ)+1 ≤ 16 := by exact_mod_cast (Nat.succ_le_of_lt finite)
  have floorBound : 37.351 ≤ floor := by unfold floor; linarith only [small]
  have lp : 0 < log (2:ℝ) := log_pos (by norm_num)
  have delta := show EulerScoreLaw.delta ≤ 0.001*log 2 by
    unfold EulerScoreLaw.delta
    linarith only [Real.log_two_gt_d9]
  have lower : floor*log 2 ≤ a := by
    have midBound := mul_le_mul_of_nonneg_left height (by norm_num : (0:ℝ) ≤ 0.054)
    have lower := mul_le_mul_of_nonneg_right
      (show floor+0.001 ≤ mid-loss by unfold floor mid loss; linarith only [midBound,near]) lp.le
    rw [add_mul] at lower
    exact (le_sub_iff_add_le.mpr lower).trans (sub_le_sub_left delta _)
  have a25 : 25 ≤ a := by
    have lg := mul_le_mul_of_nonneg_right floorBound lp.le
    linarith only [lower,lg,Real.log_two_gt_d9]
  have ap : 0 < a := by linarith only [a25]
  have az : a ≤ z := by
    unfold a z
    linarith only [mul_nonneg (show 0 ≤ loss from nonneg) lp.le,
      show 0 ≤ EulerScoreLaw.delta by norm_num [EulerScoreLaw.delta]]
  have span : z-a ≤ bandSpan*log 2 := by
    have upper := mul_le_mul_of_nonneg_right
      (show loss ≤ (slot:ℝ)+1 from near.le) lp.le
    unfold a z bandSpan
    linarith only [upper,delta]
  have logBound : log (z/a) ≤ bandSpan/floor := by
    have fp : 0 < floor := by linarith only [floorBound]
    have wp : 0 ≤ bandSpan := by unfold bandSpan; positivity
    have start : log (z/a) ≤ (z-a)/a := by
      rw [sub_div,div_self ap.ne']
      exact log_le_sub_one_of_pos (div_pos (ap.trans_le az) ap)
    exact start.trans ((div_le_div_of_nonneg_right span ap.le).trans
      ((div_le_div_of_nonneg_left (mul_nonneg wp lp.le) (mul_pos fp lp) lower).trans_eq
        (by field_simp)))
  have expLower : (100000:ℝ) ≤ exp 25 :=
    (show (100000:ℝ) ≤ 25^7/((Nat.factorial 7:ℕ):ℝ) by norm_num).trans
      (pow_div_factorial_le_exp _ (by norm_num) 7)
  have expSmall : exp (-a) ≤ 0.00001 := by
    rw [exp_neg,←one_div]
    exact (one_div_le_one_div_of_le (by norm_num) (expLower.trans (exp_le_exp.mpr a25))).trans_eq
      (by norm_num)
  have rad : ExplicitPrimeEstimates.reciprocalRadius a ≤ 0.00012 :=
    (ExplicitPrimeEstimates.reciprocalRadius_antitone (by norm_num : (0:ℝ)<25) a25).trans
      (by norm_num [ExplicitPrimeEstimates.reciprocalRadius,integralRadius])
  have edge : band n 0.442 j = HeadTailPairDensity.primeBand a z := by
    have dyadic : log ((2^j:ℕ):ℝ)=(j:ℝ)*log 2 := by push_cast; rw [log_pow]
    unfold band upperLog deficit gap
    rw [dyadic,←height2_log]
    norm_num [ScoreSieveDyadicBudget.gross,a,z,mid,loss]
    congr 1 <;> ring
  rw [edge]
  have mass := OccupiedNarrowBandEnergy.band_harmonic theta (show 4 ≤ a by linarith only [a25]) az
  have casts : (nearMass slot:ℝ) = bandSpan/floor+0.0002 := by
    unfold nearMass bandSpan floor
    push_cast
    norm_num
  rw [casts]
  linarith only [mass,logBound,rad,expSmall]

theorem rounded_near_moment :
    let q : ℚ := 0.707107
    (∑ k ∈ range 16, ((nearMass k)^2/2)*q^k)+q^16/(1-q) ≤ 0.075 := by
  decide +kernel


open ScoreSievePhysicalAxes (ordinarySet)
open EulerScoreLaw (law)
open PrefixCrossedMomentsAudit (dyad G)
open ShiftedIdentityTensor (positivePrice)
open ShiftedIdentityMoments (positiveFactor positiveMoment)
open EmptyMiddleSplitTensor (rho rho_nonneg rho_le_one)
open private dyad_add dyad_pos G_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private ratio_power from EmptyMiddleRay1230
open private geom_bound from PositiveNarrowVector

noncomputable section

private def density (k : ℕ) : ℝ := ((nearMass k:ℝ)^2)/2

private theorem density_nonneg (k : ℕ) : 0 ≤ density k := div_nonneg (sq_nonneg _) (by norm_num)

private theorem real_moment :
    (∑ k∈range 16,density k*dyad (-(k:ℝ)/2))+dyad (-(16:ℝ)/2)*G (1/2) ≤ 0.075 := by
  let q : ℝ := 0.707107
  have cmp : (PositiveNarrowVector.q:ℝ) ≤ q := by norm_num [q,PositiveNarrowVector.q]
  have power (k : ℕ) : dyad (-(k:ℝ)/2) ≤ q^k :=
    (ratio_power k).trans (pow_le_pow_left₀ (by norm_num [PositiveNarrowVector.q]) cmp k)
  have other : G (1/2) ≤ (1-q)⁻¹ := geom_bound.trans (inv_anti₀ (by norm_num [q]) (sub_le_sub_left cmp 1))
  have near : (∑ k∈range 16,density k*dyad (-(k:ℝ)/2)) ≤ ∑ k∈range 16,density k*q^k :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (power k) (density_nonneg k)
  have deep := mul_le_mul (power 16) other (G_pos (by norm_num)).le
    (show 0 ≤ q^16 by unfold q; positivity)
  have rational := (Rat.cast_le (K:=ℝ)).mpr rounded_near_moment
  rw [show ((0.075:ℚ):ℝ)=0.075 by norm_num] at rational
  exact (add_le_add near deep).trans (by
    simpa only [q,density,Rat.cast_add,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,
      Rat.cast_sub,Rat.cast_inv,Rat.cast_one,Rat.cast_ofNat,div_eq_mul_inv,
      show ((0.707107:ℚ):ℝ)=0.707107 by norm_num] using rational)

theorem actual_positive_sum_with_area {n : ℕ} {terminal : ℕ → ℤ} {r top : ℝ} (theta : Theta4)
    (height : 988 ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈law q)
    (radius : (0.4949:ℝ)*dyad (height2 n/2) ≤ r)
    (T : Finset Cell) (valid : ∀ x∈T,(x.2:ℝ) ≤ 0.162*height2 n ∧ (x.1:ℝ)+x.2 ≤ top) :
    (∑ x∈T,positivePrice (2^x.1) (2^x.2) (dyad (height2 n)) r (rho n 0.442 terminal x)) ≤
      positiveFactor 0.4949 (height2 n)*(dyad ((top+0.162*height2 n)/2)*G (1/2)*0.075) := by
  let h := height2 n
  have caps (x : Cell) (hx : x∈T) :
      let k := ⌊0.162*h-(x.2:ℝ)⌋₊
      rho n 0.442 terminal x ≤ if k<16 then density k else 1 := by
    intro k
    by_cases active : k<16
    · rw [ite_eq_left active]
      have nonneg : 0 ≤ (0.162:ℝ)*height2 n-(x.2:ℝ) := sub_nonneg.mpr (valid x hx).1
      have near : (0.162:ℝ)*height2 n-(x.2:ℝ) < (k:ℝ)+1 := Nat.lt_floor_add_one _
      have near16 : (0.162:ℝ)*height2 n-(x.2:ℝ) ≤ 16 :=
        near.le.trans (by exact_mod_cast (Nat.succ_le_of_lt active))
      have count := actual_short_card (terminal:=terminal) (k:=x) height near16 large choices
      have moment := actual_near_mass theta height active nonneg near
      have norm : HeadTailPairDensity.mass (OccupiedNarrowBandEnergy.band n 0.442 x.2) =
          NarrowBandEnergy.harmonic (OccupiedNarrowBandEnergy.band n 0.442 x.2) := by
        simp only [HeadTailPairDensity.mass,NarrowBandEnergy.harmonic,one_div]
      rw [norm] at count
      have h0 : 0 ≤ NarrowBandEnergy.harmonic (OccupiedNarrowBandEnergy.band n 0.442 x.2) := by
        unfold NarrowBandEnergy.harmonic
        positivity
      have pay := pow_le_pow_left₀ h0 moment 2
      unfold rho density
      apply (div_le_iff₀ (by positivity : (0:ℝ)<((2^x.2:ℕ):ℝ))).mpr
      refine count.trans ?_
      calc
        _ ≤ ((2^x.2:ℕ):ℝ)*(nearMass k:ℝ)^2/2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left pay (by positivity)) (by norm_num)
        _ = _ := by ring
    · rw [ite_eq_right active]
      exact rho_le_one large
  have area := PositiveNarrowRay.crossed_positive T valid 0 16 density (fun _ => 0)
    density_nonneg (fun _ => le_rfl) (rho n 0.442 terminal) (by
      intro x hx
      simpa only [Nat.not_lt_zero,ite_false,mul_one] using caps x hx)
  have pow0 : dyad (-(0:ℝ)/2)=1 := by norm_num [dyad]
  simp only [Nat.cast_zero,pow0,zero_add,mul_one] at area
  have up := area.trans (mul_le_mul_of_nonneg_left real_moment
    (mul_nonneg (dyad_pos _).le (G_pos (by norm_num)).le))
  let F := positiveFactor 0.4949 h
  have F0 : 0 ≤ F := by unfold F positiveFactor; have := (dyad_pos (-3*h/8)).le; positivity
  calc
    _ ≤ ∑ x∈T,F*(rho n 0.442 terminal x*dyad ((x.1:ℝ)/2+x.2)) := by
      apply sum_le_sum
      intro x hx
      simpa only [F,positiveMoment,show ∀ a:ℝ,(1/2:ℝ)*a=a/2 by intro a; ring] using
        ShiftedIdentityMoments.positive_le x (by norm_num) (rho_nonneg n 0.442 terminal x) radius
    _ = F*(∑ x∈T,rho n 0.442 terminal x*dyad ((x.1:ℝ)/2+x.2)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left up F0


#print axioms actual_positive_sum_with_area

end
end OppermannP2.EmptyMiddleSupport988
