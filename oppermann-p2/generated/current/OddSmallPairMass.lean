import OccupiedNarrowBandEnergy

/-! Count the unordered required prime pair on odd short moduli. Small
pair products ensure that the endpoint term fits within half the unrestricted
count. This supplies the factor `1/2` in the near-corner reciprocal moment. -/

namespace OppermannP2.OddSmallPairMass

open Finset Real
open private integralRadius from OppermannP2.Analytic.ExplicitPrimeEstimates

theorem card_of_pair (S P : Finset ℕ) {N : ℕ}
    (box : ∀ m∈S, N ≤ m ∧ m < 2*N ∧ Odd m)
    (prime : ∀ p∈P,p.Prime)
    (small : ∀ p∈P, ∀ q∈P, p≠q → 2*(p*q) ≤ N)
    (cover : HeadTailPairDensity.PairSupport P S) :
    (S.card:ℝ) ≤ (N:ℝ)*HeadTailPairDensity.mass P^2/2 := by
  classical
  let pairs := P.powersetCard 2
  let d (C : Finset ℕ) := ∏ p∈C,p
  let fiber (C : Finset ℕ) := S.filter (fun m => d C ∣ m)
  have inside : S ⊆ pairs.biUnion fiber := by
    intro m hm
    obtain ⟨p,hp,q,hq,different,divides⟩ := cover m hm
    refine mem_biUnion.mpr ⟨{p,q},mem_powersetCard.mpr ⟨by simp [insert_subset,hp,hq],
      by simp [different]⟩,mem_filter.mpr ⟨hm,?_⟩⟩
    simpa [d,different] using divides
  have card : S.card ≤ ∑ C∈pairs,(fiber C).card :=
    (card_le_card inside).trans card_biUnion_le
  have charge (C : Finset ℕ) (inPairs : C∈pairs) :
      ((fiber C).card:ℝ) ≤ (N:ℝ)*∏ p∈C,(p:ℝ)⁻¹ := by
    obtain ⟨sub,cardinality⟩ := mem_powersetCard.mp inPairs
    obtain ⟨p,q,different,decomp⟩ := card_eq_two.mp cardinality
    have smallProduct : 2*d C ≤ N := by
      rw [decomp] at sub ⊢
      simpa [d,different] using small p (sub (by simp)) q (sub (by simp)) different
    have pos : 0 < d C := prod_pos (fun p hp => (prime p (sub hp)).pos)
    have limit := ImprovedFrequencyDiagonal.odd_box_multiples (d:=d C) S box
    have bound : ((fiber C).card:ℝ) ≤ ((N-1:ℕ):ℝ)/(2*(d C:ℝ))+1 := by
      have quotient : (((N-1)/(2*d C):ℕ):ℝ) ≤ ((N-1:ℕ):ℝ)/(2*(d C:ℝ)) := by
        apply (le_div_iff₀ (show 0 < 2*(d C:ℝ) by exact_mod_cast Nat.mul_pos (by decide) pos)).mpr
        exact_mod_cast Nat.div_mul_le_self (N-1) (2*d C)
      exact (show ((fiber C).card:ℝ) ≤ (((N-1)/(2*d C):ℕ):ℝ)+1 by exact_mod_cast limit).trans
        (add_le_add_left quotient _)
    have twice : (2:ℝ)*(d C:ℝ) ≤ N := by exact_mod_cast smallProduct
    have dp : (0:ℝ) < d C := by exact_mod_cast pos
    have less : ((N-1:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    have paid : ((N-1:ℕ):ℝ)/(2*(d C:ℝ))+1 ≤ (N:ℝ)/(d C:ℝ) := by
      apply (le_div_iff₀ dp).mpr
      field_simp
      linarith only [twice,less]
    refine bound.trans (paid.trans_eq ?_)
    simp [d,div_eq_mul_inv,←prod_inv_distrib]
  have raw : (S.card:ℝ) ≤ (N:ℝ)*DistinctProductMass.mass P (fun p => (p:ℝ)⁻¹) 2 := by
    calc
      _ ≤ ∑ C∈pairs,((fiber C).card:ℝ) := by exact_mod_cast card
      _ ≤ ∑ C∈pairs,(N:ℝ)*∏ p∈C,(p:ℝ)⁻¹ := sum_le_sum charge
      _ = _ := by simp only [DistinctProductMass.mass,pairs,mul_sum]
  have factorial := DistinctProductMass.mass_le P (f:=fun p => (p:ℝ)⁻¹) (fun _ => by positivity) 2
  unfold HeadTailPairDensity.mass
  norm_num [Nat.factorial_succ] at factorial
  exact raw.trans ((mul_le_mul_of_nonneg_left factorial (Nat.cast_nonneg N)).trans_eq (by ring))

theorem pair_product_fits {h : ℝ} {j p q : ℕ} (height : 1077 ≤ h)
    (near : (0.1584:ℝ)*h-j ≤ 16) (pp : 0 < p) (qp : 0 < q)
    (lp : log (p:ℝ) ≤ (0.0528*h+(0.1584*h-j))*log 2)
    (lq : log (q:ℝ) ≤ (0.0528*h+(0.1584*h-j))*log 2) : 2*(p*q) ≤ 2^j := by
  have logs : (1:ℝ)+2*(0.0528*h+(0.1584*h-j)) ≤ j := by linarith only [height,near]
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
    (height : 1077 ≤ height2 n) (near : (0.1584:ℝ)*height2 n-k.2 ≤ 16)
    (large : 3 ≤ cutoff n)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈EulerScoreLaw.law q) :
    ((tailRowsAt n 0.4444 terminal k).card:ℝ) ≤
      ((2^k.2:ℕ):ℝ)*HeadTailPairDensity.mass (band n 0.4444 k.2)^2/2 := by
  let S := tailRowsAt n 0.4444 terminal k
  let P := band n 0.4444 k.2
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
      (by norm_num : (0.4444:ℝ) ≤ 0.467) choices ha top left
  have prime (p : ℕ) (hp : p∈P) := (HeadTailPairDensity.mem_primeBand.mp hp).1
  have high (p : ℕ) (hp : p∈P) :
      log (p:ℝ) ≤ (0.0528*height2 n+(0.1584*height2 n-k.2))*log 2 := by
    have bound := upper_log n 0.4444 k.2 p hp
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
  (2*((k:ℚ)+1)+0.001)/(56.8656-((k:ℚ)+1)-0.001)+0.0002

theorem actual_near_mass {n j slot : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 1077 ≤ height2 n) (finite : slot < 16)
    (nonneg : 0 ≤ (0.1584:ℝ)*height2 n-j) (near : (0.1584:ℝ)*height2 n-j < slot+1) :
    NarrowBandEnergy.harmonic (band n 0.4444 j) ≤ (nearMass slot:ℝ) := by
  let loss := (0.1584:ℝ)*height2 n-j
  let mid := (0.0528:ℝ)*height2 n
  let a := (mid-loss)*log 2-EulerScoreLaw.delta
  let z := (mid+loss)*log 2
  let floor := (56.8656:ℝ)-((slot:ℝ)+1)-0.001
  let bandSpan := 2*((slot:ℝ)+1)+0.001
  have small : (slot:ℝ)+1 ≤ 16 := by exact_mod_cast (Nat.succ_le_of_lt finite)
  have floorBound : 40.8646 ≤ floor := by unfold floor; linarith only [small]
  have lp : 0 < log (2:ℝ) := log_pos (by norm_num)
  have delta := show EulerScoreLaw.delta ≤ 0.001*log 2 by
    unfold EulerScoreLaw.delta
    linarith only [Real.log_two_gt_d9]
  have lower : floor*log 2 ≤ a := by
    have midBound := mul_le_mul_of_nonneg_left height (by norm_num : (0:ℝ) ≤ 0.0528)
    have lower := mul_le_mul_of_nonneg_right
      (show floor+0.001 ≤ mid-loss by unfold floor mid loss; linarith only [midBound,near]) lp.le
    rw [add_mul] at lower
    exact (le_sub_iff_add_le.mpr lower).trans (sub_le_sub_left delta _)
  have a28 : 28 ≤ a := by
    have lg := mul_le_mul_of_nonneg_right floorBound lp.le
    linarith only [lower,lg,Real.log_two_gt_d9]
  have ap : 0 < a := by linarith only [a28]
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
        (by field_simp <;> ring)))
  have expLower : (100000:ℝ) ≤ exp 28 :=
    (show (100000:ℝ) ≤ 28^6/((Nat.factorial 6:ℕ):ℝ) by norm_num).trans
      (pow_div_factorial_le_exp _ (by norm_num) 6)
  have expSmall : exp (-a) ≤ 0.00001 := by
    rw [exp_neg,←one_div]
    exact (one_div_le_one_div_of_le (by norm_num) (expLower.trans (exp_le_exp.mpr a28))).trans_eq
      (by norm_num)
  have rad : ExplicitPrimeEstimates.reciprocalRadius a ≤ 0.0001 :=
    (ExplicitPrimeEstimates.reciprocalRadius_antitone (by norm_num : (0:ℝ)<28) a28).trans
      (by norm_num [ExplicitPrimeEstimates.reciprocalRadius,integralRadius])
  have edge : band n 0.4444 j = HeadTailPairDensity.primeBand a z := by
    have dyadic : log ((2^j:ℕ):ℝ)=(j:ℝ)*log 2 := by push_cast; rw [log_pow]
    unfold band upperLog deficit gap
    rw [dyadic,←height2_log]
    norm_num [ScoreSieveDyadicBudget.gross,a,z,mid,loss]
    congr 1 <;> ring
  rw [edge]
  have mass := OccupiedNarrowBandEnergy.band_harmonic theta (show 4 ≤ a by linarith only [a28]) az
  have casts : (nearMass slot:ℝ) = bandSpan/floor+0.0002 := by
    unfold nearMass bandSpan floor
    push_cast
    norm_num
  rw [casts]
  linarith only [mass,logBound,rad,expSmall]

theorem rounded_near_moment :
    let q : ℚ := 0.707107
    (∑ k ∈ range 16, ((nearMass k)^2/2)*q^k)+q^16/(1-q) ≤ 0.067 := by
  decide +kernel

#print axioms card_of_pair
#print axioms pair_product_fits
#print axioms actual_short_card
#print axioms actual_near_mass
#print axioms rounded_near_moment

end OppermannP2.OddSmallPairMass
