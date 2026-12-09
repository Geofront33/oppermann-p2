import PositiveNarrowVector

namespace OppermannP2.PositiveNarrowOccupied

open Finset Real
open PositiveNarrowRay (anchorMass anchorOrdinaryTop anchorLongStart)
open PositiveNarrowScalar (massRat mass_cap massRat_nonneg)
open PositiveNarrowVector (anchorTop anchorStart anchorLowerLog startRank markStart markCost
  moment expEval exponential_cap markedDegree plainEval markedEval density energy price_cap)
open OccupiedNarrowBandEnergy (band upperLog shortDensity plainNorm markedNorm markFloor weightCeiling)
open TentTailCount (logReference)
open TailHeight (height2 height2_log)
open LegendreP2.DyadicPrimeMass (Theta4)
open LegendreP2.FullScore (Cell)
open EulerScoreLaw (law)

noncomputable section

theorem short_density_cap {n j k : ℕ} (kmax : k < 42)
    (mass : NarrowBandEnergy.harmonic (band n 0.4444 j) ≤ anchorMass k) :
    shortDensity n 0.4444 j ≤ (density k:ℝ) := by
  have compare := pow_le_pow_left₀
    (by unfold NarrowBandEnergy.harmonic; positivity) (mass.trans (mass_cap kmax)) 2
  unfold shortDensity density
  push_cast
  exact min_le_min le_rfl compare

private theorem anchorTop_cast (k : ℕ) : (anchorTop k:ℝ) = anchorOrdinaryTop k := by
  unfold anchorTop anchorOrdinaryTop
  push_cast
  norm_num

private theorem anchorStart_cast (k : ℕ) : (anchorStart k:ℝ) = anchorLongStart k := by
  unfold anchorStart anchorLongStart
  push_cast
  norm_num

private theorem startRank_le {k r : ℕ} (h : anchorLongStart k ≤ (r:ℝ)*anchorOrdinaryTop k) :
    startRank k ≤ r := by
  have ap : 0 < anchorTop k := by unfold anchorTop; positivity
  unfold startRank
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ ap).mpr
  have translated : ((anchorStart k:ℚ):ℝ) ≤ (((r:ℚ)*anchorTop k:ℚ):ℝ) := by
    simpa only [Rat.cast_mul,Rat.cast_natCast,anchorStart_cast,anchorTop_cast] using h
  exact (Rat.cast_le (K:=ℝ)).mp translated

theorem plain_norm_cap {n j k : ℕ} (kmax : k < 42) (L0 : 0 < logReference n)
    (mass : NarrowBandEnergy.harmonic (band n 0.4444 j) ≤ anchorMass k)
    (upper0 : 0 < upperLog n 0.4444 j)
    (upper : upperLog n 0.4444 j ≤ anchorOrdinaryTop k*logReference n) :
    plainNorm n 0.4444 (anchorLongStart k*logReference n) j ≤ (0.896:ℝ)^2*(plainEval k:ℝ) := by
  let P := band n 0.4444 j
  let I := anchorLongStart k*logReference n
  let R := Icc ⌈I/upperLog n 0.4444 j⌉₊ P.card
  have lowerRank (r : ℕ) (hr : r ∈ R) : startRank k ≤ r := by
    have x := (div_le_iff₀ upper0).mp (Nat.ceil_le.mp (mem_Icc.mp hr).1)
    apply startRank_le
    apply le_of_mul_le_mul_right _ L0
    exact x.trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg r))
  have bound := NarrowBandEnergy.band_tail P R (mass.trans (mass_cap kmax))
    (startRank k) lowerRank
  have expBound := exponential_cap kmax
  have m : ((massRat k:ℝ)^(startRank k)/((startRank k).factorial:ℝ)) = (moment k (startRank k):ℝ) := by
    unfold moment
    push_cast
    rfl
  rw [m] at bound
  change 4*(0.896:ℝ)^2*(∑ r∈R,NarrowBandEnergy.factorialMoment P r) ≤ _
  have M0 : 0 ≤ (moment k (startRank k):ℝ) := by
    unfold moment
    push_cast
    exact div_nonneg (pow_nonneg (by exact_mod_cast massRat_nonneg k) _) (Nat.cast_nonneg _)
  have cost := mul_le_mul_of_nonneg_left (bound.trans (mul_le_mul_of_nonneg_left expBound M0))
    (show 0 ≤ (4:ℝ)*0.896^2 by norm_num)
  unfold plainEval
  push_cast
  convert cost using 1 <;> ring

private theorem markStart_cast (k r : ℕ) :
    (markStart k r:ℝ) = max 0.124 (anchorLongStart k-(r:ℝ)*anchorOrdinaryTop k) := by
  unfold markStart
  push_cast
  rw [anchorStart_cast,anchorTop_cast]

private theorem markCost_cast (u : ℚ) :
    (markCost u:ℝ) = (1-(263/125:ℝ)*(u:ℝ))^2/(u:ℝ) := by
  unfold markCost
  push_cast
  norm_num

private theorem anchorLongStart_le (k : ℕ) : anchorLongStart k ≤ 0.3916 := by
  unfold anchorLongStart
  have sign := div_nonpos_of_nonpos_of_nonneg
    (min_le_right ((k:ℝ)-16) 0) (by norm_num : (0:ℝ)≤1230)
  linarith only [sign]

private theorem mark_price_cap {n j k r : ℕ} (L : (anchorLowerLog:ℝ) ≤ logReference n)
    (upper0 : 0 ≤ upperLog n 0.4444 j)
    (upper : upperLog n 0.4444 j ≤ anchorOrdinaryTop k*logReference n) :
    let C := markFloor n 0.4444 (anchorLongStart k*logReference n) j r
    (2.004*(weightCeiling n C)^2/C) ≤ (2.004/(anchorLowerLog:ℝ))*(markCost (markStart k r):ℝ) := by
  intro C
  let B := logReference n
  let a := (markStart k r:ℝ)
  have lowP : 0 < (anchorLowerLog:ℝ) := by norm_num [anchorLowerLog]
  have bp : 0 < B := lowP.trans_le L
  have aLo : 0.124 ≤ a := by rw [show a= (markStart k r:ℝ) from rfl,markStart_cast]; exact le_max_left _ _
  have ap : 0 < a := (by norm_num : (0:ℝ)<0.124).trans_le aLo
  have cLo : a*B ≤ C := by
    rw [show a= (markStart k r:ℝ) from rfl,markStart_cast,
      max_mul_of_nonneg _ _ bp.le]
    change max (0.124*B) _ ≤ max ((31/250:ℝ)*B) _
    apply max_le
    · norm_num only [show (31/250:ℝ)=0.124 by norm_num]
      exact le_max_left _ _
    · apply le_trans _ (le_max_right _ _)
      have h := mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg r)
      norm_num only [mul_assoc] at h ⊢
      linarith only [h]
  have cHi : C ≤ 0.3916*B := by
    apply max_le
    · have := mul_le_mul_of_nonneg_right (show (31/250:ℝ)≤0.3916 by norm_num) bp.le
      exact this
    · have hi := mul_le_mul_of_nonneg_right (anchorLongStart_le k) bp.le
      have rr := mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) upper0
      linarith only [hi,rr]
  have cp := (mul_pos ap bp).trans_le cLo
  have W0 : 0 ≤ weightCeiling n C := by
    unfold weightCeiling
    have t := (div_le_iff₀ bp).mpr cHi
    have q := mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ)≤263/125)
    rw [←mul_div_assoc] at q
    linarith only [q]
  have WC : weightCeiling n C ≤ 1-(263/125:ℝ)*a := by
    unfold weightCeiling
    change 1-(263/125:ℝ)*C/B ≤ _
    have t := (le_div_iff₀ bp).mpr cLo
    have q := mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ)≤263/125)
    rw [←mul_div_assoc] at q
    linarith only [q]
  have W2 := pow_le_pow_left₀ W0 WC 2
  have denom := (mul_le_mul_of_nonneg_left L ap.le).trans cLo
  rw [markCost_cast]
  change _ ≤ (2.004/(anchorLowerLog:ℝ))*((1-(263/125:ℝ)*a)^2/a)
  calc
    _ ≤ 2.004*(1-(263/125:ℝ)*a)^2/C :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left W2 (by norm_num)) cp.le
    _ ≤ 2.004*(1-(263/125:ℝ)*a)^2/(a*(anchorLowerLog:ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos ap lowP) denom
    _ = _ := by ring

private theorem mark_cost_antitone {u : ℚ} (lo : 0.124 ≤ u) (hi : u ≤ 0.3916) :
    (markCost u:ℝ) ≤ (markCost 0.124:ℝ) := by
  simp only [markCost_cast]
  have l : (0.124:ℝ) ≤ (u:ℝ) := by
    simpa only [show ((0.124:ℚ):ℝ)=0.124 by norm_num] using (Rat.cast_le (K:=ℝ)).mpr lo
  have h : (u:ℝ) ≤ 0.3916 := by
    simpa only [show ((0.3916:ℚ):ℝ)=0.3916 by norm_num] using (Rat.cast_le (K:=ℝ)).mpr hi
  rw [show ((0.124:ℚ):ℝ)=0.124 by norm_num]
  have cmp : (1-(263/125:ℝ)*(u:ℝ))^2 ≤ (1-(263/125:ℝ)*0.124)^2 :=
    pow_le_pow_left₀ (by linarith only [h]) (by linarith only [l]) 2
  calc
    _ ≤ (1-(263/125:ℝ)*0.124)^2/(u:ℝ) :=
      div_le_div_of_nonneg_right cmp (by linarith only [l])
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) l

private theorem markStart_range (k r : ℕ) : (0.124:ℚ) ≤ markStart k r ∧ markStart k r ≤ 0.3916 := by
  unfold markStart
  refine ⟨le_max_left _ _,max_le (by norm_num) ?_⟩
  have a : anchorStart k ≤ 0.3916 := by
    unfold anchorStart
    have term := div_nonpos_of_nonpos_of_nonneg
      (min_le_right ((k:ℚ)-16) 0) (by norm_num : (0:ℚ)≤1230)
    linarith only [term]
  have z : 0 ≤ (r:ℚ)*anchorTop k := by unfold anchorTop; positivity
  linarith only [a,z]

private theorem markCost_nonneg {u : ℚ} (up : 0 < u) : 0 ≤ (markCost u:ℝ) := by
  rw [markCost_cast]
  exact div_nonneg (sq_nonneg _) (by exact_mod_cast up.le)

private theorem moment_cast (k r : ℕ) :
    (moment k r:ℝ) = (massRat k:ℝ)^r/(r.factorial:ℝ) := by
  unfold moment
  push_cast
  rfl

private theorem moment_nonneg (k r : ℕ) : 0 ≤ (moment k r:ℝ) := by
  rw [moment_cast]
  exact div_nonneg (pow_nonneg (by exact_mod_cast massRat_nonneg k) _) (Nat.cast_nonneg _)

set_option maxHeartbeats 800000 in
theorem marked_norm_cap {n j k : ℕ} (kmax : k < 42) (L : (anchorLowerLog:ℝ) ≤ logReference n)
    (mass : NarrowBandEnergy.harmonic (band n 0.4444 j) ≤ anchorMass k)
    (upper0 : 0 ≤ upperLog n 0.4444 j)
    (upper : upperLog n 0.4444 j ≤ anchorOrdinaryTop k*logReference n) :
    markedNorm n 0.4444 (anchorLongStart k*logReference n) j ≤ (markedEval k:ℝ) := by
  let P := band n 0.4444 j
  let I := anchorLongStart k*logReference n
  let R := Icc 1 P.card
  let C := markFloor n 0.4444 I j
  let F : ℝ := 2.004/(anchorLowerLog:ℝ)
  let price (r : ℕ) := 2.004*(weightCeiling n (C r))^2/C r
  let near := R.filter (· <13)
  let far := R.filter fun r => ¬r<13
  let E := (range 12).image (fun r => r+1)
  have F0 : 0 ≤ F := by norm_num [F,anchorLowerLog]
  have cap := mass.trans (mass_cap kmax)
  have alternative (r : ℕ) : price r ≤ F*(markCost (markStart k r):ℝ) :=
    mark_price_cap L upper0 upper
  have termNonneg (r : ℕ) : 0 ≤ (markCost (markStart k r):ℝ) :=
    markCost_nonneg ((by norm_num : (0:ℚ)<0.124).trans_le (markStart_range k r).1)
  have rnear : near ⊆ E := by
    intro r hr
    obtain ⟨rc,r13⟩ := mem_filter.mp hr
    have rp := (mem_Icc.mp rc).1
    exact mem_image.mpr ⟨r-1,mem_range.mpr (by omega),by omega⟩
  have low : (∑ r∈near,price r*NarrowBandEnergy.factorialMoment P r) ≤ F*(markedDegree k:ℝ) := by
    have pre : (∑ r∈near,price r*NarrowBandEnergy.factorialMoment P r) ≤
        ∑ r∈near,F*(markCost (markStart k r):ℝ)*(moment k r:ℝ) := by
      apply sum_le_sum
      intro r _
      have m : NarrowBandEnergy.factorialMoment P r ≤ (moment k r:ℝ) :=
        (NarrowBandEnergy.factorialMoment_le cap r).trans_eq (moment_cast k r).symm
      exact mul_le_mul (alternative r) m (NarrowBandEnergy.factorialMoment_nonneg P r)
        (mul_nonneg F0 (termNonneg r))
    calc
      _ ≤ ∑ r∈E,F*(markCost (markStart k r):ℝ)*(moment k r:ℝ) :=
        pre.trans (sum_le_sum_of_subset_of_nonneg rnear
          (fun r _ _ => mul_nonneg (mul_nonneg F0 (termNonneg r)) (moment_nonneg k r)))
      _ = _ := by
        unfold E markedDegree
        push_cast
        rw [sum_image (fun _ _ _ _ h => Nat.add_right_cancel h),mul_sum]
        apply sum_congr rfl
        intro r _
        ring
  have endCap (r : ℕ) (hr : r∈far) : price r ≤ F*(markCost 0.124:ℝ) := by
    have a := markStart_range k r
    exact (alternative r).trans (mul_le_mul_of_nonneg_left (mark_cost_antitone a.1 a.2) F0)
  have final0 : 0 ≤ (markCost 0.124:ℝ) := markCost_nonneg (by norm_num)
  have farPaid := NarrowBandEnergy.priced_band_tail P far cap price endCap
    (mul_nonneg F0 final0) (r:=13) (fun r hr => le_of_not_gt (mem_filter.mp hr).2)
  rw [←moment_cast] at farPaid
  have high := farPaid.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (exponential_cap kmax) (moment_nonneg k 13)) (mul_nonneg F0 final0))
  change (∑ r∈R,price r*NarrowBandEnergy.factorialMoment P r) ≤ _
  rw [←sum_filter_add_sum_filter_not R (fun r => r<13)
    (fun r => price r*NarrowBandEnergy.factorialMoment P r)]
  refine (add_le_add low high).trans_eq ?_
  unfold markedEval F
  push_cast
  ring

theorem reference_log {n : ℕ} (height : 1230 ≤ height2 n) :
    (anchorLowerLog:ℝ) ≤ logReference n := by
  rw [←height2_log]
  unfold anchorLowerLog
  push_cast
  have lo : (0.6931471803:ℝ) ≤ log 2 := Real.log_two_gt_d9.le
  exact (mul_le_mul_of_nonneg_left lo (by norm_num)).trans
    (mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num)))

/-- Near the short-axis edge the actual two-prime density persists
even for a deep long-axis box. -/
theorem actual_short_density {n slot : ℕ} {terminal : ℕ → ℤ} {x : Cell}
    (theta : Theta4) (height : 1230 ≤ height2 n) (near : slot < 42)
    (bin : (slot:ℝ) ≤ PositiveNarrowRay.shortLoss (height2 n) x.2)
    (bin' : PositiveNarrowRay.shortLoss (height2 n) x.2 < (slot:ℝ)+1)
    (large : 3 ≤ TentTailCount.cutoff n)
    (choices : ∀ q∈ScoreSievePhysicalAxes.ordinarySet (TentTailCount.reference n),∃ w>0,(terminal q,w)∈law q) :
    ((ShiftedTailTransport.tailRowsAt n 0.4444 terminal x).card:ℝ) ≤ (density slot:ℝ)*(2^x.2:ℕ) := by
  have L := reference_log height
  have hL : 1 ≤ logReference n :=
    (show (1:ℝ) ≤ (anchorLowerLog:ℝ) by norm_num [anchorLowerLog]).trans L
  let top := ⌈(0.55:ℝ)*height2 n⌉₊
  have tl : (0.55:ℝ)*height2 n ≤ top := Nat.le_ceil _
  have data := PositiveNarrowRay.actual_anchor (i:=top) theta height near bin bin'
    (by linarith only [tl,Nat.cast_nonneg (α:=ℝ) x.2])
  have jp : 0 < x.2 := by
    by_contra! z
    have j0 : x.2 = 0 := by omega
    have impossible := data.1
    rw [j0,pow_zero,Nat.cast_one] at impossible
    exact (not_lt_of_ge (one_le_exp_iff.mpr (by linarith only [hL]))) impossible
  have bound := OccupiedNarrowBandEnergy.short_density (k:=x) hL
    (by norm_num : (0.4444:ℝ)≤0.467) large jp choices data.1
  exact bound.trans (mul_le_mul_of_nonneg_right (short_density_cap near data.2.1) (by positivity))

/-- The genuine near-corner ordinary column norm consumes the checked
vector fee. The hypotheses are exactly the two coordinate losses. -/
theorem actual_mode_fee {n i j slot : ℕ} (theta : Theta4)
    (height : 1230 ≤ height2 n) (near : slot < 42)
    (bin : (slot:ℝ) ≤ PositiveNarrowRay.shortLoss (height2 n) j)
    (bin' : PositiveNarrowRay.shortLoss (height2 n) j < (slot:ℝ)+1)
    (longNear : (0.55:ℝ)*height2 n-j-i ≤ 16) :
    let I := anchorLongStart slot*logReference n
    sqrt 2*(sqrt (plainNorm n 0.4444 I j)+sqrt (markedNorm n 0.4444 I j)) ≤
      1.644*(energy slot:ℝ) := by
  intro I
  obtain ⟨_,mass,upper0,upper,_⟩ := PositiveNarrowRay.actual_anchor theta height near bin bin' longNear
  have L := reference_log height
  have L0 : 0 < logReference n :=
    (show (0:ℝ) < (anchorLowerLog:ℝ) by norm_num [anchorLowerLog]).trans_le L
  let x := plainNorm n 0.4444 I j/(0.896:ℝ)^2
  have plain := plain_norm_cap near L0 mass upper0 upper
  have px : x ≤ (plainEval slot:ℝ) := by
    unfold x
    apply (div_le_iff₀ (by norm_num : 0 < (0.896:ℝ)^2)).mpr
    simpa only [I,mul_comm (plainEval slot:ℝ)] using plain
  have py := marked_norm_cap near L mass upper0.le upper
  have price := (div_le_iff₀ (by norm_num : (0:ℝ)<1.644)).mp (price_cap near px py)
  have split : (0.896:ℝ)^2*x = plainNorm n 0.4444 I j := by unfold x; ring
  rw [←split,sqrt_mul (sq_nonneg (0.896:ℝ)),sqrt_sq (by norm_num : (0:ℝ)≤0.896)]
  exact price.trans_eq (mul_comm _ _)

#print axioms short_density_cap
#print axioms plain_norm_cap
#print axioms marked_norm_cap
#print axioms actual_short_density
#print axioms actual_mode_fee

end
end OppermannP2.PositiveNarrowOccupied
