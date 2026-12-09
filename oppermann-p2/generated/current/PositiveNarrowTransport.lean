import PositiveNarrowOccupied
import PositiveNarrowPrice
import ActualBoxUniversalNorm
import Batteries.Tactic.OpenPrivate

namespace OppermannP2.PositiveNarrowTransport

open Finset Real LegendreP2.Comparison
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open TentTailCount (reference logReference cutoff)
open TailHeight (height2 height2_log)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSieveWordMasks (comparisonCost)
open HeadTailBoxKernel (tailFee)
open HeadTailDisjointAudit (modeWeight)
open ShiftedTailTransport
open ActualMarkedIdentityBox (guardedEnergy witnessedGroup)
open ShiftedIdentityTensor (weightedEnergyPrice positivePrice)
open PrefixCrossedMomentsAudit (dyad)
open private short_read_at long_read_at positiveWeight from ShiftedTailTransport
open private mark_norm from ActualBoxUniversalNorm

noncomputable section

def groupEnergy (n : ℕ) (terminal : ℕ → ℤ) (x : Cell) (g : Bool×Bool) : ℝ :=
  guardedEnergy n 0.4444 (witnessedGroup n 0.4444 terminal x false g)

def actualNorm (n : ℕ) (terminal : ℕ → ℤ) (x : Cell) : ℝ :=
  ∑ g : Bool×Bool,sqrt (4*((2^x.1:ℕ):ℝ)*groupEnergy n terminal x g)

theorem groupEnergy_nonneg (n : ℕ) (terminal : ℕ → ℤ) (x : Cell) (g : Bool×Bool) :
    0 ≤ groupEnergy n terminal x g := by unfold groupEnergy guardedEnergy; positivity

theorem actualNorm_nonneg (n : ℕ) (terminal : ℕ → ℤ) (x : Cell) :
    0 ≤ actualNorm n terminal x := sum_nonneg fun _ _ => sqrt_nonneg _

/-- The actual norm of the guarded column coefficients satisfies
the same unconditional envelope as the unweighted tensor. -/
theorem actualNorm_universal {n : ℕ} {terminal : ℕ → ℤ} {x : Cell}
    (height : 846 ≤ logReference n) (large : 3 ≤ cutoff n) (li : 0 < x.1) :
    actualNorm n terminal x ≤ 1.644 := by
  let M : ℕ := 2^x.1
  let C := witnessedTailColsAt n 0.4444 terminal x false
  let I := witnessedGroup n 0.4444 terminal x false
  let E (g : Bool×Bool) := ∑ m∈I g,1/(m:ℝ)^2
  have mp : 0 < M := by unfold M; positivity
  have eve : Even M := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero li.ne'
    exact ⟨2^k,by unfold M; rw [hk,pow_succ]; ring⟩
  have energy := ScoreSieveOddReciprocalMomentExperiment.odd_square_reciprocal_sum C mp eve
    (fun m hm => by
      have z := long_read_at large (mem_inter.mp hm).1
      exact ⟨(mem_Ico.mp z.2.2.1).1,(mem_Ico.mp z.2.2.1).2,z.2.2.2.1⟩)
  have scaled : 4*(M:ℝ)*(∑ m∈C,1/(m:ℝ)^2) ≤ 1 := by
    have a := mul_le_mul_of_nonneg_left energy (by positivity : 0 ≤ 4*(M:ℝ))
    rwa [mul_one_div_cancel (by positivity : 4*(M:ℝ) ≠ 0)] at a
  have norm := HeadTailDisjointAudit.grouped_reciprocal_norm C I (label n) (scale:=4*(M:ℝ))
    (by positivity) (fun g m hm => mem_filter.mp hm)
  have h (g : Bool×Bool) : groupEnergy n terminal x g ≤ (modeWeight g.1)^2*E g := by
    unfold groupEnergy guardedEnergy E
    rw [mul_sum]
    apply sum_le_sum
    intro m hm
    have z := mark_norm height large (mem_inter.mp (mem_filter.mp hm).1).1
    rw [(mem_filter.mp hm).2] at z
    rw [norm_div,Complex.norm_natCast]
    exact (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right z (Nat.cast_nonneg _)) 2).trans_eq (by ring)
  calc
    actualNorm n terminal x ≤ ∑ g : Bool×Bool,modeWeight g.1*sqrt (4*(M:ℝ)*E g) := by
      unfold actualNorm
      apply sum_le_sum
      intro g _
      have step := sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h g) (by positivity : 0 ≤ 4*(M:ℝ)))
      change _ ≤ _ at step
      refine step.trans_eq ?_
      rw [show 4*(M:ℝ)*((modeWeight g.1)^2*E g) =
        (modeWeight g.1)^2*(4*(M:ℝ)*E g) by ring,
        sqrt_mul (sq_nonneg _),sqrt_sq (positiveWeight g.1).le]
    _ ≤ 1.644*sqrt (4*(M:ℝ)*(∑ m∈C,1/(m:ℝ)^2)) := norm
    _ ≤ _ := by
      simpa only [sqrt_one,mul_one] using
        mul_le_mul_of_nonneg_left (sqrt_le_sqrt scaled) (by norm_num : (0:ℝ)≤1.644)

theorem actualNorm_near {n : ℕ} {terminal : ℕ → ℤ} {x : Cell} {slot : ℕ}
    (theta : Theta4) (height : 1230 ≤ height2 n) (near : slot < 42)
    (bin : (slot:ℝ) ≤ PositiveNarrowRay.shortLoss (height2 n) x.2)
    (bin' : PositiveNarrowRay.shortLoss (height2 n) x.2 < (slot:ℝ)+1)
    (longNear : (0.55:ℝ)*height2 n-x.2-x.1 ≤ 16) (large : 3 ≤ cutoff n)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈law q) :
    actualNorm n terminal x ≤ 1.644*(PositiveNarrowVector.energy slot:ℝ) := by
  let M : ℝ := ((2^x.1:ℕ):ℝ)
  let I := PositiveNarrowRay.anchorLongStart slot*logReference n
  let E (mode : Bool) := guardedEnergy n 0.4444 (OccupiedNarrowBandEnergy.modeColumns n 0.4444 terminal x mode)
  obtain ⟨top,_,tp,_,low⟩ := PositiveNarrowRay.actual_anchor theta height near bin bin' longNear
  have L := PositiveNarrowOccupied.reference_log height
  have hL : 1 ≤ logReference n :=
    (show (1:ℝ)≤(PositiveNarrowVector.anchorLowerLog:ℝ) by norm_num [PositiveNarrowVector.anchorLowerLog]).trans L
  have cut : 100 ≤ (31/250:ℝ)*logReference n := by
    have r := mul_le_mul_of_nonneg_left L (by norm_num : (0:ℝ)≤31/250)
    norm_num [PositiveNarrowVector.anchorLowerLog] at r
    linarith
  have pair := OccupiedNarrowBandEnergy.mode_bounds theta hL cut
    (by norm_num : (0.4444:ℝ)≤0.467) large choices top low tp
  have parity := ActualMarkedIdentityBox.parity_group_norm
    (fun g => 4*M*groupEnergy n terminal x g) (fun g => mul_nonneg (by positivity) (groupEnergy_nonneg n terminal x g))
  have exactPair (mode : Bool) :
      4*M*groupEnergy n terminal x (mode,false)+4*M*groupEnergy n terminal x (mode,true) = 4*M*E mode := by
    rw [←mul_add]
    unfold groupEnergy E OccupiedNarrowBandEnergy.modeColumns
    rw [ActualMarkedIdentityBox.witnessed_mode_energy]
  rw [exactPair false,exactPair true] at parity
  exact parity.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (sqrt_le_sqrt pair.1) (sqrt_le_sqrt pair.2)) (sqrt_nonneg _)).trans
      (PositiveNarrowOccupied.actual_mode_fee theta height near bin bin' longNear))

def rho (n : ℕ) (terminal : ℕ → ℤ) (x : Cell) : ℝ :=
  ((tailRowsAt n 0.4444 terminal x).card:ℝ)/((2^x.2:ℕ):ℝ)

theorem rho_nonneg (n : ℕ) (terminal : ℕ → ℤ) (x : Cell) :
    0 ≤ rho n terminal x := by unfold rho; positivity

theorem rho_read (n : ℕ) (terminal : ℕ → ℤ) (x : Cell) :
    ((tailRowsAt n 0.4444 terminal x).card:ℝ) = rho n terminal x*((2^x.2:ℕ):ℝ) := by
  unfold rho
  exact (div_mul_cancel₀ _ (by positivity)).symm

theorem rho_le_one {n : ℕ} {terminal : ℕ → ℤ} {x : Cell} (large : 3 ≤ cutoff n) :
    rho n terminal x ≤ 1 := by
  unfold rho
  apply (div_le_one (by positivity)).mpr
  have bound := card_le_card (show tailRowsAt n 0.4444 terminal x ⊆ Ico (2^x.2) (2*2^x.2)
    from fun d hd => (short_read_at large hd).2.1)
  rw [Nat.card_Ico,show 2*2^x.2-2^x.2 = (2:ℕ)^x.2 by omega] at bound
  exact_mod_cast bound

def effectiveWeight (n : ℕ) (terminal : ℕ → ℤ) (x : Cell) : ℝ :=
  rho n terminal x*(actualNorm n terminal x/1.644)

theorem effectiveWeight_nonneg (n : ℕ) (terminal : ℕ → ℤ) (x : Cell) :
    0 ≤ effectiveWeight n terminal x := mul_nonneg (rho_nonneg n terminal x)
      (div_nonneg (actualNorm_nonneg n terminal x) (by norm_num))

theorem effectiveWeight_cap {n : ℕ} {terminal : ℕ → ℤ} {x : Cell}
    (theta : Theta4) (height : 1230 ≤ height2 n) (large : 3 ≤ cutoff n) (li : 0 < x.1)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈law q)
    (valid : (x.2:ℝ) ≤ 0.1584*height2 n ∧ (x.1:ℝ)+x.2 ≤ 0.55*height2 n) :
    let k := ⌊0.1584*height2 n-(x.2:ℝ)⌋₊
    effectiveWeight n terminal x ≤ if k<42 then (PositiveNarrowVector.density k:ℝ)*
      (if ⌊0.55*height2 n-(x.2:ℝ)-(x.1:ℝ)⌋₊ < 16 then (PositiveNarrowVector.energy k:ℝ) else 1) else 1 := by
  intro k
  have L := PositiveNarrowOccupied.reference_log height
  have hL : 846 ≤ logReference n :=
    (show (846:ℝ)≤(PositiveNarrowVector.anchorLowerLog:ℝ) by norm_num [PositiveNarrowVector.anchorLowerLog]).trans L
  have fallback : actualNorm n terminal x/1.644 ≤ 1 :=
    (div_le_one (by norm_num : (0:ℝ)<1.644)).mpr (actualNorm_universal hL large li)
  unfold effectiveWeight
  by_cases near : k<42
  · rw [ite_eq_left near]
    have bin : (k:ℝ) ≤ PositiveNarrowRay.shortLoss (height2 n) x.2 :=
      Nat.floor_le (sub_nonneg.mpr valid.1)
    have bin' : PositiveNarrowRay.shortLoss (height2 n) x.2 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have d := PositiveNarrowOccupied.actual_short_density theta height near bin bin' large choices
    have density : rho n terminal x ≤ (PositiveNarrowVector.density k:ℝ) :=
      (div_le_iff₀ (by positivity)).mpr d
    split
    · rename_i close
      have r := Nat.lt_floor_add_one (0.55*height2 n-(x.2:ℝ)-(x.1:ℝ))
      have e : ((⌊0.55*height2 n-(x.2:ℝ)-(x.1:ℝ)⌋₊:ℕ):ℝ)+1 ≤ 16 := by exact_mod_cast close
      have norm := actualNorm_near theta height near bin bin' (r.le.trans e) large choices
      have val : actualNorm n terminal x/1.644 ≤ (PositiveNarrowVector.energy k:ℝ) :=
        (div_le_iff₀ (by norm_num : (0:ℝ)<1.644)).mpr (by simpa only [mul_comm] using norm)
      exact mul_le_mul density val (div_nonneg (actualNorm_nonneg n terminal x) (by norm_num))
        (PositiveNarrowVector.density_nonneg k)
    · exact mul_le_mul density fallback (div_nonneg (actualNorm_nonneg n terminal x) (by norm_num))
        (PositiveNarrowVector.density_nonneg k)
  · rw [ite_eq_right near]
    simpa only [one_mul] using mul_le_mul (rho_le_one large) fallback
      (div_nonneg (actualNorm_nonneg n terminal x) (by norm_num)) zero_le_one

set_option maxHeartbeats 500000 in
theorem signed_box {n A B s : ℕ} {terminal : ℕ → ℤ} {x : Cell}
    (theta : Theta4) (height : 846 ≤ logReference n) (large : 3 ≤ cutoff n)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (wide : 2 ≤ B-A) (li : 0 < x.1) (si : 4 ≤ x.2)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈law q)
    (degree : log ((2^x.1:ℕ):ℝ)+log ((2^x.2:ℕ):ℝ) ≤ (11/20:ℝ)*logReference n)
    (C : Cuts n false) :
    let rows := tailRowsAt n 0.4444 terminal x
    let cols := witnessedTailColsAt n 0.4444 terminal x false
    let W := weightedEnergyPrice (2^(x.1-1)) (2^x.2) (reference n) (halfRadius (B-A):ℝ)
      (rho n terminal x) (1/(4*((2^x.1:ℕ):ℝ)))
    |foldGroupOn n A B s 0.4444 terminal C 1 rows cols| ≤
      tailFee 1 (comparisonCost (comparisonAddressSize n))*W*actualNorm n terminal x := by
  intro rows cols W
  let J := tailFee 1 (comparisonCost (comparisonAddressSize n))
  let M : ℝ := ((2^x.1:ℕ):ℝ)
  let P := (2^(x.1-1):ℕ)
  let N := (2^x.2:ℕ)
  let r := (halfRadius (B-A):ℝ)
  let I := witnessedGroup n 0.4444 terminal x false
  let E := groupEnergy n terminal x
  let S (g : Bool×Bool) := foldGroupOn n A B s 0.4444 terminal C 1 rows (I g)
  have each (g : Bool×Bool) : |S g| ≤ J*weightedEnergyPrice P N (reference n) r (rho n terminal x) (E g) :=
    ActualMarkedIdentityBox.box_bound theta height large hn ha hab hb wide li si choices degree le_rfl
      (rho_read n terminal x).le (rho_nonneg n terminal x) C g (fun _ h => h)
      ((filter_subset _ _).trans inter_subset_left) (fun _ h => (mem_filter.mp h).2)
  have scale (g : Bool×Bool) :
      weightedEnergyPrice P N (reference n) r (rho n terminal x) (E g) = sqrt (4*M*E g)*W := by
    have factor : 4*M*E g*(1/(4*M))=E g := by field_simp [show M≠0 by unfold M; positivity]
    have C0 : 0 ≤ 4*M*E g := mul_nonneg (by unfold M; positivity) (groupEnergy_nonneg n terminal x g)
    simpa only [factor] using (WeightedOddEnergyTensor.price_scale P N (reference n) r
      (rho n terminal x) (1/(4*M)) (c:=4*M*E g) C0)
  change |foldGroupOn n A B s 0.4444 terminal C 1 rows cols| ≤ J*W*actualNorm n terminal x
  rw [ActualMarkedIdentityBox.witnessed_group_sum C (by decide : 0<(1:ℕ))]
  calc
    _ ≤ ∑ g : Bool×Bool,|S g| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ g : Bool×Bool,J*weightedEnergyPrice P N (reference n) r (rho n terminal x) (E g) :=
      sum_le_sum fun g _ => each g
    _ = _ := by
      unfold actualNorm
      rw [mul_sum]
      exact sum_congr rfl fun g _ => by rw [scale]; ring

def oddDiagonal (P N : ℕ) (r : ℝ) : ℝ :=
  let M := 2*P
  let Q := (M:ℝ)*N/r
  6.27*WeightedOddBlock.diagonalBase P N (1/(4*(M:ℝ)))*WeightedOddTent.cutoffRoot N (1+5*Q)*
    Q^(1/2:ℝ)*min 1 (((11/5:ℝ)*Q)^(3/2:ℝ))

def inversePart (P N : ℕ) (X r d : ℝ) : ℝ :=
  let M := 2*P
  let Q := (M:ℝ)*N/r
  let E := 1/(4*(M:ℝ))
  6.27*sqrt 2*ImprovedFrequencyBlockPowers.inverseBase M N (X/2) E d*Q^(1/2:ℝ) +
    15.2*ImprovedFrequencyBlockPowers.threeQuartersPrice M N (X/2) E d*Q^(3/4:ℝ)

def remainderPrice (P N : ℕ) (X r d : ℝ) : ℝ :=
  r/2*(oddDiagonal P N r+inversePart P N X r d)

theorem tensor_split (P N : ℕ) (X r d : ℝ) :
    weightedEnergyPrice P N X r d (1/(4*((2*P:ℕ):ℝ))) =
      remainderPrice P N X r d+r*positivePrice (2*P) N X r d := by
  unfold weightedEnergyPrice remainderPrice oddDiagonal inversePart positivePrice
  dsimp only
  ring

theorem weighted_positive_eq (n : ℕ) (terminal : ℕ → ℤ) (x : Cell) (X r J : ℝ) :
    J*(r*positivePrice (2^x.1) (2^x.2) X r (rho n terminal x))*actualNorm n terminal x =
      (1.644*J)*r*positivePrice (2^x.1) (2^x.2) X r (effectiveWeight n terminal x) := by
  unfold positivePrice ScoreSieveFrequencyBoxExperiment.positive effectiveWeight
  ring

private theorem power_axis (i : ℕ) (ip : 0 < i) : 2*2^(i-1) = (2:ℕ)^i := by
  rw [mul_comm,←pow_succ,show i-1+1=i by omega]

set_option maxHeartbeats 800000 in
/-- Price the actual signed zero-shift sum, with the positive part paid
uniformly on the full ray and the other two tensor parts left explicit. -/
theorem signed_sum {n A B s t : ℕ} {terminal : ℕ → ℤ} {V : ℝ}
    (theta : Theta4) (height : 1230 ≤ height2 n) (large : 3 ≤ cutoff n)
    (xp : 0 < reference n)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈law q)
    (radius : (0.4949:ℝ)*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (volume : 0.56 ≤ V*((31/250:ℝ)*logReference n))
    (T : Finset Cell) (covered : T ⊆ OccupiedSupport.boxesAt n t 0.4444 terminal)
    (li : ∀ x∈T,0 < x.1) (si : ∀ x∈T,4 ≤ x.2) (C : Cell → Cuts n false) :
    let r := (halfRadius (B-A):ℝ)
    let J := tailFee 1 (comparisonCost (comparisonAddressSize n))
    |∑ x∈T,foldGroupOn n A B s 0.4444 terminal (C x) 1 (tailRowsAt n 0.4444 terminal x)
        (witnessedTailColsAt n 0.4444 terminal x false)| ≤
      J*(∑ x∈T, remainderPrice (2^(x.1-1)) (2^x.2) (reference n) r (rho n terminal x)*
        actualNorm n terminal x)+0.001825*(r*V) := by
  intro r J
  let h := height2 n
  let xref := reference n
  let z (x : Cell) := foldGroupOn n A B s 0.4444 terminal (C x) 1 (tailRowsAt n 0.4444 terminal x)
    (witnessedTailColsAt n 0.4444 terminal x false)
  let rest (x : Cell) := remainderPrice (2^(x.1-1)) (2^x.2) xref r (rho n terminal x)*
    actualNorm n terminal x
  let p (x : Cell) := positivePrice (2^x.1) (2^x.2) xref r (effectiveWeight n terminal x)
  have L := PositiveNarrowOccupied.reference_log height
  have hL : 846 ≤ logReference n :=
    (show (846:ℝ)≤(PositiveNarrowVector.anchorLowerLog:ℝ) by norm_num [PositiveNarrowVector.anchorLowerLog]).trans L
  have valid (x : Cell) (hx : x∈T) : (x.2:ℝ)≤0.1584*h ∧ (x.1:ℝ)+x.2≤0.55*h := by
    have geom := OccupiedBoxGeometry.box_bounds_at (by linarith only [hL] : 1 ≤ logReference n)
      (by norm_num : (0.4444:ℝ)≤0.467) choices (covered hx)
    simpa only [h,show (3*(0.55-0.4444)/2:ℝ)=0.1584 by norm_num] using geom.2
  have axis (j : ℕ) : log ((2^j:ℕ):ℝ)=(j:ℝ)*log 2 := by
    push_cast
    exact log_pow _ _
  have deg (x : Cell) (hx : x∈T) :
      log ((2^x.1:ℕ):ℝ)+log ((2^x.2:ℕ):ℝ) ≤ (11/20:ℝ)*logReference n := by
    rw [axis,axis,←add_mul,←height2_log,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num))
    simpa only [h,show (11/20:ℝ)=0.55 by norm_num] using (valid x hx).2
  have each (x : Cell) (hx : x∈T) : |z x| ≤ J*rest x+(1.644*J)*r*p x := by
    have raw := signed_box (s:=s) theta hL large hn ha hab hb wide (li x hx) (si x hx) choices (deg x hx) (C x)
    dsimp only at raw
    apply raw.trans_eq
    have bound := tensor_split (2^(x.1-1)) (2^x.2) xref r (rho n terminal x)
    rw [power_axis x.1 (li x hx)] at bound
    change J*weightedEnergyPrice (2^(x.1-1)) (2^x.2) xref r (rho n terminal x)
      (1/(4*((2^x.1:ℕ):ℝ)))*actualNorm n terminal x = _
    rw [bound]
    have q := weighted_positive_eq n terminal x xref r J
    change _ = J*rest x+(1.644*J)*r*p x
    rw [←show J*(r*positivePrice (2^x.1) (2^x.2) xref r (rho n terminal x))*actualNorm n terminal x =
        (1.644*J)*r*p x from q]
    unfold rest
    ring
  have X : xref=dyad h := by
    unfold dyad
    rw [rpow_def_of_pos (by norm_num),mul_comm,height2_log,exp_log xp]
  have fee : 1.644*J=PositiveNarrowPrice.fee h := by
    unfold J PositiveNarrowPrice.fee PositiveNarrowPrice.paddedJ comparisonAddressSize HeadTailAddresses.addressSize
    rw [height2_log]
  have paid := PositiveNarrowPrice.summed_price height radius (by simpa only [height2_log] using volume)
    T (effectiveWeight n terminal) (fun x _ => effectiveWeight_nonneg n terminal x) valid
    (fun x hx => effectiveWeight_cap theta height large (li x hx) choices (valid x hx))
  change |∑ x∈T,z x| ≤ J*(∑ x∈T,rest x)+0.001825*(r*V)
  calc
    _ ≤ ∑ x∈T,|z x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x∈T,(J*rest x+(1.644*J)*r*p x) := sum_le_sum each
    _ = J*(∑ x∈T,rest x)+(1.644*J)*r*(∑ x∈T,p x) := by rw [sum_add_distrib,←mul_sum,←mul_sum]
    _ ≤ _ := add_le_add le_rfl (by simpa only [fee,p,X] using paid)

#print axioms actualNorm_universal
#print axioms actualNorm_near
#print axioms effectiveWeight_cap
#print axioms signed_box
#print axioms signed_sum

end
end OppermannP2.PositiveNarrowTransport
