import ShiftedTailTransport
import ShiftedIdentityTensor
import OccupiedWindowDensity
import Batteries.Tactic.OpenPrivate

/-! The actual identity divisor: sum the disjoint column energies before
paying the comparison masks, then average the resulting physical bound. -/
namespace OppermannP2.ShiftedIdentityGroup

open Finset Real TentTailCount ShiftedTailTransport ShiftedIdentityTensor
open LegendreP2.DyadicPrimeMass (Theta4)
open LegendreP2.FullScore (Cell)
open ScoreSievePhysicalAxes (ordinarySet)
open HeadTailAddresses (addressSize)
open HeadTailDisjointAudit (modeWeight)
open HeadTailBoxKernel (tailFee divided_axis_identity)
open ShiftedActualProjection (points index witnessedColumnsAt)
open ScoreSieveShiftedMass (triangularMean shiftWidth)
open PrefixCrossedMomentsAudit (dyad)
open EulerScoreLaw (law)
open TailHeight (height2 height2_log)
open private dyad_pos cast_axis from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit

noncomputable section

def contribution {includeEmpty : Bool} (n A B s : ℕ) (terminal : ℕ → ℤ) (k : Cell)
    (C : Cuts n includeEmpty) : ℝ := ∑ g : Bool×Bool, foldGroup n A B s terminal k C 1 g

def density (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) : ℝ :=
  ((tailRows n terminal k).card:ℝ)/dyad k.2

theorem density_nonneg (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) : 0 ≤ density n terminal k :=
  div_nonneg (Nat.cast_nonneg _) (dyad_pos _).le

theorem density_le (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) :
    density n terminal k ≤ ((OccupiedSupport.shortAxis n 0 terminal k.2).card:ℝ)/dyad k.2 :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card
    ((filter_subset ..).trans (ShiftedActualProjection.short_subset n terminal k)))) (dyad_pos _).le

theorem witnessed_long_factors_in_band_at {n c p : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {rows : Finset ℕ} {b : ℝ} (height : 1 ≤ logReference n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈law q)
    (top : exp ((31/250:ℝ)*logReference n) < ((2^k.2:ℕ):ℝ))
    (hc : c ∈ witnessedColumnsAt n b terminal k rows)
    (factor : p ∈ c.primeFactors ∩ ordinarySet (reference n)) :
    let d := (ScoreSieveDyadicBudget.gross-b)*logReference n
    let F := 3*d/2-log ((2^k.2:ℕ):ℝ)
    p ∈ HeadTailPairDensity.primeBand (d/2-F-EulerScoreLaw.delta) (d/2+F) := by
  obtain ⟨cell,observed,read⟩ := mem_image.mp hc
  obtain ⟨inside,location⟩ := mem_filter.mp (mem_filter.mp observed).1
  obtain ⟨a,origin,rfl⟩ := mem_image.mp inside
  have admit := ScoreSieveShiftedAssembly.admissible_at large (mem_filter.mp origin).1
  have decoded := ScoreSievePhysicalAxes.decode_encode admit (ScoreSievePhysicalAxes.ordinarySet_primes _)
  have ordinaryPart := congrArg (fun a : ScoreSievePhysicalAxes.MarkedAxes => a.2.2) decoded
  have middle : p ∈ a.2.2 := by
    change ((ScoreSievePhysicalAxes.encode a).2).primeFactors ∩ ordinarySet (reference n) = a.2.2 at ordinaryPart
    rwa [← ordinaryPart,read]
  have rowPos := (OccupiedBoxGeometry.source_geometry_at height bhi choices origin).2.1
  have shortIndex := congrArg Prod.snd location
  have low : ((2^k.2:ℕ):ℝ) ≤ (ScoreSievePhysicalAxes.product a.2.1:ℝ) := by
    exact_mod_cast ((Nat.log2_eq_iff rowPos.ne').mp shortIndex).1
  exact OccupiedWindowDensity.middle_above_cutoff_at height bhi choices origin top low middle

theorem witnessed_long_factors_in_band {n c p : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool} (height : 1 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈law q)
    (top : exp ((31/250:ℝ)*logReference n) < ((2^k.2:ℕ):ℝ))
    (hc : c ∈ witnessedTailCols n terminal k includeEmpty)
    (factor : p ∈ c.primeFactors ∩ ordinarySet (reference n)) :
    let d := OccupiedSupport.gap*logReference n
    let F := 3*d/2-log ((2^k.2:ℕ):ℝ)
    p ∈ HeadTailPairDensity.primeBand (d/2-F-EulerScoreLaw.delta) (d/2+F) :=
  witnessed_long_factors_in_band_at height (b:=OccupiedSupport.longFraction)
    (by norm_num [OccupiedSupport.longFraction]) large choices top (mem_inter.mp hc).2 factor

private theorem reciprocal_bound {n : ℕ} {terminal : ℕ → ℤ} {k : Cell} {includeEmpty : Bool}
    (large : 3 ≤ cutoff n) (longIndex : 0 < k.1) :
    (∑ m ∈ tailCols n terminal k includeEmpty,1/(m:ℝ)^2) ≤ 1/(4*((2^k.1:ℕ):ℝ)) := by
  obtain ⟨j,jEq⟩ := Nat.exists_eq_succ_of_ne_zero longIndex.ne'
  have ev : Even (2^k.1:ℕ) := by
    refine ⟨2^j,?_⟩
    rw [jEq,pow_succ]
    omega
  exact ScoreSieveOddReciprocalMomentExperiment.odd_square_reciprocal_sum _ (by positivity) ev
    (fun c hc => ⟨(mem_Ico.mp (long_box large hc)).1,(mem_Ico.mp (long_box large hc)).2,long_odd large c hc⟩)

private theorem box_degree {n : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 1 ≤ logReference n)
    (choices : ∀ p ∈ ordinarySet (reference n),∃ w > 0,(terminal p,w) ∈ law p)
    (hit : k ∈ OccupiedSupport.boxes n 0 terminal) :
    log ((2^k.1:ℕ):ℝ)+log ((2^k.2:ℕ):ℝ) ≤ (11/20:ℝ)*logReference n := by
  have geom := (OccupiedBoxGeometry.box_bounds height choices hit).2.2
  push_cast
  rw [log_pow,log_pow,←add_mul]
  have scaled := mul_le_mul_of_nonneg_right geom (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  rw [mul_assoc,height2_log n] at scaled
  simpa only [show (11/20:ℝ)=0.55 by norm_num] using scaled

/-- The unchanged grouped packet pays the sharper tensor price, with
the disjoint reciprocal energies combined before the comparison fee. -/
theorem identity_box {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell} {includeEmpty : Bool}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 968 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n),∃ w > 0,(terminal p,w) ∈ law p)
    (hit : k ∈ OccupiedSupport.boxes n 0 terminal) (longIndex : 0 < k.1) (C : Cuts n includeEmpty) :
    |contribution n A B s terminal k C| ≤
      1.644 * tailFee 1 (ScoreSieveWordMasks.comparisonCost (addressSize n)) *
        boxPrice (2^k.1) (2^k.2) (reference n) (halfRadius (B-A):ℝ) (density n terminal k) := by
  let M : ℕ := 2^k.1
  let N : ℕ := 2^k.2
  let r : ℝ := halfRadius (B-A)
  let X := reference n
  let rho := density n terminal k
  let J := tailFee 1 (ScoreSieveWordMasks.comparisonCost (addressSize n))
  let P := boxPrice M N X r rho
  let Eg (g : Bool×Bool) := ∑ m ∈ groupedCols n terminal k g includeEmpty,1/(m:ℝ)^2
  have mp : 0 < M := by dsimp [M]; positivity
  have np : 0 < N := by dsimp [N]; positivity
  have rp : 0 < r := by
    have rn : 0 < halfRadius (B-A) := by unfold halfRadius; omega
    exact Nat.cast_pos.mpr rn
  have xp : 0 < X := by dsimp [X]; positivity
  have rho0 : 0 ≤ rho := density_nonneg ..
  have P0 : 0 ≤ P := boxPrice_nonneg M N mp np xp rp rho0
  have J0 : 0 ≤ J := by
    have comparison0 := (ShiftedAddresses.padding height).nonneg
    unfold J tailFee
    split <;> positivity
  have shortDensity : ((tailRows n terminal k).card:ℝ) ≤ rho*N := by
    change _ ≤ (_/dyad k.2)*((2^k.2:ℕ):ℝ)
    rw [cast_axis,div_mul_cancel₀ _ (dyad_pos _).ne']
  have longSub (g : Bool×Bool) : groupedCols n terminal k g includeEmpty ⊆ tailCols n terminal k includeEmpty :=
    fun _ h => (mem_filter.mp h).1
  have estimates (g : Bool×Bool) :
      |foldGroup n A B s terminal k C 1 g| ≤ modeWeight g.1 * (J*energyPrice M N X r rho (Eg g)) := by
    have raw := tensor_energy (M:=M) (N:=N) hn ha hab hb wide (le_trans (by norm_num) height) mp np
      (groupedCols n terminal k g includeEmpty) (tailRows n terminal k)
      ((longSub g).trans (long_box large)) (short_box large)
      (fun m hm => long_odd large m (longSub g hm)) (short_odd large)
      (box_degree (le_trans (by norm_num) height) choices hit) (le_refl (Eg g)) shortDensity rho0
    have Eg0 : 0 ≤ Eg g := sum_nonneg (fun _ _ => by positivity)
    have price0 : 0 ≤ energyPrice M N X r rho (Eg g) := by
      rw [energy_eq_box M N X r rho (Eg g) mp Eg0]
      exact mul_nonneg (sqrt_nonneg _) P0
    exact group_bound (s:=s) theta height large (by decide : 0 < (1:ℕ)) choices C g price0
      (by simpa only [one_mul] using raw)
  have combined := HeadTailDisjointAudit.grouped_reciprocal_norm
    (tailCols n terminal k includeEmpty) (fun g => groupedCols n terminal k g includeEmpty)
    (label n) (scale:=4*(M:ℝ)) (by positivity)
    (fun _ _ hx => mem_filter.mp hx)
  have energy := reciprocal_bound (terminal:=terminal) (includeEmpty:=includeEmpty) large longIndex
  have escale : (4*(M:ℝ))*(∑ m ∈ tailCols n terminal k includeEmpty,1/(m:ℝ)^2) ≤ 1 := by
    have out := mul_le_mul_of_nonneg_left energy (by positivity : 0 ≤ 4*(M:ℝ))
    rw [mul_one_div_cancel (by positivity : 4*(M:ℝ)≠0)] at out
    exact out
  have groupCap : (∑ g : Bool×Bool, modeWeight g.1*sqrt (4*(M:ℝ)*Eg g)) ≤ 1.644 := by
    refine combined.trans ?_
    simpa only [sqrt_one,mul_one] using mul_le_mul_of_nonneg_left (sqrt_le_sqrt escale) (by norm_num : (0:ℝ)≤1.644)
  calc
    _ ≤ ∑ g : Bool×Bool,|foldGroup n A B s terminal k C 1 g| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ g : Bool×Bool,modeWeight g.1*(J*energyPrice M N X r rho (Eg g)) :=
      sum_le_sum (fun g _ => estimates g)
    _ = J*P*∑ g : Bool×Bool,modeWeight g.1*sqrt (4*(M:ℝ)*Eg g) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro g _
      rw [energy_eq_box M N X r rho (Eg g) mp (sum_nonneg (fun _ _ => by positivity))]
      unfold P
      ring
    _ ≤ (J*P)*1.644 := mul_le_mul_of_nonneg_left groupCap (mul_nonneg J0 P0)
    _ = _ := by dsimp [J,P,M,N,r,X,rho]; ring

#print axioms identity_box
#print axioms witnessed_long_factors_in_band
#print axioms witnessed_long_factors_in_band_at

end
end OppermannP2.ShiftedIdentityGroup
