import TiedFoldOddEnergy800

/-! The actual witnessed quotient payment retains its true long-axis norm. -/

namespace OppermannP2.TiedFoldPrice800

open Finset Real
open TentTailCount (logReference reference cutoff)
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open ScoreSieveCoprime (eligible dividedAxis mem_dividedAxis quotientBase quotientBase_pos)
open ScoreSieveShiftedMass (triangularMean shiftWidth mean_const mean_mono)
open ScoreSieveWordMasks (comparisonCost)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSievePhysicalPackets (mark)
open ScoreSievePhysical (markedPrimes mem_markedPrimes markWeight markWeight_bounds)
open EulerScoreLaw (law)
open HeadTailDisjointAudit (modeWeight)
open HeadTailPhysicalCuts (columnMode)
open HeadTailBoxKernel (tailFee)
open ShiftedTailTransport
open ShiftedFoldTensor (quotientPrice quotient_discrepancy quotientPrice_nonneg quotient_energy)
open ShiftedFoldPaid (reciprocalEnergy foldedFee)
open ShiftedWitnessedFoldMoments
open OccupiedSupport (boxesAt)
open PrefixCrossedMomentsAudit (dyad)
open TailHeight (height2 height2_log)
open private short_read_at long_read_at group_bound_factored longSign positiveWeight from ShiftedTailTransport
open ShiftedWitnessedFoldPaid (group_price_at degree_at)
open private J_nonneg tailFee_nonneg from ShiftedWitnessedFoldPaid
open scoped Classical

noncomputable section

/-- Price one signed, geometrically live nonidentity quotient after any
restriction of the witnessed columns. -/
theorem witnessed_fold_price_of_norm_at {n A B s e : ℕ} {terminal : ℕ → ℤ} {k : Cell} {includeEmpty : Bool}
    {T : Finset ℕ} {b : ℝ}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 124 ≤ logReference n) (large : 3 ≤ cutoff n) (splitUpper : b ≤ 0.467)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (hit : k∈boxesAt n 0 b terminal)
    (he : e∈divisorsAt n b terminal k includeEmpty) (C : Cuts n includeEmpty)
    (witnessed : T ⊆ witnessedTailColsAt n b terminal k includeEmpty)
    {η : ℝ} (η0 : 0 ≤ η)
    (norm : sqrt (reciprocalEnergy (dividedAxis T e)) ≤ η*sqrt (1/quotientBase (2^k.1) e)) :
    |(ArithmeticFunction.moebius e:ℝ)*
      foldGroupOn n A B s b terminal C e (tailRowsAt n b terminal k) T| ≤
      η*foldedFee (comparisonCost (comparisonAddressSize n))*
        quotientPrice n A B e (2^k.1) (2^k.2) (1/quotientBase (2^k.1) e) (densityAt n b terminal e k) := by
  let R := tailRowsAt n b terminal k
  let Tgroup (g : Bool×Bool) := T.filter (fun c => label n c = g)
  let Egroup (g : Bool×Bool) := reciprocalEnergy (dividedAxis (Tgroup g) e)
  let J := comparisonCost (comparisonAddressSize n)
  let M : ℕ := 2^k.1
  let N : ℕ := 2^k.2
  let rho := densityAt n b terminal e k
  let price := quotientPrice n A B e M N 1 rho
  let group (g : Bool×Bool) := foldGroupOn n A B s b terminal C e R (Tgroup g)
  have eBig := (divisor_wheel_at he).1
  have ep : 0 < e := by omega
  have hne : e ≠ 1 := by omega
  have Mp : 0 < M := by dsimp [M]; positivity
  have Np : 0 < N := by dsimp [N]; positivity
  have rho0 : 0 ≤ rho := density_nonneg_at n b terminal e k
  have p0 : 0 ≤ price := quotientPrice_nonneg n A B e M N 1 rho rho0
  have J0 : 0 ≤ tailFee e J := tailFee_nonneg hne
  have energy_nneg (I : Finset ℕ) : 0 ≤ reciprocalEnergy I :=
    sum_nonneg (fun _ _ => by positivity)
  have qpos : (0:ℝ) < quotientBase N e := Nat.cast_pos.mpr (quotientBase_pos Np ep)
  have densityEq : ((dividedAxis R e).card:ℝ) = rho*quotientBase N e := by
    simp only [rho,densityAt,R,N,div_mul_cancel₀ _ qpos.ne']
  have shortBox : R⊆Ico N (2*N) := fun _ hm => (short_read_at large hm).2.1
  have longBox : T⊆Ico M (2*M) := fun _ hc => (witnessed_long_read_at large (witnessed hc)).1
  have estimate (g : Bool×Bool) :
      |group g| ≤ modeWeight g.1*(tailFee e J*quotientPrice n A B e M N (Egroup g) rho) := by
    have raw := quotient_discrepancy (e:=e) (M:=M) (N:=N) hn ha hab hb wide
      (le_trans (by norm_num) height) ep Mp Np (Tgroup g) R ((filter_subset _ _).trans longBox)
      shortBox (fun _ hc => (witnessed_long_read_at large (witnessed (mem_filter.mp hc).1)).2)
      (fun _ hm => (short_read_at large hm).2.2.1)
      (degree_at (le_trans (by norm_num) height) splitUpper choices hit) (le_refl (Egroup g)) densityEq.le rho0
    exact group_price_at theta height large ep choices C g
      (fun _ hc => (mem_inter.mp (witnessed (mem_filter.mp hc).1)).1) (fun _ hc => (mem_filter.mp hc).2)
      (quotientPrice_nonneg n A B e M N _ rho rho0) raw
  have combined : (∑ g : Bool×Bool,modeWeight g.1*sqrt (Egroup g)) ≤
      1.644*(η*sqrt (1/quotientBase M e)) := by
    have bound := HeadTailDisjointAudit.grouped_reciprocal_norm (dividedAxis T e)
      (fun g => dividedAxis (Tgroup g) e) (fun z => label n (e*z)) (scale:=1) zero_le_one
      (fun g z hz => by
        obtain ⟨col,same⟩ := mem_filter.mp ((mem_dividedAxis ep).mp hz)
        exact ⟨(mem_dividedAxis ep).mpr col,same⟩)
    exact (by simpa only [Egroup,reciprocalEnergy,one_mul] using bound : _ ≤
      1.644*sqrt (reciprocalEnergy (dividedAxis T e))).trans
      (mul_le_mul_of_nonneg_left (show _ ≤ _ from norm) (by norm_num))
  have modes : foldGroupOn n A B s b terminal C e R T = ∑ g : Bool×Bool,group g := by
    simp only [foldGroupOn,group]
    rw [sum_comm (s := (univ : Finset (Bool×Bool))) (t := dividedAxis R e)]
    apply sum_congr rfl
    intro a _
    have parts (g : Bool×Bool) : dividedAxis (Tgroup g) e =
        (dividedAxis T e).filter (fun z => label n (e*z)=g) := by
      ext z
      simp only [Tgroup,mem_dividedAxis ep,mem_filter]
    simp_rw [parts]
    exact (sum_fiberwise_of_maps_to (fun b _ => mem_univ (label n (e*b)))
      (fun z => payoffAt n A B s b terminal C (e*a) (e*z))).symm
  have moebius : |(ArithmeticFunction.moebius e:ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=e)
  rw [abs_mul,modes]
  refine (mul_le_of_le_one_left (abs_nonneg _) moebius).trans ?_
  calc
    _ ≤ ∑ g : Bool×Bool,|group g| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ g : Bool×Bool,modeWeight g.1*(tailFee e J*quotientPrice n A B e M N (Egroup g) rho) :=
      sum_le_sum fun g _ => estimate g
    _ = (tailFee e J*price)*∑ g : Bool×Bool,modeWeight g.1*sqrt (Egroup g) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro g _
      rw [quotient_energy n A B e M N rho (energy_nneg _)]
      dsimp only [price]
      ring
    _ ≤ (tailFee e J*price)*(1.644*(η*sqrt (1/quotientBase M e))) :=
      mul_le_mul_of_nonneg_left combined (mul_nonneg J0 p0)
    _ = (η*(1.644*tailFee e J))*quotientPrice n A B e M N (1/quotientBase M e) rho := by
      rw [quotient_energy n A B e M N rho (by positivity)]
      dsimp only [price]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ShiftedFoldAggregate.nonidentity_fee e hne (J_nonneg n)) η0)
      (quotientPrice_nonneg n A B e M N _ rho rho0)


theorem witnessed_fold_price_of_norm {n A B s e : ℕ} {terminal : ℕ → ℤ} {k : Cell} {includeEmpty : Bool}
    {T : Finset ℕ}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 124 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (hit : k∈boxesAt n 0 boundary terminal)
    (he : e∈divisors n terminal k includeEmpty) (C : Cuts n includeEmpty)
    (witnessed : T ⊆ witnessedTailColsAt n boundary terminal k includeEmpty)
    {η : ℝ} (η0 : 0 ≤ η)
    (norm : sqrt (reciprocalEnergy (dividedAxis T e)) ≤ η*sqrt (1/quotientBase (2^k.1) e)) :
    |(ArithmeticFunction.moebius e:ℝ)*
      foldGroupOn n A B s boundary terminal C e (tailRowsAt n boundary terminal k) T| ≤
      η*foldedFee (comparisonCost (comparisonAddressSize n))*
        quotientPrice n A B e (2^k.1) (2^k.2) (1/quotientBase (2^k.1) e) (density n terminal e k) :=
  witnessed_fold_price_of_norm_at theta hn ha hab hb wide height large
    (by norm_num [boundary]) choices hit he C witnessed η0 norm

theorem witnessed_fold_price_of_gap {n A B s e : ℕ} {terminal : ℕ → ℤ} {k : Cell} {includeEmpty : Bool}
    {T : Finset ℕ}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 124 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (hit : k∈boxesAt n 0 boundary terminal)
    (he : e∈divisors n terminal k includeEmpty) (C : Cuts n includeEmpty)
    (witnessed : T ⊆ witnessedTailColsAt n boundary terminal k includeEmpty) (gap : k.2+11 ≤ k.1) :
    |(ArithmeticFunction.moebius e:ℝ)*
      foldGroupOn n A B s boundary terminal C e (tailRowsAt n boundary terminal k) T| ≤
      0.501*foldedFee (comparisonCost (comparisonAddressSize n))*
        quotientPrice n A B e (2^k.1) (2^k.2) (1/quotientBase (2^k.1) e) (density n terminal e k) :=
  witnessed_fold_price_of_norm theta hn ha hab hb wide height large choices hit he C witnessed
    (by norm_num) (TiedFoldOddEnergy800.witnessed_norm large he gap witnessed)

#print axioms witnessed_fold_price_of_norm_at
#print axioms witnessed_fold_price_of_norm
#print axioms witnessed_fold_price_of_gap

end
end OppermannP2.TiedFoldPrice800
