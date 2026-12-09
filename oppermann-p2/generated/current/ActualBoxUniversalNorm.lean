import ActualMarkedIdentityBox
import Batteries.Tactic.OpenPrivate

/-! A single uniform norm for the four groups of an actual witness box.
The area and deficit tails can use this norm at the lower height. -/

namespace OppermannP2.ActualBoxUniversalNorm

open Finset Real LegendreP2.Comparison
open TentTailCount (reference logReference cutoff)
open LegendreP2.FullScore (Cell)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes (ordinarySet markCoefficient)
open ScoreSievePhysicalPackets (mark)
open ScoreSievePhysical (mem_markedPrimes markWeight_bounds)
open ScoreSieveCoprime (dividedAxis mem_dividedAxis)
open ScoreSieveWordMasks (comparisonCost)
open HeadTailBoxKernel (tailFee)
open HeadTailDisjointAudit (modeWeight)
open HeadTailPhysicalCuts (columnMode)
open ShiftedTailTransport
open ActualMarkedIdentityBox (witnessedGroup witnessed_group_sum)
open ShiftedIdentityTensor (weightedEnergyPrice)
open private short_read_at long_read_at group_bound_factored positiveWeight from ShiftedTailTransport
open scoped Classical

noncomputable section

private theorem mark_norm {n c : ℕ} {b : ℝ} {k : Cell} {terminal : ℕ → ℤ}
    {includeEmpty : Bool} (height : 846 ≤ logReference n) (large : 3 ≤ cutoff n)
    (mem : c ∈ tailColsAt n b terminal k includeEmpty) :
    ‖guardedColumnAt n b c‖ ≤ modeWeight (label n c).1 := by
  apply (guardedColumn_norm_le n b c).trans
  rcases mem_insert.mp (long_read_at large mem).2.1 with one|marked
  · norm_num [label,columnMode,ScoreSievePhysicalAxes.markChecked,modeWeight,markCoefficient,one]
  · have nonunit := (mem_markedPrimes.mp marked).1.ne_one
    obtain ⟨pos,hi⟩ := markWeight_bounds (by linarith only [height]) marked
    have mode : (label n c).1 = true := by
      simp [label,columnMode,ScoreSievePhysicalAxes.markChecked,nonunit]
    rw [mode,modeWeight,markCoefficient,ite_eq_right nonunit,abs_neg]
    exact (abs_of_pos pos).trans_le hi

theorem grouped_unweighted_on {n A B s e : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool} {b : ℝ} {rows cols : Finset ℕ} {S : ℝ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 846 ≤ logReference n)
    (large : 3 ≤ cutoff n) (ep : 0 < e)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (C : Cuts n includeEmpty) (g : Bool×Bool)
    (rowsSub : rows ⊆ tailRowsAt n b terminal k)
    (colsSub : cols ⊆ tailColsAt n b terminal k includeEmpty)
    (labels : ∀ c ∈ cols, label n c = g) (S0 : 0 ≤ S)
    (raw : Bounded (dividedAxis rows e) (dividedAxis cols e)
      (fun d m => (ScoreSieveOddTent.discrepancy (B-A) A ((e*d)*(e*m)):ℂ)) S) :
    |foldGroupOn n A B s b terminal C e rows cols| ≤
      modeWeight g.1*(tailFee e (comparisonCost (comparisonAddressSize n))*S) := by
  let w := modeWeight g.1
  have wp : 0 < w := positiveWeight g.1
  let v (t : ℕ) : ℂ := guardedColumnAt n b (e*t)/(w:ℂ)
  refine group_bound_factored theta (by linarith only [height]) large ep choices C g rowsSub colsSub labels
    none (by simp) S0 wp.le (fun _ => 1) v ?_ ?_ (by simpa only [one_mul] using raw)
  · intro m hm
    have mc := (mem_dividedAxis ep).mp hm
    have le := mark_norm height large (colsSub mc)
    rw [labels _ mc] at le
    rw [show v m = guardedColumnAt n b (e*m)/(w:ℂ) from rfl,norm_div,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos wp]
    exact (div_le_one wp).2 le
  · intro m _
    unfold v
    rw [mul_one]
    field_simp [Complex.ofReal_ne_zero.mpr wp.ne']
    exact mul_comm _ _

set_option maxHeartbeats 500000 in
theorem weighted_identity {n A B s : ℕ} {b rho : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 846 ≤ logReference n)
    (large : 3 ≤ cutoff n) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (wide : 2 ≤ B-A) (li : 0 < k.1) (si : 4 ≤ k.2)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (degree : log ((2^k.1:ℕ):ℝ)+log ((2^k.2:ℕ):ℝ) ≤ (11/20:ℝ)*logReference n)
    (density : ((tailRowsAt n b terminal k).card:ℝ) ≤ rho*(2^k.2:ℕ)) (rho0 : 0 ≤ rho)
    (C : Cuts n includeEmpty) :
    let rows := tailRowsAt n b terminal k
    let cols := witnessedTailColsAt n b terminal k includeEmpty
    |foldGroupOn n A B s b terminal C 1 rows cols| ≤
      1.644*tailFee 1 (comparisonCost (comparisonAddressSize n))*
        weightedEnergyPrice (2^(k.1-1)) (2^k.2) (reference n) (halfRadius (B-A):ℝ) rho
          (1/(4*((2^k.1:ℕ):ℝ))) := by
  intro rows cols
  let P : ℕ := 2^(k.1-1)
  let M : ℕ := 2^k.1
  let N : ℕ := 2^k.2
  let R := (halfRadius (B-A):ℝ)
  let J := tailFee 1 (comparisonCost (comparisonAddressSize n))
  let W := weightedEnergyPrice P N (reference n) R rho (1/(4*(M:ℝ)))
  let I := witnessedGroup n b terminal k includeEmpty
  let E (g : Bool×Bool) := ∑ m ∈ I g,1/(m:ℝ)^2
  have mp : 0 < (M:ℝ) := by dsimp [M]; positivity
  have peq : 2*P=M := by
    have e : k.1-1+1=k.1 := by omega
    calc
      _ = (2:ℕ)^(k.1-1+1) := by unfold P; rw [pow_succ,mul_comm]
      _ = _ := congrArg (fun t : ℕ => (2:ℕ)^t) e
  have np : 16 ≤ N := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) si
  have ev : Even N := by
    refine ⟨2^(k.2-1),?_⟩
    have e : k.2-1+1=k.2 := by omega
    calc
      N = (2:ℕ)^(k.2-1+1) := congrArg (fun t : ℕ => (2:ℕ)^t) e.symm
      _ = _ := by rw [pow_succ]; ring
  have W0 : 0 ≤ W := WeightedOddEnergyTensor.price_nonneg P N (Nat.cast_nonneg _) rho0
  have J0 : 0 ≤ J := by
    have addr : 1 ≤ comparisonAddressSize n := (by norm_num : (1:ℝ)≤1000000).trans (le_max_right ..)
    have comparison : 0 ≤ comparisonCost (comparisonAddressSize n) := by
      unfold comparisonCost
      linarith only [log_nonneg addr]
    unfold J tailFee
    positivity
  have geom (g : Bool×Bool) (m : ℕ) (hm : m ∈ I g) :=
    long_read_at large (mem_inter.mp (mem_filter.mp hm).1).1
  have split := witnessed_group_sum (n:=n) (A:=A) (B:=B) (s:=s) (terminal:=terminal)
    (k:=k) (boundary:=b) C (by decide : 0 < (1:ℕ))
  have each (g : Bool×Bool) :
      |foldGroupOn n A B s b terminal C 1 rows (I g)| ≤
        modeWeight g.1*(J*weightedEnergyPrice P N (reference n) R rho (E g)) := by
    have raw := WeightedOddEnergyTensor.tensor_energy (P:=P) (N:=N) (E:=E g) hn ha hab hb wide
      (by linarith only [height]) (by dsimp [P]; positivity) np ev (I g) rows (fun _ => 1)
      (by rw [peq]; exact fun m hm => (geom g m hm).2.2.1)
      (fun d hd => (short_read_at large hd).2.1) (fun m hm => (geom g m hm).2.2.2.1)
      (fun d hd => (short_read_at large hd).2.2.1) (by rw [peq]; exact degree)
      (by unfold E; simp [norm_div, Complex.norm_natCast])
      density rho0
    exact grouped_unweighted_on theta height large (by decide) choices C g (fun _ h => h)
      (fun _ h => (mem_inter.mp (mem_filter.mp h).1).1) (fun _ h => (mem_filter.mp h).2)
      (WeightedOddEnergyTensor.price_nonneg P N (Nat.cast_nonneg _) rho0)
      (by simpa only [one_mul] using raw)
  have scale (g : Bool×Bool) :
      weightedEnergyPrice P N (reference n) R rho (E g) = sqrt (4*(M:ℝ)*E g)*W := by
    have En : 0 ≤ E g := by unfold E; positivity
    have factor : 4*(M:ℝ)*E g*(1/(4*(M:ℝ)))=E g := by field_simp
    simpa only [factor] using WeightedOddEnergyTensor.price_scale P N (reference n) R rho
      (1/(4*(M:ℝ))) (c:=4*(M:ℝ)*E g) (by positivity)
  have energy : (∑ m ∈ cols,1/(m:ℝ)^2) ≤ 1/(4*(M:ℝ)) := by
    have e : Even M := by exact ⟨P,by omega⟩
    exact ScoreSieveOddReciprocalMomentExperiment.odd_square_reciprocal_sum cols (Nat.cast_pos.mp mp) e
      (fun m hm => by
        have z := long_read_at large (mem_inter.mp hm).1
        exact ⟨(mem_Ico.mp z.2.2.1).1,(mem_Ico.mp z.2.2.1).2,z.2.2.2.1⟩)
  have norm := HeadTailDisjointAudit.grouped_reciprocal_norm cols I (label n) (scale:=4*(M:ℝ))
    (by positivity) (fun g m hm => mem_filter.mp hm)
  have scaled : 4*(M:ℝ)*(∑ m ∈ cols,1/(m:ℝ)^2) ≤ 1 := by
    have u := mul_le_mul_of_nonneg_left energy (by positivity : 0 ≤ 4*(M:ℝ))
    rwa [mul_one_div_cancel (by positivity : 4*(M:ℝ)≠0)] at u
  have normCap : (∑ g : Bool×Bool, modeWeight g.1*sqrt (4*(M:ℝ)*E g)) ≤ 1.644 := by
    refine norm.trans ?_
    simpa only [sqrt_one,mul_one] using
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt scaled) (by norm_num : (0:ℝ)≤1.644)
  change |foldGroupOn n A B s b terminal C 1 rows cols| ≤ 1.644*J*W
  rw [split]
  calc
    _ ≤ ∑ g : Bool×Bool, |foldGroupOn n A B s b terminal C 1 rows (I g)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ g : Bool×Bool, modeWeight g.1*(J*weightedEnergyPrice P N (reference n) R rho (E g)) :=
      sum_le_sum (fun g _ => each g)
    _ = (J*W)*(∑ g : Bool×Bool,modeWeight g.1*sqrt (4*(M:ℝ)*E g)) := by
      rw [mul_sum]
      exact sum_congr rfl (fun g _ => by rw [scale]; ring)
    _ ≤ (J*W)*1.644 := mul_le_mul_of_nonneg_left normCap (mul_nonneg J0 W0)
    _ = _ := by ring

#print axioms grouped_unweighted_on
#print axioms weighted_identity

end
end OppermannP2.ActualBoxUniversalNorm
