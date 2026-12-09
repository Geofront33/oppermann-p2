import CompleteSincUniformExtras988
import D9NonemptyIdentitySplit

/-! Physical high-positive and global inverse/tail prices for the
nonempty D9 identity boxes. All energies are the actual guarded two-mode
long norms of the complete comparison tensor. -/

namespace OppermannP2.D9NonemptySincExtras988

open Finset Real
open LegendreP2.FullScore (Cell)
open TentTailCount (reference logReference cutoff)
open TailHeight (height2 height2_log)
open PrefixCrossedMomentsAudit (dyad)
open ScoreSieveWordMasks (comparisonCost)
open HeadTailBoxKernel (tailFee)
open ShiftedTailTransport (comparisonAddressSize)
local notation "b₀" => (0.442:ℝ)
open D9Ray1230Assembly (admissibleTerminal)
open D9SplitChart (mainBoxes main_boxes_covered)
open D9SplitFold (nonemptyColumns)
open D9NonemptyIdentitySplit (boxNorm)
open D9NonemptyIdentity1077 (positiveFactor inverseFactor tailFactor)
open CompleteSincShellPayment (positiveDyad inverseDyad tailDyad boxExtras boxExtras_eq)
open private axis_scaling from ImprovedInverseMoments

noncomputable section

theorem actual_prices {n : ℕ} {terminal : ℕ → ℤ} {r V : ℝ}
    (height : 988 ≤ height2 n) (large : 3 ≤ cutoff n) (choices : admissibleTerminal n terminal)
    (radius : 0.4949*dyad (height2 n/2) ≤ r)
    (volume : 0.56 ≤ V*((31/250:ℝ)*logReference n))
    (T U : Finset Cell) (covered : T ⊆ mainBoxes n b₀ terminal) (covered_high : U ⊆ T)
    (long : ∀ k ∈ U, 0.426*height2 n ≤ (k.1:ℝ)) :
    let η (k : Cell) := boxNorm n b₀ (2^k.1) (nonemptyColumns n b₀ terminal k)
    let J := tailFee 1 (comparisonCost (comparisonAddressSize n))
    J*r*(∑ k ∈ U, η k*positiveFactor (2^k.1) (2^k.2) (reference n) (log 2/2)) ≤ 0.000181*(r*V) ∧
    J*r*(∑ k ∈ T, (η k*inverseFactor (2^k.1) (2^k.2) (reference n)+
      4*tailFactor (2^k.1) (2^k.2) (reference n) r)) ≤ 1.12e-9*(r*V) := by
  intro η J
  let h := height2 n
  have L : 1 ≤ logReference n := by
    have H := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    rw [height2_log] at H
    linarith only [H,Real.log_two_gt_d9]
  have logp : 0 < logReference n := zero_lt_one.trans_le L
  have Xp : 0 < reference n := by
    by_contra! fail
    have zero : reference n = 0 := le_antisymm fail (by positivity)
    simp [logReference,zero] at logp
  have Xread : reference n = dyad h := by
    unfold h dyad
    rw [rpow_def_of_pos (by norm_num),mul_comm,height2_log,exp_log Xp]
  have r0 : 0 ≤ r := (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.4949)
    (Real.rpow_nonneg (by norm_num) _)).trans radius
  have geometry (k : Cell) (hk : k ∈ T) :
      (k.2:ℝ) ≤ 0.162*h ∧ (k.1:ℝ)+k.2 ≤ 0.55*h := by
    have all := OccupiedBoxGeometry.box_bounds_at L
      (by norm_num : b₀ ≤ 0.467) choices (main_boxes_covered (covered hk))
    simpa only [show (3*(0.55-b₀)/2:ℝ)=0.162 by norm_num,h] using all.2
  have normCap (k : Cell) (hk : k ∈ T) : η k ≤ 0.822 := by
    have span := (mem_filter.mp (mem_filter.mp (covered hk)).1).2.1
    have ki : 0 < k.1 := by
      exact_mod_cast (show (0:ℝ) < k.1 by linarith only [span,height])
    have w := CompleteSincShellTransport.guarded_two_mode_norm logp large ki
      (nonemptyColumns n b₀ terminal k) (D9NonemptyIdentitySplit.columns_subset n b₀ terminal k)
    simpa [η,boxNorm,D9NonemptyIdentity1077.modeColumns,add_comm] using w
  have readTail (k : Cell) :
      tailDyad h r k = 4*tailFactor (2^k.1) (2^k.2) (reference n) r := by
    have eq := boxExtras_eq (n:=n) (h:=h) (r:=r) rfl Xp k 0 0
    unfold boxExtras at eq
    simp only [zero_mul,zero_add] at eq
    rw [eq]
    unfold tailFactor
    ring
  have readInv (k : Cell) :
      140*inverseDyad h k = inverseFactor (2^k.1) (2^k.2) (reference n) := by
    have eq := axis_scaling k (a:=5/4) (b:=5/4) (c:=3/4) (h:=h)
    rw [←mul_rpow (by positivity) (by positivity),
      show (5/4:ℝ)*k.1+(5/4:ℝ)*k.2 = (5/4:ℝ)*((k.1:ℝ)+k.2) by ring] at eq
    unfold inverseDyad inverseFactor
    rw [Xread,←eq]
    ring
  have readPos (k : Cell) :
      160*(log 2/2:ℝ)*positiveDyad h k = positiveFactor (2^k.1) (2^k.2) (reference n) (log 2/2) := by
    have eq := axis_scaling k (a:=1/2) (b:=1) (c:=3/8) (h:=h)
    simp only [rpow_one,one_mul] at eq
    unfold positiveDyad positiveFactor
    rw [Xread,←eq]
    ring
  have pos := CompleteSincUniformExtras988.paid_positive height r0 volume U (fun _ => log 2/2) η
    (fun _ _ => by positivity) (fun _ _ => le_rfl) (fun k hk => normCap k (covered_high hk))
    (fun k hk => (geometry k (covered_high hk)).2) long
  have inv := CompleteSincUniformExtras988.paid_inverse_tail height radius volume T η normCap
    (fun k hk => (geometry k hk).2) (fun k hk => (geometry k hk).1)
  have p (k : Cell) : η k*160*(log 2/2:ℝ)*positiveDyad h k =
      η k*positiveFactor (2^k.1) (2^k.2) (reference n) (log 2/2) := by rw [←readPos]; ring
  have i (k : Cell) : η k*140*inverseDyad h k+tailDyad h r k =
      η k*inverseFactor (2^k.1) (2^k.2) (reference n)+4*tailFactor (2^k.1) (2^k.2) (reference n) r := by
    rw [readTail,←readInv]
    ring
  exact ⟨by simpa only [h,p] using pos,by simpa only [h,i] using inv⟩

#print axioms actual_prices

end
end OppermannP2.D9NonemptySincExtras988
