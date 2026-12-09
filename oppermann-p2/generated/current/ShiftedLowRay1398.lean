import ShiftedLowSplit

/-! At the lower entrance the same box and the same shift are used for
the identity, the singleton head, and the nonidentity wheel terms. -/
namespace OppermannP2.ShiftedLowRay1398

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open TailHeight (height2 height2_log)
open ShiftedExceptional (payment fourierBoxes)
open ShiftedLowSplit (headContribution box_mean_eq_head_identity_fold)
open ShiftedTailTransport (Cuts foldGroup uniform_cuts)
open LoweredThresholdBridge1398 (LowBoundWith)
open ShiftedIdentityScalar (taper)
open ScoreSieveShiftedMass (triangularMean shiftWidth)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSieveCoprime (eligible)
open EulerScoreLaw (law)
open PrefixCrossedMomentsAudit (dyad)
open scoped Classical

noncomputable section

def lowFee (h : ℝ) : ℝ := 0.003103949+0.002446013*taper h+0.000550102

def headPrice (n A B : ℕ) (terminal : ℕ → ℤ) : ℝ :=
  ∑ k ∈ fourierBoxes n terminal, |triangularMean (shiftWidth (logReference n))
    (fun s => headContribution n A B s terminal k)|

def foldPrice (n A B : ℕ) (terminal : ℕ → ℤ) (chart : Cell → ℕ → Cuts n true) : ℝ :=
  ∑ k ∈ fourierBoxes n terminal, |triangularMean (shiftWidth (logReference n)) (fun s =>
    ∑ e ∈ ((range (2*2^k.2+1)).filter eligible).erase 1, (ArithmeticFunction.moebius e:ℝ)*
      ∑ g : Bool×Bool, foldGroup n A B s terminal k (chart k s) e g)|

theorem low_of_remaining {n A B : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (height : 1398 ≤ height2 n)
    (length : 0.99*sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (head : ∀ terminal, (∀ p ∈ ordinarySet (reference n), ∃ w > 0,(terminal p,w) ∈ law p) →
      headPrice n A B terminal ≤ 0.00005*((halfRadius (B-A):ℝ)*Volume.sieveVolume (cutoff n)))
    (fold : ∀ terminal, (∀ p ∈ ordinarySet (reference n), ∃ w > 0,(terminal p,w) ∈ law p) →
      ∀ chart, foldPrice n A B terminal chart ≤
        0.0005*((halfRadius (B-A):ℝ)*Volume.sieveVolume (cutoff n))) : LowBoundWith (lowFee (height2 n)) n A B := by
  intro terminal choices
  let T := fourierBoxes n terminal
  let r : ℝ := halfRadius (B-A)
  let V := Volume.sieveVolume (cutoff n)
  let W := shiftWidth (logReference n)
  have Lmin := ShiftedWindowAt968.log_floor height
  obtain ⟨xp,wide,_,_,radius⟩ := ShiftedWindowAt968.window_parameters hn ha hab hb Lmin length
  have rV : 0 ≤ r*V := mul_nonneg (Nat.cast_nonneg _) (Volume.sieveVolume_pos _).le
  have large : 3 ≤ cutoff n := by
    change (3:ℝ) ≤ exp ((31/250:ℝ)*logReference n)
    exact (show (3:ℝ) ≤ (31/250:ℝ)*logReference n+1 by linarith only [Lmin]).trans (add_one_le_exp _)
  have root : sqrt (reference n) = dyad (height2 n/2) := by
    unfold dyad
    rw [sqrt_eq_rpow, rpow_def_of_pos xp, rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    change exp (logReference n*(1/2:ℝ)) = exp (log 2*(height2 n/2))
    rw [← height2_log n]
    congr 1
    ring
  have rad : 0.4851*dyad (height2 n/2) ≤ r := by
    rw [← root]
    exact (mul_le_mul_of_nonneg_right (by norm_num : (0.4851:ℝ)≤0.4949) (sqrt_nonneg _)).trans radius
  have covered : T ⊆ OccupiedSupport.boxes n 0 terminal := by
    exact filter_subset _ _
  have long (k : Cell) (hk : k∈T) : 0 < k.1 := by
    have h0 : 0 ≤ height2 n := (by norm_num : (0:ℝ)≤1398).trans height
    exact Nat.cast_pos.mp ((mul_nonneg (by norm_num : (0:ℝ)≤0.1) h0).trans_lt (mem_filter.mp hk).2.1)
  choose chart read using (fun (k : Cell) (s : ℕ) =>
    uniform_cuts (s:=s) (terminal:=terminal) (k:=k) (includeEmpty:=true) theta Lmin large choices)
  have identity := ShiftedIdentityRay.identity_on_ray_tapered theta hn ha hab hb height length choices T covered long chart
  have exceptional := ShiftedExceptional.exceptional_on_ray theta hn ha wide large height choices rad
  have rect : payment n A B terminal T ≤
      (0.003103949+0.002446013*taper (height2 n)+0.000550000001)*(r*V) := by
    unfold payment
    change (∑ k∈T, |triangularMean W (fun s => ShiftedExceptional.boxContribution n A B s terminal k)|) ≤ _
    calc
      _ ≤ ∑ k∈T, (|triangularMean W (fun s => headContribution n A B s terminal k)| +
        |triangularMean W (fun s => ShiftedIdentityGroup.contribution n A B s terminal k (chart k s))| +
        |triangularMean W (fun s =>
          ∑ e ∈ ((range (2*2^k.2+1)).filter eligible).erase 1, (ArithmeticFunction.moebius e:ℝ)*
            ∑ g : Bool×Bool, foldGroup n A B s terminal k (chart k s) e g)|) := by
        apply sum_le_sum
        intro k hk
        rw [box_mean_eq_head_identity_fold large (mem_filter.mp hk).2.2 choices (chart k) (read k)]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 0.00005*(r*V) +
        (0.003103949+0.002446013*taper (height2 n)+0.000000000001)*(r*V) + 0.0005*(r*V) := by
        simp only [sum_add_distrib]
        exact add_le_add (add_le_add (head terminal choices) identity) (fold terminal choices chart)
      _ = _ := by ring
  have part := ShiftedExceptional.abs_mean_le_classes n A B terminal large
  apply part.trans ((add_le_add exceptional rect).trans ?_)
  change _ ≤ lowFee (height2 n)*(r*V)
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ rV
  unfold lowFee
  linarith

#print axioms low_of_remaining

end
end OppermannP2.ShiftedLowRay1398
