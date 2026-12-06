import OppermannP2.Analytic.HeadTail.HeadTailCountBridgeAudit
import OppermannP2.Analytic.HeadTail.HeadTailHighMarkWholeAudit
import OppermannP2.Analytic.ScoreSieveWindow

/-! Only the low-mark averaged remainder has to be bounded to run the
explicit head-and-tail proof from the main term's starting height. -/

namespace OppermannP2.HeadTailRemainderBridge

open Real Finset TentTailCount ScoreSieveShiftedMass ScoreSieveAverage
open ScoreSieveFirstLayer (primesBelow)
open ScoreSievePhysicalAxes (ordinarySet SieveData)
open HeadTailHighMarkSupport (selected High)
open HeadTailHighMarkRemainder

noncomputable section

def lowContribution (n A B s : ℕ) (terminal : ℕ → ℤ) : ℝ :=
  ∑ a ∈ (selected n s terminal).filter (fun a => ¬ High (reference n) a.1),
    payoff n A B terminal a

def LowBound (n A B : ℕ) : Prop :=
  ∀ terminal, (∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ EulerScoreLaw.law p) →
    |triangularMean (shiftWidth (logReference n)) (fun s => lowContribution n A B s terminal)| ≤
      0.005355 * ((halfRadius (B-A):ℝ)*Volume.sieveVolume (cutoff n))

theorem spatial_of_low_bound {n A B : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (height : 1000 ≤ logReference n)
    (length : 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (low : LowBound n A B) :
    |triangularMean (shiftWidth (logReference n)) (fun s =>
        average EulerScoreLaw.law (primesBelow (cutoff n)) (residue n A B s))| ≤
      (halfRadius (B-A) * Volume.sieveVolume (cutoff n)) * 0.005855 := by
  obtain ⟨xp,wide,_,_,radius⟩ := ScoreSieveReduction.window_parameters_at_1000 hn ha hab hb height length
  let h := logReference n / log 2
  let V := Volume.sieveVolume (cutoff n)
  let r : ℝ := halfRadius (B-A)
  have lp : 0 < logReference n := by linarith only [height]
  have logPos : 0 < log (2:ℝ) := log_pos (by norm_num)
  have scale : logReference n = h*log 2 := (div_mul_cancel₀ _ logPos.ne').symm
  have large : 3 ≤ cutoff n := by
    have raw : (3:ℝ) ≤ (31/250:ℝ)*logReference n+1 := by linarith only [height]
    exact raw.trans (add_one_le_exp _)
  have root : sqrt (reference n) = (2:ℝ)^(h/2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos xp, rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    change exp (logReference n*(1/2:ℝ)) = exp (log 2*(h/2))
    rw [scale]
    congr 1
    ring
  have vol : (0.56:ℝ)/(0.124*(h*log 2)) ≤ V := by
    rw [← scale]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<0.124*logReference n)).mpr
    have density := volume_lower_at_1000 theta height
    linarith only [density]
  apply HeadTailCountBridge.spatial_of_scores
  intro terminal choices
  have whole : (fun s => residue n A B s terminal) = (fun s =>
      highContribution n A B s terminal + lowContribution n A B s terminal) :=
    funext fun s => remainder_eq_high_add_low
  rw [whole, mean_add]
  have data : SieveData (reference n) terminal := ⟨height, choices⟩
  have high := HeadTailHighMarkWhole.high_on_ray theta hn ha hab hb wide data large scale (root ▸ radius) vol
  calc
    _ ≤ _ := abs_add_le ..
    _ ≤ 0.0005*(r*V)+0.005355*(r*V) := add_le_add high (low terminal choices)
    _ = _ := by ring

theorem holdsAt_of_low_bound (low : ∀ {n A B : ℕ},
    2 ≤ n → n^2 ≤ A → A < B → B ≤ n^2+2*n → 1000 ≤ logReference n →
    0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ) → LowBound n A B)
    {n : ℕ} (start : 2^1956 ≤ (n^2+2*n)^4) : HoldsAt n := by
  apply HeadTailCountBridge.holdsAt_of_spatial _ start
  intro k A B hk ha hab hb height length
  exact (spatial_of_low_bound CompactThetaCount.theta4 hk ha hab.le hb height length
    (low hk ha hab hb height length)).trans (mul_le_mul_of_nonneg_left (by norm_num)
      (mul_nonneg (Nat.cast_nonneg _) (Volume.sieveVolume_pos _).le))

#print axioms spatial_of_low_bound
#print axioms holdsAt_of_low_bound

end
end OppermannP2.HeadTailRemainderBridge
