import OppermannP2.Analytic.HeadTail.HeadTailFiniteBridgeAudit
import OppermannP2.Analytic.ScoreSieveShiftedCount
import OppermannP2.Analytic.CompactThetaVerified
import OppermannP2.Analytic.ScoreSievePhysicalAxes

/-! The original D9 entrance follows from the spatial estimate alone:
the existing main term and prime estimates are already unconditional. -/

namespace OppermannP2.HeadTailCountBridge

open Real TentTailCount ScoreSieveFirstLayer ScoreSieveAverage ScoreSieveShiftedMass
open ScoreSievePhysicalAxes (ordinarySet)

/-- Any bound uniform in the positive-mass terminal assignments remains
valid after the Euler law is averaged. The shift is averaged inside each
fixed terminal assignment. -/
theorem spatial_of_scores {n A B : ℕ} {fee : ℝ}
    (estimate : ∀ terminal, (∀ p ∈ ordinarySet (reference n),
      ∃ w > 0, (terminal p,w) ∈ EulerScoreLaw.law p) →
      |triangularMean (shiftWidth (logReference n)) (fun s => residue n A B s terminal)| ≤
        (halfRadius (B-A) * Volume.sieveVolume (cutoff n)) * fee) :
    |triangularMean (shiftWidth (logReference n)) (fun s =>
        average EulerScoreLaw.law (primesBelow (cutoff n)) (residue n A B s))| ≤
      (halfRadius (B-A) * Volume.sieveVolume (cutoff n)) * fee := by
  let primes := primesBelow (cutoff n)
  let shiftSize := shiftWidth (logReference n)
  let E : ℝ := (halfRadius (B-A) * Volume.sieveVolume (cutoff n)) * fee
  let f (terminal : ℕ → ℤ) := triangularMean shiftSize (fun s => residue n A B s terminal)
  have ps := primesBelow_spec (cutoff n)
  have nonneg (p : ℕ) (hp : p ∈ primes) (entry : ℤ × ℝ) (he : entry ∈ EulerScoreLaw.law p) :
      0 ≤ entry.2 :=
    EulerScoreLaw.law_nonneg (by have := ((ps.complete p).mp hp).2.1; omega) he
  have each (terminal : ℕ → ℤ)
      (choices : ∀ p ∈ primes, ∃ w > 0, (terminal p,w) ∈ EulerScoreLaw.law p) :
      |f terminal| ≤ E := by
    apply estimate
    intro p hp
    apply choices p
    simpa only [ordinarySet, List.mem_toFinset] using hp
  have commute :
      triangularMean shiftSize (fun s => average EulerScoreLaw.law primes (residue n A B s)) =
        average EulerScoreLaw.law primes f := by
    change _ = average EulerScoreLaw.law primes
      (fun c => triangularMean shiftSize (fun s => residue n A B s c))
    simp only [triangularMean, div_eq_inv_mul, average_mul,
      average_sum (law := EulerScoreLaw.law) (primes := primes) ps.normalized]
  change |triangularMean shiftSize (fun s => average EulerScoreLaw.law primes
    (residue n A B s))| ≤ E
  rw [commute]
  apply abs_le.mpr
  constructor
  · rw [← average_const ps.normalized (-E)]
    exact average_mono ps.nodup nonneg (fun c h => (abs_le.mp (each c h)).1)
  · rw [← average_const ps.normalized E]
    exact average_mono ps.nodup nonneg (fun c h => (abs_le.mp (each c h)).2)

theorem holdsAt_of_spatial
    (spatial : ∀ {n A B : ℕ}, 2 ≤ n → n^2 ≤ A → A < B → B ≤ n^2+2*n →
      1000 ≤ logReference n → 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ) →
      ScoreSieveShiftedCount.SpatialBound n A B)
    {n : ℕ} (lower : 2^1956 ≤ (n^2+2*n)^4) : HoldsAt n := by
  apply HeadTailFiniteBridge.holdsAt_of_high_counts (by norm_num : (0:ℝ) ≤ 1000) _ lower
  intro k A B hk ha hab hb height length
  exact ScoreSieveShiftedCount.count_of_spatial hk ha hab hb CompactThetaCount.theta4
    height length (spatial hk ha hab hb height length)

#print axioms holdsAt_of_spatial
#print axioms spatial_of_scores

end OppermannP2.HeadTailCountBridge
