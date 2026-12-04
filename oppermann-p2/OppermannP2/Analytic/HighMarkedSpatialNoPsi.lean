import OppermannP2.Analytic.HighMarkedHarmonicNoPsi
import OppermannP2.Analytic.HighMarkedSpatial3591

/-! The same checked spatial rectangles with the integrated A8 harmonic charge. -/

namespace OppermannP2.HighMarkedHarmonicNoPsi

open Finset LegendreP2 DyadicPrimeMass BrunBudget
open Rosser.Groups.VectorWords (Words)
open HalfTable (halfTableVolume)
open private HalfTable.halfTableVolume_nonneg from OppermannP2.HalfTableD9
open private HighMarkedSpatial3591.spatial_at HighMarkedSpatial3591.blockWord
  HighMarkedSpatial3591.deep_block_sum HighMarkedSpatial3591.block_sum
  from OppermannP2.Analytic.HighMarkedSpatial3591

set_option exponentiation.threshold 20000

def spatialDebit (h : ℕ) :=
  if h=3589 then 31735103274 else if h=3590 then 28402599456 else
    if h=3591 then 19531589616 else 16923425904

private def spatialWord (h i : ℕ) :=
  if h=3592 then 12210264 else HighMarkedSpatial3591.blockWord h i

private theorem spatial_sum {h : ℕ} (band : h=3589 ∨ h=3590 ∨ h=3591 ∨ h=3592) :
    (∑ i ∈ Ico 359 1745, spatialWord h i) = spatialDebit h := by
  rcases band with rfl|rfl|rfl|rfl
  · simpa [spatialWord,spatialDebit] using
      HighMarkedSpatial3591.deep_block_sum
  · simpa [spatialWord,spatialDebit] using
      (HighMarkedSpatial3591.block_sum (h:=3590) (Or.inl rfl))
  · simpa [spatialWord,spatialDebit] using
      (HighMarkedSpatial3591.block_sum (h:=3591) (Or.inr rfl))
  · simp [spatialWord,spatialDebit,Nat.card_Ico]

/-- The full mark ledger, with the harmonic total supplied by the selected checkpoint. -/
theorem analytic_marks_at (rh : RiemannHypothesis) (theta : Theta4) {snapshot : Words}
    (checked : TailA8Repriced.NoFinitePsi.run 1440=some snapshot) {h W n A : ℕ}
    (harmonic : (∑ i ∈ Ico 359 1745, mainWord snapshot i) ≤ W)
    (band : h=3589 ∨ h=3590 ∨ h=3591 ∨ h=3592)
    (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (score : (2:ℕ)^(4*h) ≤ (n^2+2*n)^4) :
    (unit:ℝ)*DyadicBandNoPairs.markMass n A 1436 6980 ≤
      ((spatialDebit h+W:ℕ):ℝ)*7062*halfTableVolume n 1436 := by
  have raw := analytic_marks_of_spatial rh theta checked (n:=n) (A:=A) (spatialWord h)
    (fun i hi => by
      rcases band with deep | middle | higher | top
      · subst h
        simpa [spatialWord] using
          HighMarkedSpatial3591.spatial_at theta (Or.inl rfl) hn hA score hi
      · subst h
        simpa [spatialWord] using
          HighMarkedSpatial3591.spatial_at theta (Or.inr (Or.inl rfl)) hn hA score hi
      · subst h
        simpa [spatialWord] using
          HighMarkedSpatial3591.spatial_at theta (Or.inr (Or.inr rfl)) hn hA score hi
      · subst h
        simpa [spatialWord] using
          HighMarkedSpatial.spatial theta hn hA score hi)
  rw [sum_add_distrib,spatial_sum band,add_comm] at raw
  refine raw.trans ?_
  have real : ((spatialDebit h+(∑ i ∈ Ico 359 1745, mainWord snapshot i):ℕ):ℝ) ≤
      ((spatialDebit h+W:ℕ):ℝ) := by exact_mod_cast Nat.add_le_add_left harmonic _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right real (by norm_num))
    (HalfTable.halfTableVolume_nonneg n 1436)

#print axioms analytic_marks_at

end OppermannP2.HighMarkedHarmonicNoPsi
