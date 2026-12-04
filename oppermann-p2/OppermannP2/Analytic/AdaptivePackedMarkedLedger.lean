import OppermannP2.Analytic.AdaptivePackedMarkedPhysical

/-! Sum the verified harmonic and physical marks in the first D9 cell.
An analytic spatial bound is needed only where its proposed total is
at most the checked physical price. -/

namespace OppermannP2.AdaptivePackedMarkedLedger

open Finset LegendreP2
open DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open HalfTable (Bounds quarterPrefix halfTableVolume)
open HalfTable.Packed.FirstD9 (output replay_checked physicalMarkWord physical_mark_bound)
open AdaptivePackedMarkedHarmonics (archive cofactor_of_spatial)
open AdaptivePackedWidePlan (orders)
open AdaptiveFirstLedger (MarkBound MarkBlockBound)

def chosen (spatial : ℕ → ℕ) (i : ℕ) : ℕ :=
  min ((archive i).harmonic + spatial i) (archive i).physical

noncomputable def total (spatial : ℕ → ℕ) : ℕ := ∑ i ∈ Icc 47 238, chosen spatial i

theorem archived_total : total (fun i => (archive i).spatial) = AdaptiveFirstLedger.archivedMark := by
  decide +kernel

/-- The numerical harmonic and physical inputs are supplied by the checked
first-cell tables. Analytic spatial bounds complete the selected bits. -/
theorem total_of_spatial (theta : Theta4) (root : ThetaRoot) {n A : ℕ}
    (hn : 2^48 ≤ n) (height : 2^1956 ≤ ((n+1)^2-1)^4) (spatial : ℕ → ℕ)
    (rect : ∀ i ∈ Icc 47 238, (archive i).harmonic + spatial i ≤ (archive i).physical →
      |halfTentRectangle n A
        (FinePrimeMass.block (FineD9.markedBitLo 190 i) (FineD9.markedBitHi 955 i))
        (AdaptiveWindow.moduli (AdaptiveReplay.rows orders 190 true (archive i).level))
        AdaptiveFirstMark.weight AdaptiveWindow.sign| ≤
      AdaptiveWords.profileValue (spatial i) * halfTableVolume n 190) :
    MarkBound n A (total spatial) := by
  let analytic (i : ℕ) :=
    if (archive i).harmonic + spatial i ≤ (archive i).physical
      then (archive i).harmonic + spatial i else (archive i).physical
  have upper (i : ℕ) (hi : i ∈ Icc 47 238) :
      MarkBlockBound n A (FineD9.markedBitLo 190 i) (FineD9.markedBitHi 955 i) (analytic i) := by
    by_cases useAnalytic : (archive i).harmonic + spatial i ≤ (archive i).physical
    · rw [show analytic i = (archive i).harmonic + spatial i from ite_eq_left useAnalytic]
      exact cofactor_of_spatial theta root n A hi (rect i hi useAnalytic)
    · rw [show analytic i = (archive i).physical from ite_eq_right useAnalytic,
        ← AdaptivePackedMarkedPhysical.physical_at hi]
      exact physical_mark_bound theta root hn height hi
  have physical : Bounds 0 n A 3945 (quarterPrefix 190) (HalfTable.Packed.read output) :=
    HalfTable.Packed.replay_sound (a := 1956) (master := 7344) (steps := 102) (first := 10792)
      theta root hn (by decide) height (by decide) (by decide) replay_checked
  have sum_eq : (∑ i ∈ Icc 47 238, min (analytic i) (physicalMarkWord i)) = total spatial := by
    unfold total
    apply sum_congr rfl
    intro i hi
    rw [AdaptivePackedMarkedPhysical.physical_at hi]
    unfold analytic chosen
    split_ifs with h
    · rfl
    · rw [min_self, min_eq_right (le_of_not_ge h)]
  have h := FineD9.markedBitMin_sound theta ((by decide : 2 ≤ (2:ℕ)^48).trans hn)
    (by decide : 160 ≤ 190) (by decide : 190 < 955) (by decide : 0+4*955 < 3945) physical
    analytic (fun i hi => upper i hi)
  change MarkBound n A (∑ i ∈ Icc 47 238, min (analytic i) (physicalMarkWord i)) at h
  rwa [sum_eq] at h

end OppermannP2.AdaptivePackedMarkedLedger
