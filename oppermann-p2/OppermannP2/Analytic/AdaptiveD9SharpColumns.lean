import OppermannP2.Analytic.AdaptiveD9SharpMass
import OppermannP2.Analytic.AdaptiveD9LocalColumns

/-! Use the strengthened D4 tail with the existing certified marker levels
and spatial words. -/

namespace OppermannP2.AdaptiveD9SharpColumns

open Finset LegendreP2
open LegendreP2.BlockSieve (V V_pos)
open LegendreP2.DyadicPrimeMass (Theta4 boundary)
open ExplicitPrimeEstimates (ThetaRoot)
open AdaptiveD9SharpMass (StrongTheta)
open private cofactor_word from OppermannP2.Analytic.AdaptiveD9LocalColumns
open AdaptiveWords (profileValue)
open AdaptiveD9RepricedHarmonic (MarkerBound marks weight)
open AdaptiveD9RepricedColumns (Checked column cell computed proposedDensity spatial)
open AdaptiveProfileSeeds (profileProduct profileProduct_sound)
open HalfTable (scale halfTableVolume quarterPrefix)
open HalfTable.Packed (read)
open AdaptivePackedWidePlan (orders)
open private AdaptiveFirstLedger.enough_height from OppermannP2.Analytic.AdaptiveFirstLedger
open private WeightedFirstMarked.bracket WeightedFirstMarked.bin_unit from OppermannP2.Analytic.WeightedFirstMarked

noncomputable section

set_option Elab.async false
set_option exponentiation.threshold 10000
set_option maxRecDepth 8192

private def sharpWord (Y lo hi e : ℕ) : ℕ :=
  profileProduct (AdaptiveD9SharpMass.weightedUpper scale lo hi (4*Y)) (scale+e)

noncomputable def harmonic (Y : ℕ) (data : Array WeightedFirstMarkedData.Column) (i : ℕ) : ℕ :=
  if 63 ≤ i then
    sharpWord Y (FineD9.markedBitLo 190 i) (FineD9.markedBitHi Y i)
      (read AdaptivePackedWideError.row190 true (column data i).level ⌈/⌉ 32)
  else AdaptiveD9LocalColumns.harmonic Y data i

private theorem sharp_bill (strong : StrongTheta) {Y lo hi e : ℕ}
    (alo : 1008 ≤ lo)
    (ordered : lo < hi) (span : hi ≤ lo+16) (minLog : 26 ≤ 69*lo/1600) (cutoff : hi ≤ 4*Y) :
    (∑ p ∈ FinePrimeMass.block lo hi, weight Y p/(p:ℝ)) * (1+profileValue e)
      ≤ profileValue (sharpWord Y lo hi e) := by
  have words : profileValue (scale+e) = 1+profileValue e := by
    unfold profileValue
    rw [Nat.cast_add,add_div]
    norm_num [scale]
  have mass := AdaptiveD9SharpMass.rounded_mark_block_score strong (by decide : 0 < scale)
    alo ordered span minLog cutoff
  have reciprocals : (∑ p ∈ FinePrimeMass.block lo hi, weight Y p/(p:ℝ)) ≤
      profileValue (AdaptiveD9SharpMass.weightedUpper scale lo hi (4*Y)) := by
    unfold profileValue
    rw [show (2:ℝ)^43 = (scale:ℝ) by norm_num [scale]]
    apply (le_div_iff₀ (by norm_num [scale] : (0:ℝ) < scale)).mpr
    simpa only [mul_comm, weight] using mass
  rw [←words]
  apply le_trans _ (profileProduct_sound _ _)
  exact mul_le_mul_of_nonneg_right reciprocals (by unfold profileValue; positivity)

/-- The signed low-prime price and the stronger high-prime price share
the same checked Rosser and rectangle bounds. -/
theorem marker (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta) {n A a Y i : ℕ}
    {data : Array WeightedFirstMarkedData.Column}
    (height : 2^a ≤ (n^2+2*n)^4) (amin : 1956 ≤ a) (hy : 955 ≤ Y)
    (hA : A=n^2 ∨ A=n*(n+1)) (hi : i ∈ Ico 47 218) (checked : Checked a Y data i) :
    MarkerBound Y n A i (harmonic Y data i + spatial data i) := by
  by_cases high : 63 ≤ i
  · obtain ⟨fit, level, q, priced, cells⟩ := checked
    have j : (column data i).level ≤ 4*(column data i).modulusEnd := by omega
    have before : 2^1956 ≤ (n^2+2*n)^4 :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) amin).trans height
    have hn := AdaptiveFirstLedger.enough_height before
    have bracket := WeightedFirstMarked.bracket root
    have bounds := AdaptiveD9RepricedCells.spatial theta hn hy hi j q bracket
      (fun r => (cell data i r).proposed) (fun r hr => by
        obtain ⟨same, valid, bill⟩ := cells ⟨r,hr⟩
        dsimp only at same valid bill
        rw [← bill]
        apply AdaptiveD9RepricedCells.sound theta hn hA height amin hy hi bracket _ _ valid
        rw [same]
        dsimp only [proposedDensity]
        by_cases early : r < (column data i).early
        · rw [ite_eq_left early]
          exact WeightedFirstMarked.bin_unit root _ _
        · rw [ite_eq_right early]
          exact AdaptiveD9RepricedCells.density root fit q j hr)
    change |_| ≤ profileValue (computed Y data i)*halfTableVolume n 190 at bounds
    rw [priced] at bounds
    obtain ⟨lower, upper⟩ := mem_Ico.mp hi
    have lo : 1008 ≤ FineD9.markedBitLo 190 i := by unfold FineD9.markedBitLo; omega
    have ordered : FineD9.markedBitLo 190 i < FineD9.markedBitHi Y i := by
      unfold FineD9.markedBitLo FineD9.markedBitHi
      omega
    have span : FineD9.markedBitHi Y i ≤ FineD9.markedBitLo 190 i+16 := by
      unfold FineD9.markedBitLo FineD9.markedBitHi
      omega
    have logLower : 26 ≤ 69*FineD9.markedBitLo 190 i/1600 := by omega
    have cutoff : FineD9.markedBitHi Y i ≤ 4*Y := min_le_left _ _
    have relative := AdaptivePackedWideError.harmonic_of_lane root true fit
    rw [show AdaptiveBracket.direction true = 1 by rfl, one_mul] at relative
    unfold harmonic
    rw [ite_eq_left high]
    exact cofactor_word n A (by omega) (by omega) ordered cutoff
      (sharp_bill strong lo ordered span logLower cutoff) bracket relative bounds
  · simpa only [harmonic, ite_eq_right high] using
      AdaptiveD9LocalColumns.marker theta root height amin hy hA hi checked

end
end OppermannP2.AdaptiveD9SharpColumns
