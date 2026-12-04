import OppermannP2.Analytic.AdaptiveD9RepricedCells
import OppermannP2.Analytic.AdaptiveSecondD9MarkedData

/-! A reusable checker for the selected marked levels, support prices,
and D5–D7 words of a score cell. -/

namespace OppermannP2.AdaptiveD9RepricedColumns

open Finset LegendreP2
open WeightedFirstMarkedData (Cell Column)
open AdaptiveD9RepricedHarmonic (MarkerBound cofactor_of_spatial)
open AdaptiveD9RepricedCells (capWord densityWord Valid)
open AdaptivePackedWidePlan (orders)
open DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open private AdaptiveFirstLedger.enough_height from OppermannP2.Analytic.AdaptiveFirstLedger
open private WeightedFirstMarked.bracket WeightedFirstMarked.bin_unit from OppermannP2.Analytic.WeightedFirstMarked

set_option Elab.async false
set_option maxRecDepth 8192
set_option exponentiation.threshold 10000

def column (data : Array Column) (i : ℕ) : Column := data[i-47]?.getD ⟨0,0,0,0,#[]⟩

def cell (data : Array Column) (i r : ℕ) : Cell :=
  let c := column data i
  if r < c.early then ⟨BrunBudget.unit, .early, 1⟩
  else c.cells[r-c.early]?.getD ⟨BrunBudget.unit, .early, 1⟩

def spatial (data : Array Column) (i : ℕ) : ℕ := (column data i).proposed

noncomputable def harmonic (Y : ℕ) (data : Array Column) (i : ℕ) : ℕ :=
  AdaptiveD9RepricedHarmonic.harmonic Y i (column data i).level

noncomputable def proposedDensity (data : Array Column) (i r : ℕ) : ℕ :=
  let config := column data i
  if r < config.early then BrunBudget.unit else densityWord config.level config.modulusEnd r

def computed (Y : ℕ) (data : Array Column) (i : ℕ) : ℕ :=
  AdaptiveMarkedSpatial.spatialWord (capWord Y i) (column data i).modulusEnd
    (fun r => (cell data i r).proposed)

noncomputable def Checked (a Y : ℕ) (data : Array Column) (i : ℕ) : Prop :=
  (column data i).level < 833 ∧ ((column data i).level+3)/4 = (column data i).modulusEnd ∧
  2 ≤ (column data i).modulusEnd ∧ computed Y data i = spatial data i ∧
  ∀ r : Fin (column data i).modulusEnd,
    (cell data i r).density = proposedDensity data i r ∧
    Valid a i r (cell data i r).method ∧
    (cell data i r).method.word i r (cell data i r).density = (cell data i r).proposed

noncomputable instance (a Y : ℕ) (data : Array Column) (i : ℕ) : Decidable (Checked a Y data i) :=
  by unfold Checked; infer_instance

theorem in_chunk {a Y base width i : ℕ} {data : Array Column}
    (chunk : ∀ t : Fin width, Checked a Y data (base+t.val))
    (lo : base ≤ i) (hi : i < base+width) : Checked a Y data i := by
  simpa only [Nat.add_sub_of_le lo] using chunk ⟨i-base,by omega⟩

theorem marker (theta : Theta4) (root : ThetaRoot) {n A a Y i : ℕ} {data : Array Column}
    (height : 2^a ≤ (n^2+2*n)^4) (amin : 1956 ≤ a) (hy : 955 ≤ Y)
    (hA : A=n^2 ∨ A=n*(n+1)) (hi : i ∈ Ico 47 218) (checked : Checked a Y data i) :
    MarkerBound Y n A i (harmonic Y data i + spatial data i) := by
  obtain ⟨fit, level, q, priced, cells⟩ := checked
  have j : (column data i).level ≤ 4*(column data i).modulusEnd := by omega
  apply cofactor_of_spatial theta root n A hy hi fit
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
  change |_| ≤ AdaptiveWords.profileValue (computed Y data i)*HalfTable.halfTableVolume n 190 at bounds
  rwa [priced] at bounds

end OppermannP2.AdaptiveD9RepricedColumns
