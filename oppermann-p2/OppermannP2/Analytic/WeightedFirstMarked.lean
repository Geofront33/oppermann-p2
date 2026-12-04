import OppermannP2.Analytic.WeightedFirstMarkedData
import OppermannP2.Analytic.AdaptivePackedWideDeficit
import OppermannP2.Analytic.AdaptivePackedWideProfile

/-! Complete weighted marker replay for the first deficit row.
Only the second slack uses the full-deficit support profile. -/
namespace OppermannP2.WeightedFirstMarked

open Finset Real LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4)
open LegendreP2.BlockSieve (V)
open ExplicitPrimeEstimates (ThetaRoot)
open HalfTable (quarterPrefix halfTableVolume)
open HalfTable.Packed (read)
open AdaptivePackedWidePlan (orders)
open AdaptivePackedMarkedHarmonics (archive)
open WeightedFirstMarkedData (column cell spatial computed Checked)
open AdaptiveSecondRectangle (modulusBin modulus_box)
open BrunBudget (value fractionWord unit)
open AdaptiveFirstLedger (halves MarkBound RefundBound)

set_option maxRecDepth 60000
set_option maxHeartbeats 0

noncomputable section

def basicWord (r : ℕ) : ℕ := if 15 ≤ r then fractionWord 623 1000 else unit

def densityWord (i r : ℕ) : ℕ :=
  let c := column i
  let k := c.modulusEnd-r
  if r < c.early then unit else
    if k ≤ 15 then
      let ordinary := min (basicWord r) (read (AdaptivePackedWideProfile.table k) true c.level)
      if k = 2 then min ordinary (read AdaptivePackedWideDeficit.row190 true c.level <<< 8)
      else ordinary
    else basicWord r

def DensityChecked (i : ℕ) : Prop :=
  ∀ r : Fin (column i).modulusEnd, (cell i r).density = densityWord i r

instance (i : ℕ) : Decidable (DensityChecked i) := by unfold DensityChecked; infer_instance

private theorem volume (n : ℕ) : 0 ≤ halfTableVolume n 190 := by
  unfold halfTableVolume
  exact mul_nonneg (Nat.cast_nonneg _) (BlockSieve.V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)).le

private theorem bracket (root : ThetaRoot) :
    AdaptiveSupport.Brackets (quarterPrefix 190) (AdaptiveReplay.rows orders 190) := by
  have h := AdaptiveReplay.brackets root orders (by decide : 190 ≤ 248)
  rwa [AdaptiveReplay.prefix_eq_primesBelow (by decide : 4 < 190)] at h

private theorem bin_unit (root : ThetaRoot) (j r : ℕ) :
    ((modulusBin (AdaptiveReplay.rows orders 190) j r).card:ℝ) ≤ value unit*((2^r:ℕ):ℝ) := by
  have count := card_le_card (modulus_box (bracket root) (j:=j) (r:=r))
  rw [Nat.card_Ico,show 2*(2:ℕ)^r-2^r=2^r by omega] at count
  rw [show value unit = 1 by norm_num [value,unit],one_mul]
  exact_mod_cast count

private theorem bin_basic (root : ThetaRoot) (j r : ℕ) :
    ((modulusBin (AdaptiveReplay.rows orders 190) j r).card:ℝ) ≤ value (basicWord r)*((2^r:ℕ):ℝ) := by
  unfold basicWord
  split_ifs with hr
  · let D := modulusBin (AdaptiveReplay.rows orders 190) j r
    have sub : D ⊆ (Ico (2^r) (2*2^r)).filter Squarefree := by
      intro d hd
      exact mem_filter.mpr ⟨modulus_box (bracket root) hd,
        WeightedMarkedBin.modulus_squarefree (bracket root) hd⟩
    have bound := DyadicSquarefree.squarefree_density
      ((by decide : 32768 ≤ (2:ℕ)^15).trans (Nat.pow_le_pow_right (by decide) hr))
    have q : (0.623:ℝ) ≤ value (fractionWord 623 1000) := by
      rw [show (0.623:ℝ) = 623/1000 by norm_num]
      simpa only [Nat.cast_ofNat] using BrunBudget.fractionWord_sound 623 1000 (by decide)
    exact (Nat.cast_le.mpr (card_le_card sub)).trans
      (bound.trans (mul_le_mul_of_nonneg_right q (Nat.cast_nonneg _)))
  · exact bin_unit root j r

private theorem bin_min {D : Finset ℕ} {r u v : ℕ}
    (a : (D.card:ℝ) ≤ value u*((2^r:ℕ):ℝ)) (b : (D.card:ℝ) ≤ value v*((2^r:ℕ):ℝ)) :
    (D.card:ℝ) ≤ value (min u v)*((2^r:ℕ):ℝ) := by
  rcases le_total u v with h | h
  · simpa only [min_eq_left h] using a
  · simpa only [min_eq_right h] using b

/-- All relevant modulus counts are certified by the two packed profiles
and the elementary squarefree density. -/
theorem count (root : ThetaRoot) {i r : ℕ} (hi : i ∈ Icc 47 238) (hr : r < (column i).modulusEnd)
    (checks : Checked i) (densities : DensityChecked i) :
    ((modulusBin (AdaptiveReplay.rows orders 190) (column i).level r).card:ℝ) ≤
      value (cell i r).density*((2^r:ℕ):ℝ) := by
  rw [densities ⟨r,hr⟩]
  let q := (column i).modulusEnd
  let j := (column i).level
  let k := q-r
  let D := modulusBin (AdaptiveReplay.rows orders 190) j r
  have width : j < 833 := by
    unfold j
    rw [checks.1]
    exact (AdaptivePackedMarkedHarmonics.harmonic_at hi).1
  have ceil : (j+3)/4=q := checks.2.1
  have lev : j ≤ 4*q := by omega
  have two : 2 ≤ q := checks.2.2.1
  have base := bin_basic root j r
  change (D.card:ℝ) ≤ value (densityWord i r)*((2^r:ℕ):ℝ)
  unfold densityWord
  change (D.card:ℝ) ≤ value (if r < (column i).early then unit else if k ≤ 15 then
    if k = 2 then min (min (basicWord r) (read (AdaptivePackedWideProfile.table k) true j))
      (read AdaptivePackedWideDeficit.row190 true j <<< 8)
    else min (basicWord r) (read (AdaptivePackedWideProfile.table k) true j)
    else basicWord r)*((2^r:ℕ):ℝ)
  split_ifs with early close strong
  · exact bin_unit root j r
  · have hk : k ∈ Icc 1 15 := mem_Icc.mpr ⟨by dsimp [k]; omega,close⟩
    have ordinary := AdaptiveLaneDensity.of_profile
      (fun _ (hp : _ ∈ quarterPrefix 190) => (HalfTable.mem_quarterPrefix.mp hp).1)
      (bracket root) true (B:=q) (Nat.sub_le _ _) lev _
      (AdaptivePackedWideProfile.support root hk true width)
    have weighted := AdaptivePackedWideDeficit.density root true width two lev
    have eq : q-k = r := by dsimp only [k]; omega
    have e2 : q-2 = r := by dsimp only [k] at strong; omega
    rw [eq] at ordinary
    rw [e2] at weighted
    exact bin_min (bin_min base ordinary) weighted
  · have hk : k ∈ Icc 1 15 := mem_Icc.mpr ⟨by dsimp [k]; omega,close⟩
    have ordinary := AdaptiveLaneDensity.of_profile
      (fun _ (hp : _ ∈ quarterPrefix 190) => (HalfTable.mem_quarterPrefix.mp hp).1)
      (bracket root) true (B:=q) (Nat.sub_le _ _) lev _
      (AdaptivePackedWideProfile.support root hk true width)
    rw [show q-k=r by dsimp only [k]; omega] at ordinary
    exact bin_min base ordinary
  · exact base

/-- The complete spatial bound of any checked marker column. -/
theorem rect (theta : Theta4) (root : ThetaRoot) {n A i : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : 2^1956 ≤ (n^2+2*n)^4)
    (hi : i ∈ Icc 47 238) (checks : Checked i) (densities : DensityChecked i) :
    |halfTentRectangle n A (WeightedMarkedBin.marks i)
      (AdaptiveWindow.moduli (AdaptiveReplay.rows orders 190 true (archive i).level))
      AdaptiveFirstMark.weight AdaptiveWindow.sign| ≤ AdaptiveWords.profileValue (spatial i) * halfTableVolume n 190 := by
  have raw := checks
  obtain ⟨lvl,ceil,pad,_,sum,cellChecks⟩ := raw
  have lev : (column i).level ≤ 4*(column i).modulusEnd := by omega
  have row := WeightedMarkedBin.spatial theta hn hi lev pad (bracket root)
    (fun r => (cell i r).method.word i r (cell i r).density)
    (fun r hr => WeightedMarkedCell.sound theta hn hA height hi (bracket root)
      (count root hi hr checks densities) _ (cellChecks ⟨r,hr⟩).1)
  rw [show AdaptiveMarkedSpatial.spatialWord (WeightedMarkedBin.capWord i) (column i).modulusEnd
    (fun r => (cell i r).method.word i r (cell i r).density) = spatial i from sum, lvl] at row
  exact row

end
end OppermannP2.WeightedFirstMarked
