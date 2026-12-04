import OppermannP2.Analytic.AdaptiveD9LocalMass
import OppermannP2.Analytic.AdaptiveD9RepricedColumns

/-! Price the first sixteen analytic markers via the sharper local D4
bound, using the same certified Rosser levels and spatial words. -/

namespace OppermannP2.AdaptiveD9LocalColumns

open Finset LegendreP2
open LegendreP2.BlockSieve (V V_pos)
open LegendreP2.DyadicPrimeMass (Theta4 boundary)
open ExplicitPrimeEstimates (ThetaRoot)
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

private def rootWord (Y lo hi e : ℕ) : ℕ :=
  profileProduct (AdaptiveD9LocalMass.weightedUpper scale lo hi (4*Y)) (scale+e)

noncomputable def harmonic (Y : ℕ) (data : Array WeightedFirstMarkedData.Column) (i : ℕ) : ℕ :=
  if i ≤ 62 then
    rootWord Y (FineD9.markedBitLo 190 i) (FineD9.markedBitHi Y i)
      (read AdaptivePackedWideError.row190 true (column data i).level ⌈/⌉ 32)
  else AdaptiveD9RepricedColumns.harmonic Y data i

private theorem root_bill (root : ThetaRoot) {Y lo hi e : ℕ}
    (alo : 752 ≤ lo) (bhi : hi ≤ 1008)
    (ordered : lo < hi) (span : hi ≤ lo+16) (minLog : 26 ≤ 69*lo/1600) (cutoff : hi ≤ 4*Y) :
    (∑ p ∈ FinePrimeMass.block lo hi, weight Y p/(p:ℝ)) * (1+profileValue e)
      ≤ profileValue (rootWord Y lo hi e) := by
  have words : profileValue (scale+e) = 1+profileValue e := by
    unfold profileValue
    rw [Nat.cast_add,add_div]
    norm_num [scale]
  have mass := AdaptiveD9LocalMass.rounded_mark_block_score root (by decide : 0 < scale)
    alo bhi ordered span minLog cutoff
  have reciprocals : (∑ p ∈ FinePrimeMass.block lo hi, weight Y p/(p:ℝ)) ≤
      profileValue (AdaptiveD9LocalMass.weightedUpper scale lo hi (4*Y)) := by
    unfold profileValue
    rw [show (2:ℝ)^43 = (scale:ℝ) by norm_num [scale]]
    apply (le_div_iff₀ (by norm_num [scale] : (0:ℝ) < scale)).mpr
    simpa only [mul_comm, weight] using mass
  rw [←words]
  apply le_trans _ (profileProduct_sound _ _)
  exact mul_le_mul_of_nonneg_right reciprocals (by unfold profileValue; positivity)

private theorem cofactor_word (n A : ℕ) {Y lo hi j e spatial H : ℕ}
    (ypos : 0 < Y) (small : 16 < lo) (ordered : lo < hi) (cutoff : hi ≤ 4*Y)
    (bill : (∑ p ∈ FinePrimeMass.block lo hi, weight Y p/(p:ℝ)) * (1+profileValue e) ≤ profileValue H)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows)
    (relative : AdaptiveSupport.harmonic (rows true j) - V (quarterPrefix 190) ≤
      V (quarterPrefix 190) * profileValue e)
    (rect : |halfTentRectangle n A (FinePrimeMass.block lo hi) (AdaptiveWindow.moduli (rows true j))
      (weight Y) AdaptiveWindow.sign| ≤ profileValue spatial * halfTableVolume n 190) :
    (scale:ℝ) * (∑ p ∈ FinePrimeMass.block lo hi,
      max 0 ((Y:ℝ)-SievePointwise.score p) * SieveMass.cofactorMass n A p (boundary 190)) ≤
      ((H + spatial : ℕ):ℝ)*Y*halfTableVolume n 190 := by
  have yr : (0:ℝ) < Y := Nat.cast_pos.mpr ypos
  let P := FinePrimeMass.block lo hi
  let W := halfTableVolume n 190
  let m := ∑ p ∈ P, weight Y p/(p:ℝ)
  let g := ∑ p ∈ P, weight Y p * SieveMass.cofactorMass n A p (boundary 190)
  have score {p : ℕ} (hp : p ∈ P) : SievePointwise.score p ≤ Y := by
    have h := FineD9.block_score small ordered.le hp
    have hiR : (hi:ℝ) ≤ 4*Y := by exact_mod_cast cutoff
    linarith only [h,hiR]
  have weightNonneg {p : ℕ} (hp : p ∈ P) : 0 ≤ weight Y p := by
    unfold weight
    exact sub_nonneg.mpr ((div_le_one yr).mpr (score hp))
  have wk : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _)
    (V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)).le
  have bound := AdaptiveWindow.weighted_cofactor_error (z := boundary 190) n A j true P (weight Y)
    (fun _ hp => weightNonneg hp) brackets
    (by simpa only [AdaptiveBracket.direction, ite_true, one_mul, HalfTable.quarterPrefix] using relative)
  simp only [AdaptiveBracket.direction, ite_true, one_mul] at bound
  change g - (halfRadius n : ℝ)*m*V (quarterPrefix 190) ≤
    (halfRadius n : ℝ)*m*V (quarterPrefix 190)*profileValue e + _ at bound
  have raw : g ≤ W * (m*(1+profileValue e)) + profileValue spatial * W := by
    have next := bound.trans (add_le_add le_rfl rect)
    unfold W halfTableVolume
    unfold W halfTableVolume at next
    linarith only [next]
  have priced := raw.trans (add_le_add
    (mul_le_mul_of_nonneg_left bill wk) le_rfl)
  let fee (p : ℕ) := max 0 ((Y:ℝ)-SievePointwise.score p) *
    SieveMass.cofactorMass n A p (boundary 190)
  have chargeEq (p : ℕ) (hp : p ∈ P) :
      fee p = Y*(weight Y p * SieveMass.cofactorMass n A p (boundary 190)) := by
    unfold fee
    rw [max_eq_right (sub_nonneg.mpr (score hp)), ←mul_assoc]
    unfold weight
    field_simp [yr.ne']
  change (scale:ℝ) * (∑ p ∈ P, fee p) ≤ _
  calc
    _ = (scale:ℝ)*Y*g := by
      rw [mul_assoc]
      apply congrArg (fun x : ℝ => (scale:ℝ)*x)
      unfold g
      rw [mul_sum]
      exact sum_congr rfl chargeEq
    _ ≤ (scale:ℝ)*Y*(W*profileValue (H) + profileValue spatial*W) :=
      mul_le_mul_of_nonneg_left priced (by positivity)
    _ = _ := by
      change _ = ((H + spatial : ℕ):ℝ)*Y*W
      rw [Nat.cast_add]
      unfold profileValue
      norm_num [scale]
      ring

/-- All low-marker improvement comes from the local harmonic term.
The packed support and the D5–D7 prices retain the same checks. -/
theorem marker (theta : Theta4) (root : ThetaRoot) {n A a Y i : ℕ}
    {data : Array WeightedFirstMarkedData.Column}
    (height : 2^a ≤ (n^2+2*n)^4) (amin : 1956 ≤ a) (hy : 955 ≤ Y)
    (hA : A=n^2 ∨ A=n*(n+1)) (hi : i ∈ Ico 47 218) (checked : Checked a Y data i) :
    MarkerBound Y n A i (harmonic Y data i + spatial data i) := by
  by_cases near : i ≤ 62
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
    have lo : 752 ≤ FineD9.markedBitLo 190 i := by unfold FineD9.markedBitLo; omega
    have top : FineD9.markedBitHi Y i ≤ 1008 := by unfold FineD9.markedBitHi; omega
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
    rw [ite_eq_left near]
    exact cofactor_word n A (by omega) (by omega) ordered cutoff
      (root_bill root lo top ordered span logLower cutoff) bracket relative bounds
  · simpa only [harmonic, ite_eq_right near] using
      AdaptiveD9RepricedColumns.marker theta root height amin hy hA hi checked

end
end OppermannP2.AdaptiveD9LocalColumns
