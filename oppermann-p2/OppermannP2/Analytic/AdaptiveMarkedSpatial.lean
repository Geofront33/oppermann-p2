import OppermannP2.Analytic.AdaptiveMarkedHarmonic
import OppermannP2.Analytic.BrunLedger

/-! Sum certified D5, D6, or D7 cells over a marked rectangle after applying
one half-volume normalizer and one bound on its prime weight. -/

namespace OppermannP2.AdaptiveMarkedSpatial

open Finset Real LegendreP2 BrunBudget
open LegendreP2.BlockSieve (V V_pos)
open LegendreP2.DyadicPrimeMass (Theta4)
open HalfTable (halfTableVolume quarterPrefix)
open AdaptiveWords (profileValue)

noncomputable section

/-- Upward-rounded half-volume normalization for the first D9 row. -/
def normWord : ℕ := fractionWord (248*190) 400

def spatialWord (capWord capLength : ℕ) (cell : ℕ → ℕ) : ℕ :=
  productWord capWord (∑ r ∈ range capLength, productWord normWord (cell r))

/-- A rectangle with a certified word for every modulus bit. Each bit uses
its own discrepancy estimate relative to the same `√X`. -/
theorem spatial_of_cells (theta : Theta4) {n A q capWord : ℕ} (hn : 1999 ≤ n)
    (P D : Finset ℕ) (w c : ℕ → ℝ) {cap : ℝ} (capPos : 0 < cap) (capBound : cap ≤ value capWord)
    (covered : ∀ d ∈ D, d.log2 < q) (cell : ℕ → ℕ)
    (bounds : ∀ r < q,
      |halfTentRectangle n A (D.filter fun d => d.log2=r) P c (fun p => w p/cap)| /
        sqrt ((n:ℝ)^2+2*n) ≤ value (cell r)) :
    |halfTentRectangle n A P D w c| ≤ profileValue (spatialWord capWord q cell) * halfTableVolume n 190 := by
  let S := sqrt ((n:ℝ)^2+2*n)
  let W := halfTableVolume n 190
  let R (r : ℕ) := halfTentRectangle n A (D.filter fun d => d.log2=r) P c (fun p => w p/cap)
  have hnPos : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have sp : 0 < S := by dsimp [S]; positivity
  have vol : 0 ≤ W := by
    unfold W halfTableVolume
    exact mul_nonneg (Nat.cast_nonneg _) (V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)).le
  have rn : (31:ℝ)/50*190 ≤ value normWord := by
    unfold normWord
    rw [show (31:ℝ)/50*190 = ((248*190:ℕ):ℝ)/400 by norm_num]
    exact fractionWord_sound (248*190) 400 (by decide)
  have normalize : S ≤ value normWord * W := by
    have root := ExplicitPrimeEstimates.half_normalization (n:=n) (Z:=190) theta hn (by decide)
    change sqrt (((n^2+2*n:ℕ):ℝ)) ≤ (31:ℝ)/50*190*halfTableVolume n 190 at root
    simpa only [S,W,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      root.trans (mul_le_mul_of_nonneg_right rn vol)
  have norm_cells (r : ℕ) (hr : r ∈ range q) :
      |R r| ≤ value (productWord normWord (cell r))*W := by
    have bound := (div_le_iff₀ sp).mp (bounds r (mem_range.mp hr))
    have pos : 0 ≤ value (cell r) := by unfold value; positivity
    calc
      _ ≤ value (cell r)*S := bound
      _ ≤ value (cell r)*(value normWord*W) := mul_le_mul_of_nonneg_left normalize pos
      _ = (value normWord*value (cell r))*W := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (productWord_sound _ _) vol
  have sum_bound : |∑ r ∈ range q, R r| ≤
      value (∑ r ∈ range q, productWord normWord (cell r))*W := by
    apply (abs_sum_le_sum_abs ..).trans
    simpa only [←sum_mul,value,Nat.cast_sum,sum_div] using sum_le_sum norm_cells
  have partition : (∑ r ∈ range q, R r) =
      halfTentRectangle n A D P c (fun p => w p/cap) :=
    BrunLedger.modulus_partition n A D P (range q) c (fun p => w p/cap)
      (fun d hd => mem_range.mpr (covered d hd))
  have convert : halfTentRectangle n A P D w c =
      cap*halfTentRectangle n A D P c (fun p => w p/cap) := by
    unfold halfTentRectangle
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro d _
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    rw [mul_comm p d]
    field_simp [capPos.ne']
  have values : profileValue (spatialWord capWord q cell) = value (spatialWord capWord q cell) := by
    simp only [profileValue,value,unit,Nat.cast_pow,Nat.cast_ofNat]
  rw [values, convert, ←partition, abs_mul, abs_of_pos capPos]
  apply (mul_le_mul_of_nonneg_left sum_bound capPos.le).trans
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ vol
  apply le_trans _ (productWord_sound capWord _)
  exact mul_le_mul_of_nonneg_right capBound (by unfold value; positivity)

end
end OppermannP2.AdaptiveMarkedSpatial
