import OppermannP2.Analytic.HighMarkedHarmonic
import OppermannP2.Analytic.TailA8NoPsiPackets

/-! The high marked-prime ledger from the integrated A8 coefficients. -/

namespace OppermannP2.HighMarkedHarmonicNoPsi

open Finset LegendreP2 DyadicPrimeMass BrunBudget
open Rosser.Groups (frac)
open Rosser.Groups.VectorWords (Words)
open ScoredSieve (atThreshold relative)
open ScoredSieve.Model (levels)
open HalfTable (quarterPrefix halfTableVolume)
open HighMarkedHarmonic (level)
open HighMarkedRosser (steps weight reciprocal upperModuli harmonicWord)
open private HighMarkedHarmonic.quarter_pow HighMarkedHarmonic.round_relative HighMarkedHarmonic.fit
  from OppermannP2.Analytic.HighMarkedHarmonic

set_option maxRecDepth 60000
set_option maxHeartbeats 0

private theorem reciprocal_of_checked (rh : RiemannHypothesis) (theta : Theta4)
    {v Z : ℕ} (vmax : v ≤ 8192) (small : Z ≤ v)
    {snapshot : Words} (done_ : TailA8Repriced.NoFinitePsi.run v = some snapshot) {j : ℕ} (hj : j < levels) :
    reciprocal Z j ≤ BlockSieve.V (quarterPrefix Z)*
      (1+value (ceilDiv (snapshot.cell levels true j) 32)) := by
  have raw := TailA8Repriced.NoFinitePsi.physical rh theta done_
    vmax (v := v) le_rfl hj true (boundary Z)
  have state_eq : TailA8Repriced.NoFinitePsi.state v = snapshot := by rw [TailA8Repriced.NoFinitePsi.state,done_]; rfl
  rw [HighMarkedHarmonic.threshold_stable small, state_eq] at raw
  have hd := TailA8Upstream.threshold_density (Z := Z) (z := boundary Z) (HighMarkedHarmonic.quarter_pow Z).le
  change Rosser.density ScoredSieve.mass (steps Z) = BlockSieve.V (quarterPrefix Z) at hd
  have pos : 0 < BlockSieve.V (quarterPrefix Z) :=
    BlockSieve.V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)
  have est := raw.trans (HighMarkedHarmonic.round_relative _)
  simp only [relative,Rosser.Groups.error,Rosser.Groups.dir,Rosser.Groups.read,ite_true,one_mul,Rosser.Groups.model] at est
  rw [hd] at est
  change (reciprocal Z j - BlockSieve.V (quarterPrefix Z)) /
    BlockSieve.V (quarterPrefix Z) ≤ value (ceilDiv (snapshot.cell levels true j) 32) at est
  have scaled := (div_le_iff₀ pos).mp est
  rw [mul_add,mul_one]
  linarith only [scaled]

def errorWord (snapshot : Words) (i : ℕ) : ℕ :=
  ceilDiv (snapshot.cell levels true (level i)) 32

def mainWord (snapshot : Words) (i : ℕ) : ℕ :=
  harmonicWord 7062 (16*i) (16*(i+1)) (errorWord snapshot i)

/-- Read one harmonic coefficient from the repriced score-1440 checkpoint. -/
theorem reciprocal_bound (rh : RiemannHypothesis) (theta : Theta4) {snapshot : Words}
    (checked : TailA8Repriced.NoFinitePsi.run 1440=some snapshot) (i : ℕ) :
    reciprocal 1436 (level i) ≤ BlockSieve.V (quarterPrefix 1436)*
      (1+value (errorWord snapshot i)) :=
  reciprocal_of_checked rh theta (by decide : 1440 ≤ 8192) (by decide : 1436 ≤ 1440)
    checked (HighMarkedHarmonic.fit i)

/-- One chosen row combines the checked harmonic word with a spatial
price for the very same Rosser level. -/
theorem one_mark (rh : RiemannHypothesis) (theta : Theta4) {snapshot : Words}
    (checked : TailA8Repriced.NoFinitePsi.run 1440=some snapshot) {n A i spatial : ℕ} (hi : i ∈ Ico 359 1745)
    (rect : |halfTentRectangle n A (upperModuli 1436 (level i))
        (FinePrimeMass.block (16*i) (16*(i+1))) BrunMarkedAdapter.sieveSign (weight 7062)|
      ≤ value spatial * halfTableVolume n 1436) :
    (unit:ℝ)*(∑ p ∈ FinePrimeMass.block (16*i) (16*(i+1)), max 0 ((7062:ℝ)-SievePointwise.score p)*
      SieveMass.cofactorMass n A p (boundary 1436)) ≤
      ((mainWord snapshot i+spatial:ℕ):ℝ)*7062*halfTableVolume n 1436 := by
  obtain ⟨lo,up⟩ := mem_Ico.mp hi
  exact HighMarkedRosser.block_of_words theta (by omega) (by omega) (by omega)
    (by change 16*(i+1) ≤ 4*7062; omega)
    (reciprocal_bound rh theta checked i) rect

/-- The complete harmonic ledger, summed over the 1386 actual prime
bits, with their spatial words as inputs. -/
theorem analytic_marks_of_spatial (rh : RiemannHypothesis) (theta : Theta4) {snapshot : Words}
    (checked : TailA8Repriced.NoFinitePsi.run 1440=some snapshot) {n A : ℕ} (spatial : ℕ → ℕ)
    (rect : ∀ i ∈ Ico 359 1745, |halfTentRectangle n A (upperModuli 1436 (level i))
        (FinePrimeMass.block (16*i) (16*(i+1))) BrunMarkedAdapter.sieveSign (weight 7062)|
      ≤ value (spatial i)*halfTableVolume n 1436) :
    (unit:ℝ)*DyadicBandNoPairs.markMass n A 1436 6980 ≤
      ((∑ i ∈ Ico 359 1745, (mainWord snapshot i+spatial i):ℕ):ℝ)*7062*halfTableVolume n 1436 := by
  let f := fun p => max 0 ((7062:ℝ)-SievePointwise.score p)*
    SieveMass.cofactorMass n A p (boundary 1436)
  change (unit:ℝ)*(∑ p ∈ FinePrimeMass.block (16*359) (16*1745), f p) ≤ _
  have split :
      (∑ p ∈ FinePrimeMass.block (16*359) (16*1745), f p) =
      ∑ i ∈ Ico 359 1745, ∑ p ∈ FinePrimeMass.block (16*i) (16*(i+1)), f p := by
    rw [FineD9.sum_over_bins _ _ (show 16*359 ≤ 16*1745 by decide)]
    have group : ∀ a ∈ Ico (16*359) (16*1745), a/16 ∈ Ico 359 1745 := by
      intro a ha
      have ⟨l,h⟩ := mem_Ico.mp ha
      exact mem_Ico.mpr (by omega)
    rw [← sum_fiberwise_of_maps_to group]
    apply sum_congr rfl
    intro i hi
    obtain ⟨il,iu⟩ := mem_Ico.mp hi
    rw [FineD9.sum_over_bins (16*i) _ (by omega)]
    have fibers : ((Ico (16*359) (16*1745)).filter (fun a => a/16=i)) = Ico (16*i) (16*(i+1)) := by
      ext a
      simp only [mem_filter,mem_Ico]
      omega
    rw [fibers]
  rw [split, mul_sum, Nat.cast_sum, sum_mul, sum_mul]
  exact sum_le_sum (fun i hi => one_mark rh theta checked hi (rect i hi))

#print axioms reciprocal_bound
#print axioms analytic_marks_of_spatial

end OppermannP2.HighMarkedHarmonicNoPsi
