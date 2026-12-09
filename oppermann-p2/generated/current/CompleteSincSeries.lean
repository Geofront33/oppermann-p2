import CompleteSincCorrelation
import OppermannP2.Analytic.ScoreSieveOddTent

/-! Relate the normalized complete kernel to the original odd-divisor
discrepancy, with the actual column gate still inside the sum. -/

namespace OppermannP2.CompleteSincCorrelation

open Finset Real LegendreP2.Bilinear SincSecondMode
open scoped ComplexConjugate

noncomputable section

def gatedDiscrepancy (width A : ℕ) (I S : Finset ℕ) (a b : ℕ → ℂ) (stop : ℕ → ℕ) : ℂ :=
  ∑ j ∈ I, ∑ d ∈ S, if j < stop d then a j*b d *
    (ScoreSieveOddTent.discrepancy width A ((2*j+1)*d):ℂ) else 0

def gatedMode (t r : ℝ) (I S : Finset ℕ) (a b : ℕ → ℂ) (stop : ℕ → ℕ) (k : ℤ) : ℂ :=
  ∑ j ∈ I, (a j/(oddCoordinate j:ℂ)) * ∑ d ∈ S, if j < stop d then
    b d/(d:ℂ)*conj (phase ((k:ℝ)/2))*cellMode t r k d j else 0

theorem odd_mode_normalized {r d : ℕ} (rp : 0 < r) (dp : 0 < d) (A j : ℕ) (k : ℤ) :
    halfTentHighMode r (2*((2*j+1)*d)) ((A:ℝ)+r) k =
      ((r:ℝ)/2/oddCoordinate j/(d:ℝ):ℝ)*cellMode (((A:ℝ)+r)/2) r k d j := by
  by_cases hz : k = 0
  · simp [hz,halfTentHighMode,cellMode,normalizedMode,sincSquare]
  · have mp : (0:ℝ) < oddCoordinate j := by unfold oddCoordinate; positivity
    have dr : (0:ℝ) < d := Nat.cast_pos.mpr dp
    rw [normalizedMode_eq_fourier rp (by positivity) _ hz]
    have divCenter : (k:ℝ)*(((A:ℝ)+r)/((2*((2*j+1)*d):ℕ):ℝ)) =
        (((A:ℝ)+r)/2)*((k:ℝ)/d)/oddCoordinate j := by
      unfold oddCoordinate
      push_cast
      field_simp
    have divRadius : (k:ℝ)*r/((2*((2*j+1)*d):ℕ):ℝ) =
        ((r:ℝ)/2)*((k:ℝ)/d)/oddCoordinate j := by
      unfold oddCoordinate
      push_cast
      field_simp
    rw [divCenter,divRadius]
    unfold cellMode
    simp only [Int.cast_natCast]
    congr 1
    push_cast
    unfold oddCoordinate
    push_cast
    field_simp

theorem gated_mode_as_original {r : ℕ} (rp : 0 < r) (A : ℕ) (I S : Finset ℕ)
    (a b : ℕ → ℂ) (stop : ℕ → ℕ) (short : ∀ d ∈ S, 0 < d) (k : ℤ) :
    ((r:ℝ)/2:ℝ)*gatedMode (((A:ℝ)+r)/2) r I S a b stop k =
      ∑ j ∈ I, ∑ d ∈ S, if j < stop d then (a j*b d)*
        (conj (phase ((k:ℝ)/2))*halfTentHighMode r (2*((2*j+1)*d)) ((A:ℝ)+r) k) else 0 := by
  unfold gatedMode
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [←mul_assoc,mul_sum]
  apply sum_congr rfl
  intro d hd
  by_cases active : j < stop d
  · simp only [ite_eq_left active]
    rw [odd_mode_normalized rp (short d hd) A j k]
    push_cast
    ring
  · simp [active]

theorem gated_series {width A : ℕ} (wide : 2 ≤ width) (I S : Finset ℕ) (a b : ℕ → ℂ)
    (stop : ℕ → ℕ) (short : ∀ d ∈ S, 0 < d ∧ Odd d)
    (fits : ∀ j ∈ I, ∀ d ∈ S, (2*j+1)*d ≤ A) :
    let r := halfRadius width
    let t := ((A:ℝ)+r)/2
    HasSum (fun k : ℤ => ((r:ℝ)/2:ℝ) * gatedMode t r I S a b stop k)
      (gatedDiscrepancy width A I S a b stop) := by
  intro r t
  have rp : 0 < r := by unfold r halfRadius; omega
  let mode (j d : ℕ) (k : ℤ) := if j < stop d then
    (a j*b d)*(conj (phase ((k:ℝ)/2))*halfTentHighMode r (2*((2*j+1)*d)) ((A:ℝ)+r) k) else 0
  have series : HasSum (fun k : ℤ => ∑ j ∈ I, ∑ d ∈ S, mode j d k)
      (gatedDiscrepancy width A I S a b stop) := by
    unfold gatedDiscrepancy
    apply hasSum_sum
    intro j hj
    apply hasSum_sum
    intro d hd
    by_cases active : j < stop d
    · have odd : Odd ((2*j+1)*d) := (show Odd (2*j+1) from ⟨j,rfl⟩).mul (short d hd).2
      have pos : 0 < (2*j+1)*d := Nat.mul_pos (by omega) (short d hd).1
      simpa only [mode,ite_eq_left active,r] using
        (ScoreSieveOddTent.discrepancy_series wide odd pos (fits j hj d hd)).mul_left (a j*b d)
    · simpa only [mode,ite_eq_right active] using (hasSum_zero : HasSum (fun _ : ℤ => (0:ℂ)) 0)
  convert series using 1
  funext k
  exact gated_mode_as_original rp A I S a b stop (fun d hd => (short d hd).1) k

theorem sum_gated_modes (t r : ℝ) (I S : Finset ℕ) (F : Finset ℤ)
    (a b : ℕ → ℂ) (stop : ℕ → ℕ) :
    (∑ k ∈ F, gatedMode t r I S a b stop k) =
      ∑ j ∈ I, (a j/(oddCoordinate j:ℂ))*∑ q ∈ S ×ˢ F, if j < stop q.1 then
        b q.1/(q.1:ℂ)*conj (phase ((q.2:ℝ)/2))*cellMode t r q.2 q.1 j else 0 := by
  unfold gatedMode
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←mul_sum,sum_comm,sum_product]

#print axioms gated_series
#print axioms sum_gated_modes

end
end OppermannP2.CompleteSincCorrelation
