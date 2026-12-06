import OppermannP2.Analytic.ScoreSievePhysical
import OppermannP2.Analytic.ScoreSieveShiftedCaps
import Mathlib.Algebra.BigOperators.Intervals

/-! Average the physical signed sieve over a common triangular shift.
The scalar harmonic term and the discrepancy use exactly the same caps. -/

namespace OppermannP2.ScoreSieveShiftedMass

open Finset Real LegendreP2.NestedWeights TentTailCount
open ScoreSieveAverage ScoreSieveFirstLayer ScoreSieveLevels ScoreSievePhysical
open EulerScoreLaw
open private average_add from OppermannP2.Analytic.ScoreSieveAverage

noncomputable section

def shiftWidth (L : ℝ) : ℕ := ⌊L⌋₊ + 1

def triangularMean (W : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ u ∈ range W, ∑ v ∈ range W, f (u+v)) / (W:ℝ)^2

theorem mean_const {W : ℕ} (hW : 0 < W) (c : ℝ) :
    triangularMean W (fun _ => c) = c := by
  have wn : (W:ℝ) ≠ 0 := by positivity
  simp only [triangularMean, sum_const, card_range, nsmul_eq_mul]
  field_simp

theorem mean_add (W : ℕ) (f g : ℕ → ℝ) :
    triangularMean W (fun s => f s + g s) = triangularMean W f + triangularMean W g := by
  simp only [triangularMean, sum_add_distrib, add_div]

theorem mean_sub (W : ℕ) (f g : ℕ → ℝ) :
    triangularMean W (fun s => f s - g s) = triangularMean W f - triangularMean W g := by
  simp only [triangularMean, sum_sub_distrib, sub_div]

theorem mean_mul (W : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    triangularMean W (fun s => c * f s) = c * triangularMean W f := by
  unfold triangularMean
  simp_rw [← Finset.mul_sum]
  ring

theorem mean_mono {W : ℕ} {f g : ℕ → ℝ}
    (leq : ∀ u < W, ∀ v < W, f (u+v) ≤ g (u+v)) :
    triangularMean W f ≤ triangularMean W g := by
  unfold triangularMean
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun u hu => sum_le_sum fun v hv => leq u (mem_range.mp hu) v (mem_range.mp hv))
    (sq_nonneg _)

private theorem sum_shift (W : ℕ) :
    (∑ u ∈ range W, ∑ v ∈ range W, (u+v:ℕ)) = W^2*(W-1) := by
  have double := Finset.sum_range_id_mul_two W
  have inner (u : ℕ) : (∑ v ∈ range W, (u+v)) = W*u + (∑ v ∈ range W, v) := by
    rw [Finset.sum_add_distrib]
    simp
  simp_rw [inner]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, card_range, nsmul_eq_mul, Nat.cast_id]
  rw [← Finset.mul_sum]
  calc
    _ = W * ((∑ v ∈ range W, v)*2) := by ring
    _ = W^2*(W-1) := by rw [double]; ring

/-- The loss in level is at most half the maximum displacement on average. -/
theorem mean_level_loss {L : ℝ} (hL : 0 < L) :
    triangularMean (shiftWidth L) (fun s => delta * (s:ℝ) / L) ≤ 1/2000 := by
  have wpos : 0 < shiftWidth L := by simp [shiftWidth]
  have wn : (shiftWidth L:ℝ) ≠ 0 := by positivity
  have sums : (∑ u ∈ range (shiftWidth L), ∑ v ∈ range (shiftWidth L), ((u+v:ℕ):ℝ)) =
      (shiftWidth L:ℝ)^2 * ((shiftWidth L - 1:ℕ):ℝ) := by exact_mod_cast sum_shift (shiftWidth L)
  have avg : triangularMean (shiftWidth L) (fun s => delta * (s:ℝ) / L) =
      (delta / L) * ((shiftWidth L - 1:ℕ):ℝ) := by
    simp_rw [mul_div_right_comm]
    rw [mean_mul]
    congr 1
    unfold triangularMean
    rw [sums]
    field_simp
  rw [avg]
  simp only [shiftWidth, Nat.add_sub_cancel]
  apply (mul_le_mul_of_nonneg_left (Nat.floor_le hL.le) (by positivity : 0 ≤ delta / L)).trans_eq
  field_simp

def harmonic (n s : ℕ) : ℝ :=
  let L := logReference n
  harmonicAt n (base L - s) (fun p => marked L p - s)

def residue (n A B s : ℕ) (terminal : ℕ → ℤ) : ℝ :=
  let L := logReference n
  remainderAt n A B (base L - s) (fun p => marked L p - s) terminal

/-- A lower bound on the averaged harmonic term and an upper bound on
the averaged spatial error are sufficient for the signed physical mass. -/
theorem mass_of_averaged_bounds {n A B : ℕ} (lp : 0 < logReference n) (hz : 3 ≤ cutoff n)
    {main error : ℝ}
    (hmain : main ≤ triangularMean (shiftWidth (logReference n)) (harmonic n))
    (herror : -(halfRadius (B-A) * Volume.sieveVolume (cutoff n) * error) ≤
      triangularMean (shiftWidth (logReference n)) (fun s =>
        average law (primesBelow (cutoff n)) (residue n A B s))) :
    (main-error) * (halfRadius (B-A) * Volume.sieveVolume (cutoff n)) ≤ signedMass n A B := by
  let L := logReference n
  let ps := primesBelow (cutoff n)
  let W := shiftWidth L
  let C (s : ℕ) := combinedAt n A B (base L - s) (fun p => marked L p - s)
  let rV : ℝ := halfRadius (B-A) * Volume.sieveVolume (cutoff n)
  let E (s : ℕ) := average law ps (residue n A B s)
  have primes := primesBelow_spec (cutoff n)
  have wpos : 0 < W := by simp [W,shiftWidth]
  have nonneg (p : ℕ) (hp : p ∈ ps) (entry : ℤ × ℝ) (hm : entry ∈ law p) :
      0 ≤ entry.2 :=
    law_nonneg (by have := ((primes.complete p).mp hp).2.1; omega) hm
  have individual (s : ℕ) : average law ps (C s) ≤ signedMass n A B := by
    rw [← average_const primes.normalized (signedMass n A B)]
    exact average_mono primes.nodup nonneg (fun terminal _ =>
      combined_at_le lp hz (base L - s) (fun p => marked L p - s) terminal)
  have budget : triangularMean W (fun s => average law ps (C s)) ≤ signedMass n A B := by
    rw [← mean_const wpos (signedMass n A B)]
    exact mean_mono (fun u _ v _ => individual (u+v))
  have expand (s : ℕ) : average law ps (C s) = rV * harmonic n s + E s :=
    combined_average_at hz (base L - s) (fun p => marked L p - s)
  simp_rw [expand] at budget
  rw [mean_add, mean_mul] at budget
  have rVN : 0 ≤ rV := mul_nonneg (Nat.cast_nonneg _) (Volume.sieveVolume_pos _).le
  have mainBound := mul_le_mul_of_nonneg_left hmain rVN
  change (main-error)*rV ≤ signedMass n A B
  rw [sub_mul]
  change -(rV*error) ≤ triangularMean W E at herror
  linarith only [budget, mainBound, herror]

#print axioms mean_level_loss
#print axioms mass_of_averaged_bounds

end
end OppermannP2.ScoreSieveShiftedMass
