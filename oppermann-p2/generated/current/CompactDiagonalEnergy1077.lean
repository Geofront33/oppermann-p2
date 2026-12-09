import D9Ray1077Assembly
import SmoothProfileRecurrence
import Batteries.Tactic.OpenPrivate

namespace OppermannP2.CompactDiagonalEnergy1077

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open TailHeight (height2 height2_log)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes (ordinarySet markCoefficient)
open ScoreSievePhysicalPackets (mark columnWord)
open ScoreSievePhysical (markedPrimes mem_markedPrimes markWeight markWeight_bounds)
open ShiftedTailTransport (witnessedTailColsAt tailColsAt)
open ActualMarkedIdentityBox (guardedEnergy guardedEnergy_le)
open CompactDiagonalGeometry1077
open SmoothProfileRecurrence (profile square1077 harmonic1077)
open private long_read_at from ShiftedTailTransport
open private mark_dvd from OccupiedNarrowBandEnergy
open scoped Classical

noncomputable section

def columns (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) : Finset ℕ :=
  (D9Ray1077Assembly.witnessedLow n terminal k).filter (fun m => columnWord n m ≠ [])

def plainColumns (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) : Finset ℕ :=
  (columns n terminal k).filter (fun m => mark n m = 1)

def markedColumns (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) : Finset ℕ :=
  (columns n terminal k).filter (fun m => mark n m ≠ 1)

theorem columns_witnessed {n m : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (hm : m ∈ columns n terminal k) :
    m ∈ witnessedTailColsAt n 0.4444 terminal k false := by
  obtain ⟨low, nonempty⟩ := mem_filter.mp hm
  have w := D9Ray1077Assembly.witnessed_low_subset n terminal k low
  obtain ⟨col, witness⟩ := mem_inter.mp w
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp col).1, Or.inr nonempty⟩, witness⟩

theorem columns_mark_cap {n m : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (hm : m ∈ columns n terminal k) :
    log (mark n m : ℝ) ≤ 0.4*logReference n :=
  (mem_filter.mp (mem_filter.mp hm).1).2

private def pool (n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.biUnion fun m => (m/mark n m).primeFactors

private theorem pool_support {n : ℕ} {k : Cell} {terminal : ℕ → ℤ} {A : Finset ℕ}
    {areaUpper : ℝ} (height : 1077 ≤ height2 n)
    (area : (k.1 : ℝ)+k.2 ≤ areaUpper*height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (sub : A ⊆ columns n terminal k) :
    ∀ p ∈ pool n A, p.Prime ∧ Odd p ∧ (p : ℝ) ≤ exp (smoothEnd areaUpper*logReference n) := by
  intro p hp
  obtain ⟨m, hm, factor⟩ := mem_biUnion.mp hp
  exact marked_quotient_factor height area large choices (columns_witnessed (sub hm)) factor

private theorem smooth_log_anchor {n : ℕ} (height : 1077 ≤ height2 n) (a : ℝ) :
    0.044*(1077*0.6931471803 : ℝ) ≤ log (exp (smoothEnd a*logReference n)) := by
  have floor := height_floor height
  rw [log_exp]
  exact mul_le_mul (le_max_left _ _) floor (by norm_num) ((by norm_num : (0 : ℝ) ≤ 0.044).trans (le_max_left _ _))

theorem plain_energy {n : ℕ} {k : Cell} {terminal : ℕ → ℤ} {A : Finset ℕ}
    {areaUpper left : ℝ} (height : 1077 ≤ height2 n)
    (area : (k.1 : ℝ)+k.2 ≤ areaUpper*height2 n)
    (left0 : 0 ≤ left) (long : left*height2 n ≤ (k.1 : ℝ)) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (sub : A ⊆ columns n terminal k) (mode : ∀ m ∈ A, mark n m = 1) :
    4*((2^k.1 : ℕ) : ℝ)*guardedEnergy n 0.4444 A ≤
      (0.896 : ℝ)^2*profile square1077 ⌊32*left/smoothEnd areaUpper⌋₊ := by
  let M := ((2^k.1 : ℕ) : ℝ)
  let T := exp (smoothEnd areaUpper*logReference n)
  have Mpos : 0 < M := by unfold M; positivity
  obtain ⟨t47, _, _, mesh⟩ := smooth_geometry height area left0 long
  have primes := pool_support height area large choices sub
  have support : SmoothReciprocalEnergy.Supported (pool n A) A M := by
    intro m hm
    have data := long_read_at large (mem_inter.mp (columns_witnessed (sub hm))).1
    obtain ⟨lo, hi⟩ := mem_Ico.mp data.2.2.1
    refine ⟨by dsimp [M]; exact_mod_cast lo, by dsimp [M]; exact_mod_cast hi,
      data.2.2.2.1, data.1.2, ?_⟩
    intro p hp
    exact mem_biUnion.mpr ⟨m, hm, by simpa only [mode m hm, Nat.div_one] using hp⟩
  have cap := SmoothProfileRecurrence.square_at1077 t47 (smooth_log_anchor height areaUpper)
    (pool n A) primes _ Mpos mesh support
  have energy := guardedEnergy_le n 0.4444 A
  have weight (m : ℕ) (hm : m ∈ A) :
      (|markCoefficient (reference n) (mark n m)|/(m : ℝ))^2 =
        (0.896 : ℝ)^2*(1/(m : ℝ)^2) := by
    rw [mode m hm]
    norm_num [markCoefficient, div_pow]
    ring
  rw [sum_congr rfl weight, ← mul_sum] at energy
  calc
    _ ≤ 4*M*((0.896 : ℝ)^2*(∑ m ∈ A, 1/(m : ℝ)^2)) :=
      mul_le_mul_of_nonneg_left energy (by positivity)
    _ = (0.896 : ℝ)^2*SmoothReciprocalEnergy.energy A M := by
      unfold SmoothReciprocalEnergy.energy
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left cap (sq_nonneg _)

/-- One quotient interval on the actual retained marked columns. The
mark cutoff is already enforced in `columns` and remains independent
of the column comparison boundary. -/
theorem marked_interval {n : ℕ} {k : Cell} {terminal : ℕ → ℤ} {A : Finset ℕ}
    {areaUpper α β : ℝ} {j : ℕ} (height : 1077 ≤ height2 n)
    (area : (k.1 : ℝ)+k.2 ≤ areaUpper*height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (sub : A ⊆ columns n terminal k) (mode : ∀ m ∈ A, mark n m ≠ 1)
    (ordered : α ≤ β) (mesh : (j : ℝ)/32*(smoothEnd areaUpper*logReference n) ≤ α)
    (span : ∀ m ∈ A, α ≤ log ((m/mark n m : ℕ) : ℝ) ∧ log ((m/mark n m : ℕ) : ℝ) ≤ β) :
    let L := logReference n
    let M := ((2^k.1 : ℕ) : ℝ)
    let C := max ((31/250 : ℝ)*L) (log M-β)
    let w := 1-(263/125 : ℝ)*C/L
    4*M*guardedEnergy n 0.4444 A ≤
      (2.004*w^2/C)*(profile harmonic1077 j*(1+(β-α)/2)) := by
  intro L M C w
  let tag := mark n
  let T := exp (smoothEnd areaUpper*L)
  have Lpos : 0 < L := by have := height_floor height; change 0 < logReference n; linarith
  have Mpos : 0 < M := by unfold M; positivity
  obtain ⟨ht, hcut, _, _⟩ := smooth_geometry height area (left := 0) le_rfl
    (by simpa only [zero_mul] using (Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k.1))
  have tp : 1 < T := (by norm_num : (1 : ℝ) < 2^47).trans_le ht
  have hc : 77 ≤ C := hcut.trans (le_max_left _ _)
  have primes := pool_support height area large choices sub
  have data (m : ℕ) (hm : m ∈ A) := long_read_at large (mem_inter.mp (columns_witnessed (sub hm))).1
  have legal (m : ℕ) (hm : m ∈ A) : tag m ∈ markedPrimes L :=
    (mem_insert.mp (data m hm).2.1).resolve_left (mode m hm)
  have support (m : ℕ) (hm : m ∈ A) :
      M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2*M ∧ (tag m).Prime ∧ tag m ∣ m ∧
        C ≤ log (tag m) ∧ |markWeight L (tag m)| ≤ w := by
    obtain ⟨lo, hi⟩ := mem_Ico.mp (data m hm).2.2.1
    have mlo : M ≤ (m : ℝ) := by dsimp [M]; exact_mod_cast lo
    have mhi : (m : ℝ) ≤ 2*M := by dsimp [M]; exact_mod_cast hi.le
    obtain ⟨prime, tagLo, _⟩ := mem_markedPrimes.mp (legal m hm)
    have dvd : tag m ∣ m := mark_dvd n m (data m hm).1.2
    have aPos : (0 : ℝ) < (m/tag m : ℕ) := by
      have h := (marked_quotient_log large (columns_witnessed (sub hm))
        (mode m hm) (columns_mark_cap (sub hm))).1
      exact_mod_cast h
    have product : (tag m : ℝ)*((m/tag m : ℕ) : ℝ) = m := by
      exact_mod_cast Nat.mul_div_cancel' dvd
    have logs : log (tag m : ℝ)+log ((m/tag m : ℕ) : ℝ) = log (m : ℝ) := by
      rw [← log_mul (Nat.cast_ne_zero.mpr prime.ne_zero) aPos.ne', product]
    have tagLow : (31/250 : ℝ)*L ≤ log (tag m : ℝ) := by
      simpa only [log_exp] using log_le_log (exp_pos _) tagLo
    have c_le : C ≤ log (tag m : ℝ) := by
      apply max_le tagLow
      have logM := log_le_log Mpos mlo
      linarith only [logs, logM, (span m hm).2]
    refine ⟨mlo, mhi, prime, dvd, c_le, ?_⟩
    rw [abs_of_pos (markWeight_bounds Lpos (legal m hm)).1]
    change 1-(263/125 : ℝ)*log (tag m : ℝ)/L ≤ 1-(263/125 : ℝ)*C/L
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left c_le (by norm_num)) Lpos.le) _
  have quotient : SmoothHarmonicProfile.Supported (pool n A)
      (MarkedReciprocalEnergy.quotients A tag) (exp α) (exp β) := by
    intro q hq
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hq
    obtain ⟨ap, odd, square, _, _⟩ := marked_quotient_log large (columns_witnessed (sub hm))
      (mode m hm) (columns_mark_cap (sub hm))
    have ar : (0 : ℝ) < (m/tag m : ℕ) := by exact_mod_cast ap
    obtain ⟨lo, hi⟩ := span m hm
    exact ⟨(le_log_iff_exp_le ar).mp lo, (log_le_iff_le_exp ar).mp hi, odd, square,
      fun p hp => mem_biUnion.mpr ⟨m, hm, hp⟩⟩
  have cap := SmoothProfileRecurrence.marked_bound_of_profile Mpos hc CompactThetaCount.theta4
    tag (markWeight L) support (exp_pos α) (exp_le_exp.mpr ordered)
    (by simpa only [T, log_exp, Nat.cast_ofNat] using mesh) quotient
      (SmoothProfileRecurrence.harmonic_at1077 tp (smooth_log_anchor height areaUpper) (pool n A) primes j)
  unfold SmoothHarmonicProfile.normalizedWidth at cap
  rw [log_exp, log_exp] at cap
  have energy := guardedEnergy_le n 0.4444 A
  have weight (m : ℕ) (hm : m ∈ A) :
      (|markCoefficient (reference n) (mark n m)|/(m : ℝ))^2 =
        (markWeight L (tag m)/(m : ℝ))^2 := by
    rw [markCoefficient, ite_eq_right (mode m hm), abs_neg,
      abs_of_pos (markWeight_bounds Lpos (legal m hm)).1]
  rw [sum_congr rfl weight] at energy
  exact (mul_le_mul_of_nonneg_left energy (by positivity : 0 ≤ 4*M)).trans cap

end

end OppermannP2.CompactDiagonalEnergy1077
