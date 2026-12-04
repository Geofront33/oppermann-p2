import LegendreP2.GreavesPacket
import OppermannP2.SieveMass

/-! Actual half-window Greaves deductions. The pointwise packet inequality
is the LegendreP2 Greaves inequality. The sums and their normalization use
the Oppermann half window and its integer radius. -/

namespace OppermannP2.HalfGreaves

open Finset SievePointwise
open LegendreP2.Greaves (alpha charge deductions packetFactor)
open LegendreP2.FiniteTriangle (up_real)

noncomputable section

def peakWeight (n a m : ℕ) : ℝ := 2 * halfTent n a m

def packetRate (Y c w : ℕ) : ℝ :=
  ((Y - c + 256 - w : ℕ) : ℝ) / (Y - c : ℕ)

/-- With the cutoffs used in the half-interval replay, the clamped Greaves
retention coefficient is the stated rational block coefficient. -/
theorem alpha_256 {Y c w : ℕ} (hc : c < Y) (hw : 256 ≤ w)
    (hcut : w ≤ Y - c + 256) :
    alpha 256 Y c w = packetRate Y c w := by
  have den : ((Y - c : ℕ) : ℝ) = (Y : ℝ) - c := Nat.cast_sub hc.le
  have hd : (0 : ℝ) < (Y : ℝ) - c := by
    rw [← den]
    exact_mod_cast Nat.sub_pos_of_lt hc
  have hw' : (256 : ℝ) ≤ w := by exact_mod_cast hw
  have hcut' : (w : ℝ) ≤ (Y : ℝ) - c + 256 := by
    rw [← den]
    exact_mod_cast hcut
  have hn : 0 ≤ ((w : ℝ) - 256) / ((Y : ℝ) - c) :=
    div_nonneg (sub_nonneg.mpr hw') hd.le
  have hle : ((w : ℝ) - 256) / ((Y : ℝ) - c) ≤ 1 :=
    (div_le_one hd).mpr (by linarith)
  rw [alpha, min_eq_right (by linarith : 1 - ((w : ℝ) - 256) / (Y - c) ≤ 1),
    max_eq_right (sub_nonneg.mpr hle), packetRate]
  push_cast [Nat.cast_sub hcut, den]
  rw [sub_div]
  field_simp
  ring

/-- Exact integer upper scores for the one-128th binary-logarithm grid. -/
theorem score_le_iff_pow_le {m v : ℕ} (hm : 0 < m) :
    LegendreP2.Greaves.score m ≤ v ↔ m ^ 128 ≤ 2 ^ v := by
  unfold LegendreP2.Greaves.score
  rw [← show Real.logb 2 ((m:ℝ)^128) = 128 * Real.logb 2 (m:ℝ) by norm_num [Real.logb_pow],
    Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
  norm_cast

def markedPrimes (n a : ℕ) (z Y : ℝ) : Finset ℕ :=
  (SieveMass.marks n a z).filter (fun p : ℕ => LegendreP2.Greaves.score p < Y)

/-- Weighted multiples on the physical positive support, with the rough
condition already enforced. -/
def weightedMultiples (n a p : ℕ) (z : ℝ) (w : ℕ → ℝ) : ℝ := by
  classical
  exact ∑ m ∈ halfSupport n a z, if p ∣ m then peakWeight n a m * w m else 0

def fee (n a p : ℕ) (z Y : ℝ) : ℝ :=
  weightedMultiples n a p z
    (fun m => charge m.primeFactors (fun q => LegendreP2.Greaves.score q) 256 Y p)

/-- Exchange the actual half-tent divisor sum and marked-prime sum. -/
theorem sum_fee (n a : ℕ) (z Y : ℝ) :
    (∑ m ∈ halfSupport n a z, peakWeight n a m * deductions 256 Y m) =
      ∑ p ∈ markedPrimes n a z Y, fee n a p z Y := by
  classical
  simp only [fee, weightedMultiples]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  obtain ⟨inside, rough⟩ := mem_halfSupport.mp hm
  have mn := Nat.ne_zero_of_lt inside.1
  have restrict : m.primeFactors.filter (fun p : ℕ => LegendreP2.Greaves.score p < Y) =
      (markedPrimes n a z Y).filter (· ∣ m) := by
    apply Finset.ext
    intro p
    simp only [markedPrimes, SieveMass.marks, mem_filter, mem_range, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, hdiv, _⟩, hs⟩
      exact ⟨⟨⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero mn) hdiv).trans_lt inside.2,
        hp, rough p hp hdiv⟩, hs⟩, hdiv⟩
    · rintro ⟨⟨⟨_, hp, _⟩, hs⟩, hdiv⟩
      exact ⟨⟨hp, hdiv, mn⟩, hs⟩
  rw [deductions, mul_sum]
  calc
    _ = ∑ p ∈ m.primeFactors.filter (fun p : ℕ => LegendreP2.Greaves.score p < Y),
        peakWeight n a m * charge m.primeFactors (fun q => LegendreP2.Greaves.score q) 256 Y p := by
      rw [sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases hs : LegendreP2.Greaves.score p < Y <;> simp [charge, hs]
    _ = _ := by rw [restrict, sum_filter]

theorem peak_nonneg (n a m : ℕ) : 0 ≤ peakWeight n a m := by
  unfold peakWeight halfTent
  exact mul_nonneg (by norm_num) (le_max_left _ _)

def normalizedPacket (Q n a p : ℕ) (z : ℝ) (B : Finset ℕ) (rate : ℕ → ℝ) : ℝ :=
  (p : ℝ) * ((Q : ℝ) / (2 * halfRadius n : ℕ)) *
    weightedMultiples n a p z (packetFactor B rate)

/-- A certified upper word for a damped half-window marked modulus produces
the exact outward-rounded cell price used by the Greaves replay. The
packet's endpoint is `c`, and `w q` is the endpoint of the block containing
`q`. The integer scores ensure every such prime is strictly before `p`. -/
theorem fee_packet {Q n a p k Y c cap : ℕ} {z : ℝ}
    {B : Finset ℕ} {w : ℕ → ℕ}
    (hz : 0 < z) (rough : (256 : ℝ) ≤ LegendreP2.Greaves.score z)
    (lo : (k : ℝ) ≤ LegendreP2.Greaves.score p)
    (hi : LegendreP2.Greaves.score p ≤ c) (cy : c < Y)
    (prime : ∀ q ∈ B, q.Prime) (odd : ∀ q ∈ B, q ≠ 2)
    (height : ∀ q ∈ B, q ^ 128 ≤ 2 ^ (w q))
    (cut : ∀ q ∈ B, w q ≤ k ∧ 256 ≤ w q ∧ w q ≤ Y - c + 256)
    (markLo : 2 ^ k ≤ p ^ 128)
    (table : normalizedPacket Q n a p z B (fun q => packetRate Y c (w q)) ≤ cap) :
    (p : ℝ) * ((Q : ℝ) / (2 * halfRadius n : ℕ)) * fee n a p z Y / Y ≤
      LegendreP2.Elementary.up ((Y - k) * cap) Y := by
  let rate := fun q => packetRate Y c (w q)
  have hb : (0 : ℝ) ≤ (p : ℝ) * ((Q : ℝ) / (2 * halfRadius n : ℕ)) := by positivity
  have cy' : (c : ℝ) < Y := by exact_mod_cast cy
  have ky : k ≤ Y := by exact_mod_cast lo.trans (hi.trans cy'.le)
  have cmp : fee n a p z Y ≤ ((Y : ℝ) - k) *
      weightedMultiples n a p z (packetFactor B rate) := by
    unfold fee weightedMultiples
    rw [mul_sum]
    apply sum_le_sum
    intro m hm
    by_cases hd : p ∣ m
    · simp only [ite_eq_left hd]
      obtain ⟨inside, hr⟩ := mem_halfSupport.mp hm
      have rr (q) (hq : q ∈ m.primeFactors) : (256 : ℝ) ≤ LegendreP2.Greaves.score q :=
        rough.trans (LegendreP2.Greaves.score_mono hz (hr q (Nat.prime_of_mem_primeFactors hq)
          (Nat.dvd_of_mem_primeFactors hq)))
      have before (q) (hq : q ∈ B) : q < p :=
        LegendreP2.Greaves.packet_separates (prime q hq) (odd q hq) (height q hq)
          (cut q hq).1 markLo
      have upper (q) (hq : q ∈ B) : LegendreP2.Greaves.score q ≤ w q :=
        (score_le_iff_pow_le (prime q hq).pos).mpr (height q hq)
      have hrates (q) (hq : q ∈ B) : rate q = alpha 256 Y c (w q) :=
        (alpha_256 cy (cut q hq).2.1 (cut q hq).2.2).symm
      have hp := LegendreP2.Greaves.packet_charge (m := m) (p := p)
        (Nat.ne_zero_of_lt inside.1) rr lo hi cy' prime before
        (fun q => (w q : ℝ)) upper hrates
      simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hp (peak_nonneg n a m)
    · simp [hd]
  have envelope :
      (p : ℝ) * ((Q : ℝ) / (2 * halfRadius n : ℕ)) * fee n a p z Y ≤
        ((Y : ℝ) - k) * cap := by
    calc
      _ ≤ (p : ℝ) * ((Q : ℝ) / (2 * halfRadius n : ℕ)) *
          (((Y : ℝ) - k) * weightedMultiples n a p z (packetFactor B rate)) :=
        mul_le_mul_of_nonneg_left cmp hb
      _ = ((Y : ℝ) - k) * normalizedPacket Q n a p z B rate := by
        unfold normalizedPacket
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left table (sub_nonneg.mpr (by exact_mod_cast ky))
  apply (div_le_div_of_nonneg_right envelope (Nat.cast_nonneg Y)).trans
  simpa only [Nat.cast_mul, Nat.cast_sub ky] using
    up_real ((Y - k) * cap) Y (Nat.zero_lt_of_lt cy)

end

end OppermannP2.HalfGreaves
