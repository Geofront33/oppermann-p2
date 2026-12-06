import OppermannP2.Analytic.EulerVolumeUpper
import OppermannP2.Analytic.ScoreSieveBins

/-! The terminal-score law from the jumps of the open Euler product.
The prefix charge is a deterministic ceiling of the scaled prime logarithm. -/

namespace OppermannP2.EulerScoreLaw

open Real Finset ScoreSieveAverage
open Volume (sievePrimes sieveVolume mem_sievePrimes sieveVolume_pos)

noncomputable section

abbrev delta : ℝ := 1/2000
abbrev constant : ℝ := 281/500
abbrev scale : ℝ := 3*constant/delta

def right (p : ℕ) : ℝ := sieveVolume p

def left (p : ℕ) : ℝ := right p * (1-(p:ℝ)⁻¹)

def size (p : ℕ) : ℕ := ⌈scale/left p⌉₊+1

def prefixScore (p : ℕ) : ℕ := ⌈log (p:ℝ)/delta⌉₊

def charge (p : ℕ) : ℤ := prefixScore p

def cdf (p : ℕ) : ℕ → ℝ := binCDF (left p) (right p) scale

def law : Law := fun p => grid (cdf p) (size p)

theorem right_pos (p : ℕ) : 0 < right p := sieveVolume_pos p

theorem interval_length (p : ℕ) : right p-left p = right p/p := by
  unfold left
  rw [div_eq_mul_inv]
  ring

theorem left_pos {p : ℕ} (hp : 1 < p) : 0 < left p := by
  unfold left
  exact mul_pos (right_pos p) (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp)))

theorem left_lt_right {p : ℕ} (hp : 0 < p) : left p < right p := by
  apply sub_pos.mp
  rw [interval_length]
  exact div_pos (right_pos p) (by exact_mod_cast hp)

theorem size_pos (p : ℕ) : 0 < size p := by unfold size; omega

theorem lt_size (p : ℕ) : scale/left p < (size p:ℝ) := by
  unfold size
  push_cast
  exact (Nat.le_ceil _).trans_lt (by linarith)

theorem cdf_zero (p : ℕ) : cdf p 0 = 0 := binCDF_zero ..

theorem cdf_mono {p : ℕ} (hp : 0 < p) : Monotone (cdf p) :=
  binCDF_monotone (left_lt_right hp).le (by norm_num)

theorem cdf_full {p : ℕ} (hp : 1 < p) : cdf p (size p) = 1 := by
  apply binCDF_full (left_lt_right (by omega)) (size_pos p)
  refine (div_le_iff₀ (show (0:ℝ)<size p by exact_mod_cast size_pos p)).mpr ?_
  rw [mul_comm]
  exact ((div_lt_iff₀ (left_pos hp)).mp (lt_size p)).le

theorem law_mass {p : ℕ} (hp : 1 < p) : ((law p).map Prod.snd).sum = 1 :=
  grid_mass (cdf_zero p) (cdf_full hp)

theorem law_nonneg {p : ℕ} (hp : 0 < p) {entry : ℤ × ℝ} (h : entry ∈ law p) :
    0 ≤ entry.2 := grid_nonneg (cdf_mono hp) h

theorem normalized {ps : List ℕ} (h : ∀ p ∈ ps, 3 ≤ p) : NormalizedOn law ps :=
  fun p hp => law_mass (by have := h p hp; omega)

theorem log_le_charge (p : ℕ) : log (p:ℝ)/delta ≤ (charge p:ℝ) := by
  unfold charge prefixScore
  rw [Int.cast_natCast]
  exact Nat.le_ceil _

theorem charge_mono : Monotone charge := by
  intro p q pq
  by_cases zero : p=0
  · simp [zero, charge, prefixScore]
  have pos : (0:ℝ)<p := by exact_mod_cast Nat.pos_of_ne_zero zero
  have logOrder := log_le_log pos (by exact_mod_cast pq : (p:ℝ)≤q)
  have ratioOrder := div_le_div_of_nonneg_right logOrder (by norm_num : (0:ℝ)≤delta)
  unfold charge prefixScore
  exact_mod_cast Nat.ceil_mono ratioOrder

theorem charge_lt_right_score {p : ℕ} (hp : 3 ≤ p) :
    (charge p:ℝ) < constant/delta/right p := by
  have logPos : 0 ≤ log (p:ℝ) := log_nonneg (by exact_mod_cast (by omega : 1≤p))
  have ceilBound := Nat.ceil_lt_add_one (div_nonneg logPos (by norm_num : (0:ℝ)≤delta))
  have product := EulerVolumeUpper.bound (by exact_mod_cast hp : (3:ℝ)≤p)
  change right p*(log (p:ℝ)+delta) < constant at product
  have frac := (lt_div_iff₀ (right_pos p)).mpr (by simpa only [mul_comm] using product)
  have scaled := div_lt_div_of_pos_right frac (by norm_num : (0:ℝ)<delta)
  have reform : (log (p:ℝ)+delta)/delta = log (p:ℝ)/delta+1 := by
    rw [add_div,div_self (by norm_num : delta≠0)]
  have quotient : constant/right p/delta = constant/delta/right p := by ring
  rw [reform, quotient] at scaled
  unfold charge prefixScore
  rw [Int.cast_natCast]
  exact ceilBound.trans scaled

theorem charge_le_euler_point {p : ℕ} (hp : 3 ≤ p) {u : ℝ} (hu : 0 < u) (leRight : u ≤ right p) :
    (charge p:ℝ) ≤ constant/delta/u :=
  (charge_lt_right_score hp).le.trans (div_le_div_of_nonneg_left (by norm_num) hu leRight)

theorem terminal_support {p : ℕ} (hp : 3 ≤ p) {entry : ℤ × ℝ}
    (mem : entry ∈ law p) (positive : 0 < entry.2) : 3*charge p ≤ entry.1 := by
  have hcut : ((3*prefixScore p:ℕ):ℝ) ≤ scale/right p := by
    push_cast
    unfold scale
    rw [mul_div_assoc, mul_div_assoc]
    have h := charge_lt_right_score hp
    unfold charge at h
    rw [Int.cast_natCast] at h
    exact mul_le_mul_of_nonneg_left h.le (by norm_num)
  have bound := bin_grid_support (left_lt_right (by omega)) (right_pos p) hcut mem positive
  simpa only [charge,Nat.cast_mul,Nat.cast_ofNat] using bound

theorem terminal_log_support {p : ℕ} (hp : 3 ≤ p) {entry : ℤ × ℝ}
    (mem : entry ∈ law p) (positive : 0 < entry.2) :
    3*(log (p:ℝ)/delta) ≤ (entry.1:ℝ) := by
  have physical := mul_le_mul_of_nonneg_left (log_le_charge p) (by norm_num : (0:ℝ)≤3)
  have bound := terminal_support hp mem positive
  exact physical.trans (by exact_mod_cast bound)

theorem terminal_upper {p : ℕ} (hp : 1 < p) {entry : ℤ × ℝ}
    (mem : entry ∈ law p) (positive : 0 < entry.2) : (entry.1:ℝ) < scale/left p :=
  bin_grid_support_upper (left_lt_right (by omega)) (left_pos hp) (by norm_num) mem positive

private theorem primes_succ {p : ℕ} (hp : p.Prime) :
    sievePrimes ((p+1:ℕ):ℝ) = insert p (sievePrimes p) := by
  ext q
  simp only [mem_insert, mem_sievePrimes, Nat.cast_lt]
  constructor
  · rintro ⟨prime,order⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp order) with before | eq
    · exact .inr ⟨prime,before⟩
    · exact .inl eq
  · rintro (rfl | ⟨prime,before⟩)
    · exact ⟨hp,Nat.lt_succ_self _⟩
    · exact ⟨prime,before.trans (Nat.lt_succ_self _)⟩

theorem right_succ {p : ℕ} (hp : p.Prime) : right (p+1) = left p := by
  have absent : p ∉ sievePrimes p := fun h => (lt_irrefl (p:ℝ)) (mem_sievePrimes.mp h).2
  simp only [right, left, sieveVolume, LegendreP2.BlockSieve.V]
  rw [primes_succ hp,prod_insert absent,mul_comm]

theorem intervals_separate {p q : ℕ} (hp : p.Prime) (pq : p < q) : right q ≤ left p := by
  rw [←right_succ hp]
  exact EulerVolumeUpper.volume_antitone (by exact_mod_cast pq)

theorem intervals_touch {p q : ℕ} (hp : p.Prime) (pq : p < q)
    (gap : ∀ r : ℕ, p < r → r < q → ¬r.Prime) : right q = left p := by
  rw [←right_succ hp]
  have eq : sievePrimes q = sievePrimes ((p+1:ℕ):ℝ) := by
    ext r
    simp only [mem_sievePrimes,Nat.cast_lt]
    constructor
    · rintro ⟨prime,below⟩
      have before : r ≤ p := by
        by_contra! later
        exact gap r later below prime
      exact ⟨prime,Nat.lt_succ_iff.mpr before⟩
    · rintro ⟨prime,before⟩
      exact ⟨prime,(Nat.lt_succ_iff.mp before).trans_lt pq⟩
  simp only [right,sieveVolume,eq]

theorem terminal_order {p q : ℕ} (hp : p.Prime) (pq : p < q)
    {first second : ℤ × ℝ} (mem₁ : first ∈ law p) (mem₂ : second ∈ law q)
    (pos₁ : 0 < first.2) (pos₂ : 0 < second.2) : first.1 ≤ second.1 := by
  have hpPos := hp.pos
  exact bin_grid_ordered (left_lt_right hpPos) (left_lt_right (hpPos.trans pq))
    (right_pos q) (intervals_separate hp pq) (by norm_num) mem₁ mem₂ pos₁ pos₂

theorem law_entry {p : ℕ} {entry : ℤ × ℝ} (h : entry ∈ law p) :
    0 ≤ entry.1 ∧ entry.1 < size p := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
  change 0 ≤ (k:ℤ) ∧ (k:ℤ) < (size p:ℤ)
  exact ⟨by positivity,by exact_mod_cast List.mem_range.mp hk⟩

theorem pass_checked_nat {p : ℕ} (hp : 1 < p) (cap : ℕ) :
    passProbability law cap true p = cdf p cap := by
  by_cases fits : cap ≤ size p
  · rw [show law = fun q => grid (cdf q) (size q) from rfl,
      passProbability_grid cdf size fits,cdf_zero,sub_zero]
  have past : size p ≤ cap := (lt_of_not_ge fits).le
  rw [passProbability_checked]
  have all : ((law p).map fun entry => if entry.1 < (cap:ℤ) then entry.2 else 0) =
      (law p).map Prod.snd := by
    apply List.map_congr_left
    intro entry mem
    exact ite_eq_left ((law_entry mem).2.trans_le (by exact_mod_cast past))
  rw [all,law_mass hp]
  exact le_antisymm (by simpa only [cdf_full hp] using cdf_mono (by omega : 0<p) past)
    (binCDF_le_one (left_lt_right (by omega : 0<p)) cap)

theorem pass_checked {p : ℕ} (hp : 1 < p) (cap : ℤ) :
    passProbability law cap true p = cdf p cap.toNat := by
  cases cap with
  | ofNat k => exact pass_checked_nat hp k
  | negSucc k =>
    rw [passProbability_checked,show (Int.negSucc k).toNat=0 from rfl,cdf_zero]
    have none : ((law p).map fun entry => if entry.1 < Int.negSucc k then entry.2 else 0) =
        (law p).map fun _ => (0:ℝ) := by
      apply List.map_congr_left
      intro entry mem
      apply ite_eq_right
      have neg := Int.negSucc_lt_zero k
      have nonneg := (law_entry mem).1
      omega
    rw [none]
    simp

theorem pass_unchecked {p : ℕ} (hp : 1 < p) (cap : ℤ) :
    passProbability law cap false p = 1 := passProbability_unchecked cap p (law_mass hp)

/-- Cleared failure probability is the length below the clipped threshold. -/
theorem failure_measure {p cap : ℕ} (hp : 1 < p) (capPos : 0 < cap) :
    (right p-left p)*(1-passProbability law cap true p) =
      max (left p) (min (right p) (scale/(cap:ℝ)))-left p := by
  rw [pass_checked_nat hp]
  unfold cdf binCDF
  rw [ite_eq_right capPos.ne']
  have nz := (sub_pos.mpr (left_lt_right (by omega : 0<p))).ne'
  field_simp
  ring

#print axioms normalized
#print axioms terminal_support
#print axioms intervals_touch
#print axioms terminal_order
#print axioms failure_measure

end
end OppermannP2.EulerScoreLaw
