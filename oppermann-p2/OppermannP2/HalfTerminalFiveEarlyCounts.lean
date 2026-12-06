import OppermannP2.HalfGreavesDensity
import LegendreP2.CompletePrimeCounts
import LegendreP2.PrimeSquareDensity.Wheel
import Batteries.Tactic.OpenPrivate

/-! Count the small endpoint lists using the checked prime bitmap and the
same wheel as the reciprocal-square estimate. -/

namespace OppermannP2.HalfTerminalFive

open Finset LegendreP2 LegendreP2.PrimeSquareDensity
open SievePointwise (halfSupport mem_halfSupport)
open private cell Bound bounded prefix_sum cell_prime from LegendreP2.PrimeSquareDensity.Wheel

set_option maxRecDepth 60000

/-- The possible cofactor in a large cube divisor. -/
def earlyCofactors (T : ℕ) : Finset ℕ := (Icc 1 T).filter (·.Coprime 30030)

def earlyWheelCount (T : ℕ) : ℕ := 192*T+64*1001

private theorem cell_of_coprime {k : ℕ} (cop : k.Coprime 30030) : cell k=1 := by
  have residue {d : ℕ} (divides : d ∣ 30030) (one : 1<d) : k%d ≠ 0 := by
    intro zero
    have gc := Nat.coprime_iff_gcd_eq_one.mp (cop.of_dvd_right divides)
    rw [Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero zero)] at gc
    omega
  unfold cell
  split_ifs with h
  · rfl
  · exact (h ⟨residue (by decide) (by decide),residue (by decide) (by decide),
      residue (by decide) (by decide),residue (by decide) (by decide),
      residue (by decide) (by decide),residue (by decide) (by decide)⟩).elim

private theorem early_wheel_count {S : Finset ℕ} {T : ℕ} (fit : ∀ k ∈ S, k≤T)
    (unit : ∀ k ∈ S, cell k=1) : (S.card:ℝ) ≤ (earlyWheelCount T:ℝ)/1001 := by
  have inclusion : S ⊆ range (T+1) :=
    fun k mem => mem_range.mpr (Nat.lt_succ_of_le (fit k mem))
  have count : S.card ≤ ∑ k ∈ range (T+1), cell k := calc
    S.card = ∑ k ∈ S, cell k := by rw [sum_congr rfl unit]; simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inclusion fun _ _ _ => Nat.zero_le _
  rw [prefix_sum] at count
  have fitting := (show Bound (T+1) _ from bounded (T+1)).1
  have integral : 1001*S.card ≤ earlyWheelCount T := by unfold earlyWheelCount; omega
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<1001)).mpr
  exact_mod_cast (mul_comm 1001 S.card ▸ integral)

theorem early_cofactor_count (T : ℕ) :
    ((earlyCofactors T).card:ℝ) ≤ (earlyWheelCount T:ℝ)/1001 :=
  early_wheel_count (fun _ h => (mem_Icc.mp (mem_filter.mp h).1).2)
    (fun _ h => cell_of_coprime (mem_filter.mp h).2)

theorem early_wheel_prime_count (T : ℕ) :
    ((smallPrimes 8192 T).card:ℝ) ≤ (earlyWheelCount T:ℝ)/1001 := by
  apply early_wheel_count (fun _ h => (mem_Icc.mp (mem_filter.mp h).1).2)
  intro p h
  obtain ⟨_,pp,lo⟩ := mem_filter.mp h
  exact cell_prime pp (by exact_mod_cast (show (13:ℝ)<8192 by norm_num).trans_le lo)

theorem early_cofactor_of_support {n A m q T : ℕ}
    (mem : m ∈ halfSupport n A 8192) (pos : 0<q) (leT : q≤T) (divides : q∣m) :
    q ∈ earlyCofactors T := by
  have single {p : ℕ} (pr : p.Prime) (small : p≤13) : m.Coprime p := by
    apply (pr.coprime_iff_not_dvd.mpr ?_).symm
    intro div
    have z_le := (mem_halfSupport.mp mem).2 p pr div
    have pp : (p:ℝ)≤13 := by exact_mod_cast small
    linarith only [z_le,pp]
  have full : m.Coprime 30030 := by
    rw [show (30030:ℕ) = 2*(3*(5*(7*(11*13)))) by decide]
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨single (by decide) (by decide),single (by decide) (by decide),
      single (by decide) (by decide),single (by decide) (by decide),
      single (by decide) (by decide),single (by decide) (by decide)⟩
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,leT⟩,full.of_dvd_left divides⟩

theorem early_prime_bitmap_count {T limit count : ℕ}
    (fit : T < limit ∨ (T = limit ∧ ¬ limit.Prime)) (table : limit ≤ CompletePrimes.limit)
    (checked : (CompletePrimes.primeSet limit).card ≤ count) :
    ((smallPrimes 8192 T).card:ℝ) ≤ (1001*count:ℕ)/1001 := by
  have incl : smallPrimes 8192 T ⊆ CompletePrimes.primeSet limit := by
    intro p hp
    obtain ⟨bounds,prime,_⟩ := mem_filter.mp hp
    have pT := (mem_Icc.mp bounds).2
    have lt : p < limit := by
      rcases fit with strict | ⟨rfl,composite⟩
      · exact pT.trans_lt strict
      · exact lt_of_le_of_ne pT (fun eq => composite (eq ▸ prime))
    exact (CompletePrimes.primeSet_spec table p).mpr ⟨lt,prime⟩
  simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (1001:ℝ)≠0)] using
    (show ((smallPrimes 8192 T).card:ℝ) ≤ count by exact_mod_cast (card_le_card incl).trans checked)

#print axioms early_cofactor_count
#print axioms early_wheel_prime_count
#print axioms early_cofactor_of_support
#print axioms early_prime_bitmap_count

end OppermannP2.HalfTerminalFive
