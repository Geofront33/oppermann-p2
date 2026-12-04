import OppermannP2.Analytic.ButhePsiSegmentSieve
import LegendreP2.CompletePrimeCounts

/-! Block counts and endpoint log bounds suffice on the remaining compact quartic range. -/

namespace OppermannP2.CompactThetaCount

open Finset Real Chebyshev
open LegendreP2.CompletePrimes (countBits countBits_spec)

def blockPrimes (a b : ℕ) : Finset ℕ := (Ioc a b).filter Nat.Prime

/-- The balanced bitmap count equals the number of primes in the right-closed block. -/
theorem block_count {a k mask : ℕ}
    (correct : ∀ i ≤ 8*2^k, mask.testBit i = true ↔ (a+i).Prime) :
    (blockPrimes a (a+8*2^k)).card = countBits k (mask >>> 1) := by
  let e : ℕ ↪ ℕ := ⟨fun i => a+i+1, by
    intro i j h
    change a+i+1 = a+j+1 at h
    omega⟩
  have map_range : (range (8*2^k)).map e = Ioc a (a+8*2^k) := by
    ext x
    constructor
    · rintro hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      have room := mem_range.mp hi
      rw [mem_Ioc]
      change a < a+i+1 ∧ a+i+1 ≤ a+8*2^k
      omega
    · intro hx
      obtain ⟨left,right⟩ := mem_Ioc.mp hx
      exact mem_map.mpr ⟨x-a-1, mem_range.mpr (by omega), by
        change a+(x-a-1)+1=x
        omega⟩
  classical
  have hsum (T : Finset ℕ) : (T.filter Nat.Prime).card =
      ∑ p ∈ T, if p.Prime then (1:ℕ) else 0 := by
    simpa only [Nat.cast_id] using (sum_boole (R:=ℕ) Nat.Prime T).symm
  unfold blockPrimes
  rw [← map_range, countBits_spec, hsum, sum_map]
  apply sum_congr rfl
  intro i hi
  rw [Nat.testBit_shiftRight]
  have eq : (e i).Prime ↔ mask.testBit (1+i) = true := by
    simpa only [e, Function.Embedding.coeFn_mk, Nat.add_comm 1 i, Nat.add_assoc] using
      (correct (i+1) (mem_range.mp hi)).symm
  cases h : mask.testBit (1+i) <;> simp [eq,h]

theorem theta_increase {a b : ℕ} (order : a ≤ b) :
    theta b-theta a = ∑ p ∈ blockPrimes a b, log p := by
  classical
  have this : b.primesLE = a.primesLE ∪ blockPrimes a b := by
    ext p
    simp only [blockPrimes, mem_union, Nat.mem_primesLE, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨up,prime⟩
      by_cases low : p ≤ a
      · exact Or.inl ⟨low,prime⟩
      · exact Or.inr ⟨⟨by omega,up⟩,prime⟩
    · rintro (⟨up,prime⟩ | ⟨⟨_,up⟩,prime⟩)
      · exact ⟨up.trans order,prime⟩
      · exact ⟨up,prime⟩
  have dis : Disjoint a.primesLE (blockPrimes a b) := by
    apply disjoint_left.mpr
    intro p h j
    exact (mem_Ioc.mp (mem_filter.mp j).1).1.not_ge (Nat.mem_primesLE.mp h).1
  rw [theta_eq_sum_primesLE_log,theta_eq_sum_primesLE_log,this,sum_union dis]
  ring

/-- Count the new primes and multiply by directed logarithms of the endpoints. -/
theorem extend_theta_bounds {a b : ℕ} (apos : 0 < a) (order : a ≤ b)
    {L U ell u : ℝ} (lo : L ≤ theta a) (hi : theta a ≤ U)
    (logLo : ell ≤ log a) (logHi : log b ≤ u) :
    L+(blockPrimes a b).card*ell ≤ theta b ∧ theta b ≤ U+(blockPrimes a b).card*u := by
  have term (p : ℕ) (hp : p ∈ blockPrimes a b) : ell ≤ log p ∧ log p ≤ u := by
    obtain ⟨l,r⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    exact ⟨logLo.trans (log_le_log (by exact_mod_cast apos) (by exact_mod_cast l.le)),
      (log_le_log (by exact_mod_cast apos.trans l) (by exact_mod_cast r)).trans logHi⟩
  have left := sum_le_sum (fun p hp => (term p hp).1)
  have right := sum_le_sum (fun p hp => (term p hp).2)
  rw [sum_const,nsmul_eq_mul,← theta_increase order] at left right
  exact ⟨by linarith only [lo,left], by linarith only [hi,right]⟩

/-- A pair of mixed endpoint checks certifies the relative error throughout the block. -/
theorem relative_cell {a b x L U : ℝ} (left : a ≤ x) (right : x ≤ b)
    (thetaLo : L ≤ theta a) (thetaHi : theta b ≤ U)
    (low : b-L ≤ a/1024) (high : U-a ≤ a/1024) : |theta x-x| ≤ x/1024 := by
  have lower := theta_mono left
  have upper := theta_mono right
  rw [abs_le]
  exact ⟨by linarith only [lower,thetaLo,right,left,low],
    by linarith only [upper,thetaHi,left,high]⟩

theorem quartic_of_relative {x : ℝ} (lo : 1 < x) (hi : x ≤ (2:ℝ)^28)
    (error : |theta x-x| ≤ x/1024) : |theta x-x| ≤ 151.3*x/(log x)^4 := by
  have lp := log_pos lo
  have bound := log_le_log (by positivity : 0 < x) hi
  rw [log_pow] at bound
  norm_num at bound
  have limit : log x ≤ 19.41 := by linarith only [bound,log_two_lt_d9]
  have power : (log x)^4 ≤ 151.3*1024 :=
    (pow_le_pow_left₀ lp.le limit 4).trans (by norm_num)
  apply error.trans
  apply (le_div_iff₀ (pow_pos lp 4)).mpr
  calc
    _ ≤ (x/1024)*(151.3*1024) := mul_le_mul_of_nonneg_left power (by positivity)
    _ = _ := by ring

#print axioms block_count
#print axioms extend_theta_bounds
#print axioms relative_cell
#print axioms quartic_of_relative

end OppermannP2.CompactThetaCount
