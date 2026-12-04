import OppermannP2.Analytic.BrunBudget

/-! Read shared directed power bounds at a common exponent denominator. -/

namespace OppermannP2.BrunBudget

theorem PowerWord.rebase {m : ℤ} {d w k : ℕ} (positive : 0 < k) :
    PowerWord (m*k) (d*k) w ↔ PowerWord m d w := by
  have k_positive : (0:ℤ)<k := by exact_mod_cast positive
  by_cases m_nonnegative : 0 ≤ m
  · have product_nonnegative : 0 ≤ m*(k:ℤ) := mul_nonneg m_nonnegative k_positive.le
    simp only [PowerWord,ite_eq_left m_nonnegative,ite_eq_left product_nonnegative,
      Int.toNat_mul m_nonnegative k_positive.le,Int.toNat_natCast]
    rw [pow_mul unit d k,pow_mul 2 m.toNat k,←mul_pow,pow_mul w d k]
    exact Nat.pow_le_pow_iff_left positive.ne'
  · have m_negative : m<0 := lt_of_not_ge m_nonnegative
    have product_negative : ¬ 0 ≤ m*(k:ℤ) := not_le_of_gt (mul_neg_of_neg_of_pos m_negative k_positive)
    simp only [PowerWord,ite_eq_right m_nonnegative,ite_eq_right product_negative,
      ←neg_mul,Int.toNat_mul (neg_nonneg.mpr m_negative.le) k_positive.le,Int.toNat_natCast]
    rw [pow_mul unit d k,pow_mul w d k,pow_mul 2 (-m).toNat k,←mul_pow]
    exact Nat.pow_le_pow_iff_left positive.ne'

structure PowerEntry where
  exponent : ℤ
  upper : ℕ
  deriving DecidableEq

def checkPowerRegistry (entries : Array PowerEntry) : Bool :=
  entries.toList.all fun entry => decide (PowerWord entry.exponent 32 entry.upper)

private theorem checked_entry {entries : Array PowerEntry} {index : ℕ} {entry : PowerEntry}
    (checked : checkPowerRegistry entries=true) (found : entries[index]?=some entry) :
    PowerWord entry.exponent 32 entry.upper := by
  have listed : entries.toList[index]?=some entry := by
    simpa only [Array.getElem?_toList] using found
  exact of_decide_eq_true (List.all_eq_true.mp checked _ (List.mem_of_getElem? listed))

theorem power_of_registry {entries : Array PowerEntry} {index d w k : ℕ} {m : ℤ}
    (checked : checkPowerRegistry entries=true) (positive : 0 < k) (denominator : d*k=32)
    (found : entries[index]?=some ⟨m*k,w⟩) : PowerWord m d w := by
  have normalized : PowerWord (m*k) 32 w := checked_entry checked found
  exact (PowerWord.rebase positive).mp (by simpa only [denominator] using normalized)

private def defaultWord (m : ℤ) : ℕ := unit*2^m.toNat

private theorem defaultWord_sound (m : ℤ) : PowerWord m 32 (defaultWord m) := by
  by_cases nonnegative : 0 ≤ m
  · simp only [PowerWord,ite_eq_left nonnegative,defaultWord,mul_pow,←pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  · have nonpositive : m ≤ 0 := (lt_of_not_ge nonnegative).le
    simp only [PowerWord,ite_eq_right nonnegative,defaultWord,Int.toNat_of_nonpos nonpositive,
      pow_zero,mul_one]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

/-- A failed lookup uses a conservative bound. The proof therefore needs
only the registry check, independent of the lookup index and its callers. -/
def registryWord (entries : Array PowerEntry) (lookup : ℤ → ℕ) (m : ℤ) : ℕ :=
  match entries[lookup m]? with
  | some entry => if entry.exponent=m then entry.upper else defaultWord m
  | none => defaultWord m

theorem registryWord_sound {entries : Array PowerEntry} (checked : checkPowerRegistry entries=true)
    (lookup : ℤ → ℕ) (m : ℤ) : PowerWord m 32 (registryWord entries lookup m) := by
  unfold registryWord
  split
  · rename_i entry found
    split
    · rename_i same
      have bound := checked_entry checked found
      rwa [same] at bound
    · exact defaultWord_sound m
  · exact defaultWord_sound m

theorem registryWord_at_denominator {entries : Array PowerEntry}
    (checked : checkPowerRegistry entries=true) (lookup : ℤ → ℕ) (m : ℤ) {d k : ℕ}
    (positive : 0 < k) (denominator : d*k=32) :
    PowerWord m d (registryWord entries lookup (m*k)) :=
  (PowerWord.rebase positive).mp (by rw [denominator]; exact registryWord_sound checked lookup _)

def registryPowers (entries : Array PowerEntry) (lookup : ℤ → ℕ) (p t j a : ℕ) : Powers :=
  ⟨registryWord entries lookup (diagonalNumerator p t j a*4),
    registryWord entries lookup (positiveNumerator p t j a),
    registryWord entries lookup (negativeNumerator p t j a),
    registryWord entries lookup (((j:ℤ)-p)*32)⟩

theorem registryPowers_sound {entries : Array PowerEntry}
    (checked : checkPowerRegistry entries=true) (lookup : ℤ → ℕ) (p t j a : ℕ) :
    ValidPowers p t j a (registryPowers entries lookup p t j a) := by
  have diagonal := registryWord_at_denominator (d:=8) (k:=4) checked lookup
    (diagonalNumerator p t j a) (by decide) (by decide)
  have positive := registryWord_sound checked lookup (positiveNumerator p t j a)
  have negative := registryWord_sound checked lookup (negativeNumerator p t j a)
  have length := registryWord_at_denominator (d:=1) (k:=32) checked lookup
    ((j:ℤ)-p) (by decide) (by decide)
  exact ⟨diagonal,positive,negative,length⟩

#print axioms PowerWord.rebase
#print axioms power_of_registry
#print axioms registryWord_at_denominator
#print axioms registryPowers_sound

end OppermannP2.BrunBudget
