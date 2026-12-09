import Mathlib.Tactic.Ring

/-! The same stage reads every low-score column, and the high-score
read depends only on the physical address. These are the two reductions
used before constructing the shared quote certificate. -/

namespace OppermannP2.FiniteFeeChord

def rowLower (i : ℕ) : ℕ := 33536+32*i
def rowUpper (i : ℕ) : ℕ := rowLower i+32
def quoteAddress (i k : ℕ) : ℕ := 37762-rowLower i+k
def roundAddress (s : ℕ) : ℕ := 32*((s+31)/32)

def stageEligible (i k v : ℕ) : Prop :=
  v≤k ∧ 2*v≤rowUpper i+400 ∧ roundAddress (quoteAddress i k)≤38162-v

/-- For the low scores, picking the last permitted score picks one stage
for this column across the whole extension. -/
theorem low_eligible {i k v : ℕ} (live : i≤131) (head : k<10721) (stage : v≤10721) :
    stageEligible i k v ↔ v≤k := by
  unfold stageEligible roundAddress quoteAddress rowUpper rowLower
  omega

/-- For the high scores, all stages satisfy the score inequality, and
only the common physical address determines eligibility. -/
theorem high_eligible {i k v : ℕ} (tail : 10721≤k) (stage : v≤10721) :
    stageEligible i k v ↔ roundAddress (quoteAddress i k)≤38162-v := by
  unfold stageEligible rowUpper rowLower
  omega

theorem address_translation {i k : ℕ} (live : i≤131) :
    quoteAddress i k+32*i=quoteAddress 0 k ∧
      roundAddress (quoteAddress i k)+32*i=roundAddress (quoteAddress 0 k) := by
  unfold quoteAddress rowLower roundAddress
  omega

theorem score_range {n : ℕ} (start : 2^524≤n^2+2*n) (finish : n^2+2*n<2^590) :
    (2:ℕ)^33536≤(n+1)^128 ∧ (n+1)^128≤2^37760 := by
  have square : (n+1)^2=n^2+2*n+1 := by ring
  have lower : (2:ℕ)^524≤(n+1)^2 := by rw [square]; exact start.trans (Nat.le_succ _)
  have upper : (n+1)^2≤(2:ℕ)^590 := square.trans_le (Nat.succ_le_of_lt finish)
  have left := Nat.pow_le_pow_left lower 64
  rw [←pow_mul,←pow_mul,show 524*64=33536 by decide,show 2*64=128 by decide] at left
  have right := Nat.pow_le_pow_left upper 64
  rw [←pow_mul,←pow_mul,show 590*64=37760 by decide,show 2*64=128 by decide] at right
  exact ⟨left,right⟩

#print axioms low_eligible
#print axioms high_eligible
#print axioms address_translation
#print axioms score_range

end OppermannP2.FiniteFeeChord
