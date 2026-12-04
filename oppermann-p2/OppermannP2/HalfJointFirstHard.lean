import OppermannP2.HalfJointFirstHardChecks.Stage24

/-! Kernel readout of the first joint row at the cutoff 2^16. -/
namespace OppermannP2.HalfJoint.PackedBase

open LegendreP2
open LegendreP2.FiniteSieve (Table)
open LegendreP2.FiniteSieve.Simd (wordTable words)
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.Greaves (strideTable)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

private theorem last_digit : digit Stage24.output.b 0 = 445180651603 := by
  decide +kernel

private theorem stride_neg_zero (t : Table) : (strideTable 4 t).neg 0 = t.neg 0 := by
  simp only [strideTable, Nat.mul_zero]

private theorem words_neg_zero (w : Pair) : (wordTable words w).neg 0 = -(digit w.b 0 : ℤ) :=
  rfl

private theorem rough_of_digit {out : Pair} {value : ℕ}
    (replayed : replay 0 400 seedPair = some out) (read : digit out.b 0 = value) :
    (hardTable lo 400).neg 0 = -(value : ℤ) := by
  let atZero (t : Table) := t.neg 0
  have folded : atZero (fold 0 400 (strideTable 4 (initial lo))) =
      atZero (strideTable 4 (hardTable lo 400)) :=
    congrArg atZero ((fold_eq 400).trans (compressedHard_eq lo 400))
  have h1 := (stride_neg_zero (hardTable lo 400)).symm
  have h2 := folded.symm
  have h3 := (replay_agrees seed_agrees replayed 0 (Nat.zero_le _)).2
  have h4 := words_neg_zero out
  have h5 := congrArg (fun v : ℕ => -(v : ℤ)) read
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

private theorem cast_numeral : -((445180651603 : ℕ) : ℤ) = -445180651603 := by
  decide +kernel

theorem first_rough_word : (hardTable lo 400).neg 0 = -445180651603 :=
  (@rough_of_digit Stage24.output 445180651603 Stage24.checked last_digit).trans cast_numeral

theorem first_rough_base {n : ℕ} (large : 511 ≤ n) (row : InFiniteScore 13000 13128 n)
    (a : ℕ) : (445180651603:ℝ) ≤ (Grid.Q:ℝ)/(2*halfRadius n:ℕ)*
        ∑ m ∈ SievePointwise.halfSupport n a ((2:ℝ)^16), HalfGreaves.peakWeight n a m := by
  have bound := hardTable_base (bits:=16) large (by decide) row (by decide) (by decide) a
  rw [show 32*16-112=400 by decide, first_rough_word] at bound
  simpa only [Int.cast_neg, Int.cast_ofNat, neg_neg] using bound

#print axioms first_rough_word
#print axioms first_rough_base

end OppermannP2.HalfJoint.PackedBase
