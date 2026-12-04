import OppermannP2.HalfJointImplicitStart
import OppermannP2.HalfJointRefinedFamilyPrices
import Batteries.Tactic.OpenPrivate

/-! Integer readouts of the first rough-15 row. The remaining quote
inequalities are supplied by its packed stage certificates. -/

namespace OppermannP2.HalfJoint.ImplicitJoint.FirstPrices

open LegendreP2 FiniteSieve BuchstabRead
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open Lean Elab Term Meta
open private readQuotes from OppermannP2.HalfJointRefinedFamilyPrices
open private trace from OppermannP2.HalfJointFirstPrices

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

def quotes : Words := refinedFeeQuotes% "joint-implicit15-first-fees.bin", 19964

def price (k : ℕ) : ℕ := quotes.cell (4*(k/4)-1920)

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

elab "implicitFeeScan% " input:term "," file:str "," count:num "," first:num : term => do
  let functionType ← mkArrow (Lean.mkConst ``Nat) (Lean.mkConst ``Nat)
  let f ← elabTermAndSynthesize input (some functionType)
  let data ← readQuotes file.getString count.getNat
  let prefixSize := 2816-first.getNat
  let length := count.getNat-prefixSize
  let mut tail : ℕ×ℕ := (0,0)
  let mut states := Array.replicate (length+1) tail
  for j in [:length] do
    let k := length-1-j
    let mx := max data[prefixSize+k]! tail.1
    tail := (mx,tail.2+Elementary.up mx (2816+k))
    states := states.set! k tail
  trace ((← getCurrNamespace) ++ `implicitPriceScan) f states 0 length

private theorem suffix_checked :
    ScanCert suffixInput 0 19068 (0,0) (291214913159,320899548275) :=
  implicitFeeScan% suffixInput, "joint-implicit15-first-fees.bin", 19964, 1920

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 15) = 136922478972 := by
  decide +kernel

private theorem word_of_scan {f : ℕ→ℕ} {result : ℕ×ℕ} {small : ℕ}
    (scan : ScanCert (fun k => f (2816+k)) 0 (21884-2816) (0,0) result)
    (bank : BuchstabTwoCut.smallFee f (SimdReadData.flatBins 15) = small) :
    markWord 15 21884 f = small+(result.2+Elementary.up (400000*result.1) ((69*22)^3)) := by
  unfold ScanCert at scan
  rw [scanFrom_zero] at scan
  simp only [markWord,BuchstabTwoCut.highFee,←SimdReadData.flatBins_eq (k:=15)
    (by decide) (by decide),bank,scan]

theorem word_checked : markWord 15 21884 price = 457855328325 :=
  (word_of_scan suffix_checked small_checked).trans (by decide +kernel)

theorem margin :
    grossWord 474804145504 22260 21884 -
      (457855328325 + squareWords 22196 22260 15 21884 Grid.Q) = 626133104 ∧
    457855328325 + squareWords 22196 22260 15 21884 Grid.Q <
      grossWord 474804145504 22260 21884 := by
  decide +kernel

theorem holdsAt_of_quotes (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22196 22260 n)
    (fee : ∀ a, a=n^2 ∨ a=n*(n+1) → ∀ p : ℕ, p.Prime → 2^15 ≤ p →
      (p:ℝ) < Cutpoints.edge 21884 →
      (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n a p (2^15) 44520 21884/21884 ≤
        price (smallScore p)) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22196)) (row.1.trans cap)
  refine holdsAt_of_row_words (bits:=15) (Y:=21884) (Q:=Grid.Q)
    (base:=474804145504) (marks:=457855328325) large
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) row ?_ ?_ margin.2
  · intro a _
    have hard := hard_seed_sound firstGeometry large row a
    have realHard := HalfGreaves.Recurrence.base_readout (z:=((2^15:ℕ):ℝ)) (t:=hardSeed firstGeometry)
      (by simpa only [Nat.ceil_natCast,mul_one] using hard)
    have read := (hard_seed_read firstGeometry (k:=0) (by decide)).2
    rw [Nat.mul_zero,Nat.add_zero,first_rough_word] at read
    rw [read,Int.cast_neg,neg_neg] at realHard
    have castDigit : ((Int.ofNat 474804145504:ℤ):ℝ) = ((474804145504:ℕ):ℝ) :=
      Int.cast_natCast _
    rw [castDigit] at realHard
    simpa only [width,Nat.cast_pow,Nat.cast_ofNat] using realHard
  · intro a ha
    have inside (m : ℕ) (hm : m ∈ SievePointwise.halfSupport n a ((2^15:ℕ):ℝ)) : 0 < m :=
      (Nat.zero_le a).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1
    have debit := marked_readout theta root (bits:=15) (Y:=21884) (J:=44520)
      (Q:=Grid.Q) (by decide) (by decide) inside price (fee a ha)
    rw [word_checked] at debit
    simpa only [width,Nat.reduceMul,Nat.cast_pow,Nat.cast_ofNat] using debit

#print axioms word_checked
#print axioms margin
#print axioms holdsAt_of_quotes

end OppermannP2.HalfJoint.ImplicitJoint.FirstPrices
