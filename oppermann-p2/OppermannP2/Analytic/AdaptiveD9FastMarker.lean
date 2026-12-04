import OppermannP2.Analytic.AdaptiveD9BandMarked

/-! Evaluate the constant early part of a marking column in one operation. -/

namespace OppermannP2.AdaptiveD9CompactMarkerBank.AtCutoff

open Finset BrunBudget
open AdaptiveD9RepricedCells (withPower)
open AdaptiveD9VariableMarked (normWord spatialWord)
open AdaptiveD9VariableMarkGeometry (capWord wordWithLagModes)
open VariableD9MarkerBanks (cell)
open WeightedFirstMarkedData (Column)

private def pricedCell (tighten tightNorm separate : Bool) (power : ℤ → ℕ)
    (Z a i : ℕ) (col : Column) (r : ℕ) : ℕ :=
  productWord (normWord Z)
    (wordWithLagModes tighten tightNorm separate i r (cell col r).density (withPower power a i r (cell col r).method))

def fastMarkWordModes {Z : ℕ} (tighten tightNorm separate : Bool) (bank : Bank Z) (power : ℤ → ℕ)
    (a Y i : ℕ) (col : Column) : ℕ :=
  let early := min col.early col.modulusEnd
  AdaptiveD9IntegratedMarker.harmonic Z Y i (relativeWord bank col.level) +
    productWord (capWord Z Y i)
      (early*productWord (normWord Z) 1 +
        ∑ r ∈ range (col.modulusEnd-early), pricedCell tighten tightNorm separate power Z a i col (early+r))

theorem fastMarkWordModes_eq {Z : ℕ} (tighten tightNorm separate : Bool) (bank : Bank Z) (power : ℤ → ℕ)
    (a Y i : ℕ) (col : Column) :
    fastMarkWordModes tighten tightNorm separate bank power a Y i col=bandMarkWordWithModes tighten tightNorm separate bank power a Y i col := by
  let early := min col.early col.modulusEnd
  let price := pricedCell tighten tightNorm separate power Z a i col
  have split : early+(col.modulusEnd-early)=col.modulusEnd :=
    Nat.add_sub_of_le (min_le_right ..)
  have earlySum : (∑ r ∈ range early, price r)=early*productWord (normWord Z) 1 := by
    calc
      _ = ∑ _r ∈ range early, productWord (normWord Z) 1 := by
        apply sum_congr rfl
        intro r hr
        have initial : r < col.early := (mem_range.mp hr).trans_le (min_le_left ..)
        change pricedCell tighten tightNorm separate power Z a i col r=_
        unfold pricedCell cell
        rw [ite_eq_left initial]
        cases tighten <;> rfl
      _ = _ := by simp
  have segments := sum_range_add price early (col.modulusEnd-early)
  rw [split,earlySum] at segments
  unfold fastMarkWordModes bandMarkWordWithModes spatialWord
  exact congrArg
    (fun w => AdaptiveD9IntegratedMarker.harmonic Z Y i (relativeWord bank col.level) +
      productWord (capWord Z Y i) w) segments.symm

def fastMarkWordNorm {Z : ℕ} (tighten tightNorm : Bool) (bank : Bank Z) (power : ℤ → ℕ)
    (a Y i : ℕ) (col : Column) : ℕ :=
  fastMarkWordModes tighten tightNorm false bank power a Y i col

theorem fastMarkWordNorm_eq {Z : ℕ} (tighten tightNorm : Bool) (bank : Bank Z) (power : ℤ → ℕ)
    (a Y i : ℕ) (col : Column) :
    fastMarkWordNorm tighten tightNorm bank power a Y i col=bandMarkWordWithLagNorm tighten tightNorm bank power a Y i col :=
  fastMarkWordModes_eq tighten tightNorm false bank power a Y i col

def fastMarkWord {Z : ℕ} (tighten : Bool) (bank : Bank Z) (power : ℤ → ℕ)
    (a Y i : ℕ) (col : Column) : ℕ :=
  fastMarkWordNorm tighten false bank power a Y i col

theorem fastMarkWord_eq {Z : ℕ} (tighten : Bool) (bank : Bank Z) (power : ℤ → ℕ)
    (a Y i : ℕ) (col : Column) :
    fastMarkWord tighten bank power a Y i col=bandMarkWordWithLag tighten bank power a Y i col :=
  fastMarkWordNorm_eq tighten false bank power a Y i col

#print axioms fastMarkWordModes_eq
#print axioms fastMarkWordNorm_eq
#print axioms fastMarkWord_eq

end OppermannP2.AdaptiveD9CompactMarkerBank.AtCutoff
