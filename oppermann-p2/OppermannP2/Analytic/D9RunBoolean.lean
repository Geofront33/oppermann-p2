import OppermannP2.Analytic.D9PackedPowers

/-! Evaluate the run receipts in Bool and recover the same propositions. -/

namespace OppermannP2.D9CoarseProfile

open BrunBudget

private def d6CheckBool (w : Powers) (rho tau quote : ℕ) (roots : RootBounds) : Bool :=
  let d := scaleWord w.diagonal 255 100
  let p := productWord roots.positive (scaleWord w.positive 66 10)
  let n := productWord roots.negative (scaleWord w.negative 2782 100)
  decide (productWord rho tau*unit ≤ roots.density^2) && decide (rho*unit ≤ roots.positive^2) &&
    decide (roots.positive*unit ≤ roots.negative^2) && decide (productWord roots.density (d+p+n) ≤ quote)

private theorem d6CheckBool_iff (w : Powers) (rho tau quote : ℕ) (roots : RootBounds) :
    d6CheckBool w rho tau quote roots=true ↔ d6WordCheck w rho tau quote roots := by
  simp [d6CheckBool,d6WordCheck,Bool.and_eq_true,and_assoc]

private def d7CheckBool (w : Powers) (alpha beta rho tau quote : ℕ) (roots : RootBounds) : Bool :=
  let d := scaleWord w.diagonal 255 100
  let p := scaleWord (productWord roots.positive w.positive) 972 100
  let n := scaleWord (productWord roots.negative w.negative) 2620 100
  decide (productWord rho tau*unit ≤ roots.density^2) && decide (alpha*unit ≤ roots.positive^2) &&
    decide (beta*unit ≤ roots.negative^2) && decide ((unit+w.lengthRatio)*unit ≤ roots.length^2) &&
    decide (d^2+p^2+n^2 ≤ roots.norm^2) && decide (productWord roots.density (productWord roots.length roots.norm) ≤ quote)

private theorem d7CheckBool_iff (w : Powers) (alpha beta rho tau quote : ℕ) (roots : RootBounds) :
    d7CheckBool w alpha beta rho tau quote roots=true ↔ d7WordCheck w alpha beta rho tau quote roots := by
  simp [d7CheckBool,d7WordCheck,Bool.and_eq_true,and_assoc]

private def Method.wordCheckBool (m : Method) (tau rho quote : ℕ) (roots : RootBounds) : Bool :=
  match m with
  | .early => decide (1 ≤ quote)
  | .direct first second => decide (directWord tau rho first second ≤ quote)
  | .d6 false w => d6CheckBool w tau rho quote roots
  | .d6 true w => d6CheckBool w rho tau quote roots
  | .ordinary _ w => d7CheckBool w ordinaryPositiveWord ordinaryNegativeWord tau rho quote roots
  | .prime j w lag => d7CheckBool w (primePositiveWord j) (primeNegativeWord j lag) rho tau quote roots

private theorem Method.wordCheckBool_iff (m : Method) (tau rho quote : ℕ) (roots : RootBounds) :
    m.wordCheckBool tau rho quote roots=true ↔ m.wordCheck tau rho quote roots := by
  cases m with
  | d6 side _ => cases side <;> simp [Method.wordCheckBool,Method.wordCheck,d6CheckBool_iff]
  | _ => simp [Method.wordCheckBool,Method.wordCheck,d7CheckBool_iff]

private def RunReceipt.checkedPriceBool (s : RunReceipt) (price : ℤ→ℕ) (profile : ℕ→ℕ→ℕ) (i a j : ℕ) : Bool :=
  let m := (s.shape.legalShape i s.last a).withPrice price i s.last a
  letI : Decidable (m.shiftFits s.last s.count) := by
    cases m <;> unfold Method.shiftFits <;> infer_instance
  letI : Decidable (s.sameDensity j) := by unfold RunReceipt.sameDensity; infer_instance
  decide (0<s.count) && decide (s.stop ≤ D9Terminal.lastBit j+1) && decide (s.sameDensity j) &&
    decide (m.shiftFits s.last s.count) && m.wordCheckBool (s.density profile j) (D9TerminalFirst.primeDensityWord i)
      s.quote s.roots && decide (m.debitCheck s.last s.count s.quote s.debit)

private theorem RunReceipt.checkedPriceBool_iff (s : RunReceipt) (price : ℤ→ℕ) (profile : ℕ→ℕ→ℕ) (i a j : ℕ) :
    s.checkedPriceBool price profile i a j=true ↔ s.checkedPrice price profile i a j := by
  simp [RunReceipt.checkedPriceBool,RunReceipt.checkedPrice,Bool.and_eq_true,Method.wordCheckBool_iff,and_assoc]

def RunReceipt.checkPriceRow (price : ℤ→ℕ) (profile : ℕ→ℕ→ℕ)
    (i a j : ℕ) : List RunReceipt → ℕ → Bool
  | [], first => decide (first=D9Terminal.lastBit j+1)
  | head::tail, first => decide (head.start=first) && head.checkedPriceBool price profile i a j &&
      checkPriceRow price profile i a j tail head.stop

theorem RunReceipt.checkPriceRow_sound {entries : Array PowerEntry} {lookup price : ℤ→ℕ}
    (saved : ∀ m, price m=registryWord entries lookup m) (profile : ℕ→ℕ→ℕ) (i a j : ℕ)
    (rs : List RunReceipt) (first : ℕ) :
    checkPriceRow price profile i a j rs first=true ↔ checkedRow entries lookup profile i a j rs first := by
  rw [←checkedPriceRow_iff saved]
  induction rs generalizing first with
  | nil => simp [checkPriceRow,checkedPriceRow]
  | cons head tail ih =>
    simp [checkPriceRow,checkedPriceRow,checkedPriceBool_iff,ih,Bool.and_eq_true,and_assoc]

#print axioms RunReceipt.checkPriceRow_sound

end OppermannP2.D9CoarseProfile
