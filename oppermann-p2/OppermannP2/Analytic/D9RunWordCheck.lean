import OppermannP2.Analytic.D9RunPricing

/-! Check right-end fees by squaring the proposed roots. The certificate
need not run the integer square-root algorithm for each occurrence. -/

namespace OppermannP2.D9CoarseProfile

open Real BrunBudget

private theorem upperRoot_le {x bound : ℕ} (checked : x ≤ bound^2) : upperRoot x ≤ bound := by
  have rootLe : x.sqrt ≤ bound := by
    have successor : x<(bound+1)^2 := checked.trans_lt
      (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide))
    exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr successor)
  unfold upperRoot
  dsimp only
  split_ifs with under
  · have rootLt : x.sqrt<bound := by
      by_contra! reverse
      have squares := Nat.pow_le_pow_left reverse 2
      omega
    exact Nat.succ_le_iff.mpr rootLt
  · exact rootLe

private theorem ceilDiv_mono {x y : ℕ} (h : x ≤ y) (d : ℕ) : ceilDiv x d ≤ ceilDiv y d :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h _) _)

private theorem productWord_mono {a b A B : ℕ} (first : a ≤ A) (second : b ≤ B) :
    productWord a b ≤ productWord A B := ceilDiv_mono (Nat.mul_le_mul first second) unit

private theorem scaleWord_mono {x y : ℕ} (h : x ≤ y) (c d : ℕ) : scaleWord x c d ≤ scaleWord y c d :=
  ceilDiv_mono (Nat.mul_le_mul_right c h) d

structure RootBounds where
  density : ℕ
  positive : ℕ
  negative : ℕ
  length : ℕ
  norm : ℕ

def d6WordCheck (w : Powers) (rho tau quote : ℕ) (roots : RootBounds) : Prop :=
  let d := scaleWord w.diagonal 255 100
  let p := productWord roots.positive (scaleWord w.positive 66 10)
  let n := productWord roots.negative (scaleWord w.negative 2782 100)
  productWord rho tau*unit ≤ roots.density^2 ∧ rho*unit ≤ roots.positive^2 ∧
    roots.positive*unit ≤ roots.negative^2 ∧ productWord roots.density (d+p+n) ≤ quote

instance (w : Powers) (rho tau quote : ℕ) (roots : RootBounds) : Decidable (d6WordCheck w rho tau quote roots) := by
  unfold d6WordCheck
  infer_instance

theorem d6WordCheck_sound {w : Powers} {rho tau quote : ℕ} {roots : RootBounds}
    (check : d6WordCheck w rho tau quote roots) : BrunD6Budget.word w rho tau ≤ quote := by
  obtain ⟨density,positive,negative,last⟩ := check
  have p := upperRoot_le positive
  have n := upperRoot_le ((Nat.mul_le_mul_right unit p).trans negative)
  apply le_trans _ last
  unfold BrunD6Budget.word
  apply productWord_mono (upperRoot_le density)
  exact Nat.add_le_add (Nat.add_le_add le_rfl (productWord_mono p le_rfl)) (productWord_mono n le_rfl)

def d7WordCheck (w : Powers) (alpha beta rho tau quote : ℕ) (roots : RootBounds) : Prop :=
  let d := scaleWord w.diagonal 255 100
  let p := scaleWord (productWord roots.positive w.positive) 972 100
  let n := scaleWord (productWord roots.negative w.negative) 2620 100
  productWord rho tau*unit ≤ roots.density^2 ∧ alpha*unit ≤ roots.positive^2 ∧ beta*unit ≤ roots.negative^2 ∧
    (unit+w.lengthRatio)*unit ≤ roots.length^2 ∧ d^2+p^2+n^2 ≤ roots.norm^2 ∧
    productWord roots.density (productWord roots.length roots.norm) ≤ quote

instance (w : Powers) (alpha beta rho tau quote : ℕ) (roots : RootBounds) :
    Decidable (d7WordCheck w alpha beta rho tau quote roots) := by
  unfold d7WordCheck
  infer_instance

theorem d7WordCheck_sound {w : Powers} {alpha beta rho tau quote : ℕ} {roots : RootBounds}
    (check : d7WordCheck w alpha beta rho tau quote roots) : markedRectangleWord w alpha beta rho tau ≤ quote := by
  obtain ⟨density,positive,negative,length,norm,last⟩ := check
  have p := scaleWord_mono (productWord_mono (upperRoot_le positive) (le_refl w.positive)) 972 100
  have n := scaleWord_mono (productWord_mono (upperRoot_le negative) (le_refl w.negative)) 2620 100
  have square := Nat.add_le_add (Nat.add_le_add (le_refl ((scaleWord w.diagonal 255 100)^2))
    (Nat.pow_le_pow_left p 2)) (Nat.pow_le_pow_left n 2)
  apply le_trans _ last
  unfold markedRectangleWord rectangleWord
  exact productWord_mono (upperRoot_le density) (productWord_mono (upperRoot_le length)
    (upperRoot_le (square.trans norm)))

def Method.wordCheck (method : Method) (tau rho quote : ℕ) (roots : RootBounds) : Prop :=
  match method with
  | .early => 1 ≤ quote
  | .direct first second => directWord tau rho first second ≤ quote
  | .d6 false w => d6WordCheck w tau rho quote roots
  | .d6 true w => d6WordCheck w rho tau quote roots
  | .ordinary _ w => d7WordCheck w ordinaryPositiveWord ordinaryNegativeWord tau rho quote roots
  | .prime j w lag => d7WordCheck w (primePositiveWord j) (primeNegativeWord j lag) rho tau quote roots

instance (method : Method) (tau rho quote : ℕ) (roots : RootBounds) : Decidable (method.wordCheck tau rho quote roots) := by
  cases method with
  | d6 side _ => cases side <;> unfold Method.wordCheck <;> infer_instance
  | _ => unfold Method.wordCheck; infer_instance

theorem Method.wordCheck_sound {method : Method} {rho tau quote : ℕ} {roots : RootBounds}
    (check : method.wordCheck tau rho quote roots) : method.word tau rho ≤ quote := by
  cases method with
  | early => exact check
  | direct => exact check
  | d6 side _ => cases side <;> exact d6WordCheck_sound check
  | ordinary => exact d7WordCheck_sound check
  | prime => exact d7WordCheck_sound check

def Method.debitCheck (method : Method) (last count quote debit : ℕ) : Prop :=
  match method with
  | .early => quote*count ≤ debit
  | .ordinary shift _ =>
    let x := 2^(last+1-count-shift)
    let y := 2^(last-shift)
    (quote*runNumerator count)^2*(x+1)*y ≤ (debit*runDenominator count)^2*x*(y+1)
  | _ => runDebit quote count ≤ debit

instance (method : Method) (last count quote debit : ℕ) : Decidable (method.debitCheck last count quote debit) := by
  cases method <;> unfold Method.debitCheck <;> infer_instance

private theorem value_le_value {a b : ℕ} (bound : a ≤ b) : value a ≤ value b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr bound) (by positivity)

private theorem Method.runFactor_nonneg (method : Method) (last count : ℕ) : 0 ≤ method.runFactor last count := by
  have geometric : (0:ℝ) ≤ (1-(177/250:ℝ)^count)/(1-177/250) :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) (by norm_num)
  cases method with
  | early => exact Nat.cast_nonneg _
  | ordinary => exact mul_nonneg (div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) geometric
  | direct | d6 | prime => exact geometric

theorem Method.debitCheck_sound {method : Method} {last count quote debit : ℕ}
    (positive : 0<count) (fitted : method.shiftFits last count)
    (check : method.debitCheck last count quote debit) :
    value quote*method.runFactor last count ≤ value debit := by
  have standard (h : runDebit quote count ≤ debit) :
      value quote*((1-(177/250:ℝ)^count)/(1-177/250)) ≤ value debit :=
    (runDebit_sound quote count).trans (value_le_value h)
  cases method with
  | early =>
    have bound : value (quote*count) ≤ value debit := value_le_value check
    change value quote*(count:ℝ) ≤ _
    convert bound using 1
    unfold value
    push_cast
    ring
  | direct | d6 | prime => exact standard check
  | ordinary shift words =>
    have left : shift ≤ last+1-count := fitted
    have right : shift ≤ last := by omega
    rw [Method.runFactor, ←mul_assoc]
    exact ordinaryRunDebit_sound left right check

theorem Method.run_quote_sound {method : Method} {last count tau rho quote debit : ℕ} {roots : RootBounds}
    (positive : 0<count) (fitted : method.shiftFits last count)
    (wordCheck : method.wordCheck tau rho quote roots) (runCheck : method.debitCheck last count quote debit) :
    value (method.word tau rho)*method.runFactor last count ≤ value debit :=
  (mul_le_mul_of_nonneg_right (value_le_value (Method.wordCheck_sound wordCheck))
    (method.runFactor_nonneg last count)).trans (Method.debitCheck_sound positive fitted runCheck)

#print axioms Method.wordCheck_sound
#print axioms Method.run_quote_sound

end OppermannP2.D9CoarseProfile
