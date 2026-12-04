import OppermannP2.Analytic.HighMarkedModes
import OppermannP2.Analytic.HighMarkedFirstRectangle

/-! Uniform D6 and D7 fixed-point bounds requiring only the full
dyadic-axis cardinality estimates. -/

namespace OppermannP2.HighMarkedModesSound

open Finset Real BrunBudget HighMarkedModes
open private HighMarkedFirstRectangle.trivial_count HighMarkedFirstRectangle.binary_cap
  HighMarkedFirstRectangle.binary_neg from OppermannP2.Analytic.HighMarkedFirstRectangle

noncomputable section

theorem value_nonneg (w : ℕ) : 0 ≤ value w := by unfold value; positivity

private theorem binary_le (x y : ℝ) (h : x ≤ y) : binaryPower x ≤ binaryPower y :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem swap (n A : ℕ) (M B : Finset ℕ) (w c : ℕ → ℝ) :
    halfTentRectangle n A M B w c = halfTentRectangle n A B M c w := by
  unfold halfTentRectangle
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro m _
  rw [mul_comm m b,mul_comm (w m) (c b)]

/-- Unshifted D6. Here the ordinary or expanded axis can be the one
whose bit drops from its endpoint. -/
theorem d6_cell {n A p t P T r last : ℕ}
    (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^14368 ≤ (n^2+2*n)^4)
    (hr : r ≤ last)
    (axes : (p=P ∧ t=r ∧ T=last) ∨ (p=r ∧ P=last ∧ t=T))
    (mode : D6 P T) (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^t) (2*2^t)) (bbox : B ⊆ Ico (2^p) (2*2^p))
    (mw : ∀ m ∈ M, |w m| ≤ 1) (bc : ∀ q ∈ B, |c q| ≤ 1) :
    |halfTentRectangle n A M B w c|/sqrt ((n:ℝ)^2+2*n) ≤
      value 2048*binaryPower (((r:ℝ)-last)/2) := by
  let δ := ((r:ℝ)-last)/2
  obtain ⟨d0,d1,d2⟩ := mode
  have e0 : (((diagonalNumerator P T P 14368):ℤ):ℝ) ≤ -280 := by exact_mod_cast d0
  have e1 : (((positiveNumerator P T P 14368):ℤ):ℝ) ≤ -1216 := by exact_mod_cast d1
  have e2 : (((negativeNumerator P T P 14368):ℤ):ℝ) ≤ -1216 := by exact_mod_cast d2
  have rle : (r:ℝ) ≤ last := Nat.cast_le.mpr hr
  have a0 : (((diagonalNumerator p t p 14368):ℤ):ℝ)/8 ≤ δ + (-(35:ℕ):ℝ) := by
    rcases axes with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      dsimp only [diagonalNumerator,δ] at e0 ⊢ <;> push_cast at e0 ⊢ <;> linarith
  have a1 : (((positiveNumerator p t p 14368):ℤ):ℝ)/32 ≤ δ + (-(38:ℕ):ℝ) := by
    rcases axes with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      dsimp only [positiveNumerator,δ] at e1 ⊢ <;> push_cast at e1 ⊢ <;> linarith
  have a2 : (((negativeNumerator p t p 14368):ℤ):ℝ)/32 ≤ δ + (-(38:ℕ):ℝ) := by
    rcases axes with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      dsimp only [negativeNumerator,δ] at e2 ⊢ <;> push_cast at e2 ⊢ <;> linarith
  have raw := BrunD6Budget.normalized (a := 14368) hn hA score M B w c mbox bbox mw bc
    (show 0 ≤ (1:ℝ) by norm_num) (show 0 ≤ (1:ℝ) by norm_num) (HighMarkedFirstRectangle.trivial_count mbox) (HighMarkedFirstRectangle.trivial_count bbox)
  simp only [mul_one,Real.sqrt_one,Real.one_rpow,one_mul] at raw
  refine raw.trans ((add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (HighMarkedFirstRectangle.binary_cap a0) (by norm_num : (0:ℝ)≤2.55))
    (mul_le_mul_of_nonneg_left (HighMarkedFirstRectangle.binary_cap a1) (by norm_num : (0:ℝ)≤6.60)))
    (mul_le_mul_of_nonneg_left (HighMarkedFirstRectangle.binary_cap a2) (by norm_num : (0:ℝ)≤27.82))).trans ?_)
  rw [HighMarkedFirstRectangle.binary_neg 35,HighMarkedFirstRectangle.binary_neg 38]
  change _ ≤ value 2048*binaryPower δ
  calc
    _ = (2.55*((1:ℝ)/2^35)+(6.60+27.82)*(1/2^38))*binaryPower δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [value,unit]) (binaryPower_pos _).le

/-- Standard D7 with the universal, unweighted lag counts. -/
theorem d7_cell {n A p t b : ℕ} (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (score : (2:ℕ)^14368 ≤ (n^2+2*n)^4) (hb : b ≤ p)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^t) (2*2^t)) (bbox : B ⊆ Ico (2^p) (2*2^p))
    (mw : ∀ m ∈ M, |w m| ≤ 1) (bc : ∀ q ∈ B, |c q| ≤ 1) :
    |halfTentRectangle n A M B w c|/sqrt ((n:ℝ)^2+2*n) ≤
      lengthFactor p b*sqrt (diagonalPart p t b 14368^2 +
        positivePart p t b 14368 (4/15)^2 + negativePart p t b 14368 (4/3)^2) := by
  have raw := halfTent_D7_quarter_score (a := 14368) hn hA hb score M B w c mbox bbox mw bc
    (show 0 ≤ (1:ℝ) by norm_num) (show 0 ≤ (1:ℝ) by norm_num)
    (show 0 ≤ (4/15:ℝ) by norm_num) (show 0 ≤ (4/3:ℝ) by norm_num)
    (HighMarkedFirstRectangle.trivial_count mbox) (HighMarkedFirstRectangle.trivial_count bbox)
    (fun _ _ => (BrunRectangle.ordinary_lag_budgets (R := 2^b) (by positivity)).1)
    (fun _ _ => (BrunRectangle.ordinary_lag_budgets (R := 2^b) (by positivity)).2)
  simpa only [mul_one,Real.sqrt_one,one_mul] using raw

/-- The D7 geometric sum can start from this common endpoint cap. -/
theorem d7_endpoint {p t limit : ℕ} (mode : D7 p t limit) :
    let b := shift p t
    lengthFactor p b*sqrt (diagonalPart p t b 14368^2 +
        positivePart p t b 14368 (4/15)^2 + negativePart p t b 14368 (4/3)^2) ≤ value 2048 := by
  intro b
  obtain ⟨bp,bl,d0,d1,d2⟩ := mode
  change b ≤ p at bp
  have e0 : (((diagonalNumerator p t b 14368):ℤ):ℝ) ≤ -304 := by exact_mod_cast d0
  have e1 : (((positiveNumerator p t b 14368):ℤ):ℝ) ≤ -1216 := by exact_mod_cast d1
  have e2 : (((negativeNumerator p t b 14368):ℤ):ℝ) ≤ -1216 := by exact_mod_cast d2
  have b0 := binary_le _ (-(38:ℕ):ℝ) (show (diagonalNumerator p t b 14368:ℝ)/8 ≤ _ by linarith)
  have b1 := binary_le _ (-(38:ℕ):ℝ) (show (positiveNumerator p t b 14368:ℝ)/32 ≤ _ by linarith)
  have b2 := binary_le _ (-(38:ℕ):ℝ) (show (negativeNumerator p t b 14368:ℝ)/32 ≤ _ by linarith)
  rw [HighMarkedFirstRectangle.binary_neg 38] at b0 b1 b2
  have alpha : sqrt (4/15:ℝ) ≤ 1 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have beta : sqrt (4/3:ℝ) ≤ 6/5 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have diag : diagonalPart p t b 14368 ≤ value 96 := by
    unfold diagonalPart
    exact (mul_le_mul_of_nonneg_left b0 (by norm_num)).trans (by norm_num [value,unit])
  have positive : positivePart p t b 14368 (4/15) ≤ value 320 := by
    unfold positivePart
    exact (mul_le_mul (mul_le_mul_of_nonneg_left alpha (by norm_num)) b1 (binaryPower_pos _).le
      (by positivity)).trans (by norm_num [value,unit])
  have negative : negativePart p t b 14368 (4/3) ≤ value 1024 := by
    unfold negativePart
    exact (mul_le_mul (mul_le_mul_of_nonneg_left beta (by norm_num)) b2 (binaryPower_pos _).le
      (by positivity)).trans (by norm_num [value,unit])
  have length : lengthFactor p b ≤ 3/2 := by
    unfold lengthFactor
    apply (Real.sqrt_le_left (by norm_num)).mpr
    have le : binaryPower ((b:ℝ)-p) ≤ binaryPower 0 :=
      binary_le _ _ (sub_nonpos.mpr (Nat.cast_le.mpr bp))
    rw [show binaryPower 0 = 1 from Real.rpow_zero _] at le
    linarith
  have geom : sqrt (diagonalPart p t b 14368^2 + positivePart p t b 14368 (4/15)^2 +
        negativePart p t b 14368 (4/3)^2) ≤ value 1100 := by
    apply (Real.sqrt_le_left (value_nonneg _)).mpr
    exact (add_le_add (add_le_add (pow_le_pow_left₀ (by unfold diagonalPart binaryPower; positivity) diag 2)
      (pow_le_pow_left₀ (by unfold positivePart binaryPower; positivity) positive 2))
      (pow_le_pow_left₀ (by unfold negativePart binaryPower; positivity) negative 2)).trans
      (by norm_num [value,unit])
  exact (mul_le_mul length geom (Real.sqrt_nonneg _) (by norm_num)).trans (by norm_num [value,unit])

end
end OppermannP2.HighMarkedModesSound
