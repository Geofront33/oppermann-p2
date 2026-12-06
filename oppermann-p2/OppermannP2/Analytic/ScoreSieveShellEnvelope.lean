import OppermannP2.Analytic.ScoreSieveDyadicBudgetPrices
import Mathlib.Algebra.Order.Field.GeomSum

/-! Reindex the D7 rectangle prices by integral distances from the
degree cap and the two row endpoints. The same shell bounds hold
throughout a real height interval. -/

namespace OppermannP2.ScoreSieveShellEnvelope

open Finset Real LegendreP2.FullScore ScoreSieveDyadicBudget

noncomputable section

structure Footprint (g lower upper h : ℝ) (cell : Cell) : Prop where
  degree_le : degree cell ≤ ⌊g*h⌋₊
  lower_le : ⌊lower*h⌋₊ ≤ cell.1
  upper_le : cell.1 ≤ ⌊upper*h⌋₊

def degreeGap (g h : ℝ) (cell : Cell) : ℕ := ⌊g*h⌋₊ - degree cell
def lowerGap (lower h : ℝ) (cell : Cell) : ℕ := cell.1 - ⌊lower*h⌋₊
def upperGap (upper h : ℝ) (cell : Cell) : ℕ := ⌊upper*h⌋₊ - cell.1

theorem lower_index_injective {g lower upper h : ℝ} :
    Set.InjOn (fun p => (degreeGap g h p, lowerGap lower h p))
      {p | Footprint g lower upper h p} := by
  intro a ha b hb same
  have row : lowerGap lower h a = lowerGap lower h b := congrArg Prod.snd same
  have total : degreeGap g h a = degreeGap g h b := congrArg Prod.fst same
  have rowA := ha.lower_le
  have rowB := hb.lower_le
  have degreeA := ha.degree_le
  have degreeB := hb.degree_le
  simp only [lowerGap] at row
  simp only [degreeGap, degree] at total degreeA degreeB
  exact Prod.ext (by omega) (by omega)

theorem upper_index_injective {g lower upper h : ℝ} :
    Set.InjOn (fun p => (degreeGap g h p, upperGap upper h p))
      {p | Footprint g lower upper h p} := by
  intro a ha b hb same
  have row : upperGap upper h a = upperGap upper h b := congrArg Prod.snd same
  have total : degreeGap g h a = degreeGap g h b := congrArg Prod.fst same
  have rowA := ha.upper_le
  have rowB := hb.upper_le
  have degreeA := ha.degree_le
  have degreeB := hb.degree_le
  simp only [upperGap] at row
  simp only [degreeGap, degree] at total degreeA degreeB
  exact Prod.ext (by omega) (by omega)

private theorem lower_div_coordinate {h₀ h h₁ x : ℝ} (p : 0 < h₀)
    (left : h₀ ≤ h) (right : h ≤ h₁) : min (x/h₀) (x/h₁) ≤ x/h := by
  rcases le_or_gt 0 x with hn | hp
  · exact (min_le_right _ _).trans (div_le_div_of_nonneg_left hn (p.trans_le left) right)
  · have bound := div_le_div_of_nonneg_left (neg_nonneg.mpr hp.le) p left
    exact (min_le_left _ _).trans (by simpa only [neg_div, neg_neg] using neg_le_neg bound)

/-- Index projection at the diagonal endpoint, including the shell
meeting the lower boundary whose displacement may have negative sign. -/
theorem lower_row_window {g lower upper h h₀ h₁ : ℝ} {cell : Cell}
    (positive : 0 < h₀) (left : h₀ ≤ h) (right : h ≤ h₁) (lowerNN : 0 ≤ lower)
    (fit : Footprint g lower upper h cell) :
    lower + min (((lowerGap lower h cell:ℝ)-1)/h₀) (((lowerGap lower h cell:ℝ)-1)/h₁)
        ≤ (cell.1:ℝ)/h ∧
      (cell.1:ℝ)/h ≤ lower + (lowerGap lower h cell:ℝ)/h₀ := by
  have hp := positive.trans_le left
  have he : (⌊lower*h⌋₊:ℝ) + (lowerGap lower h cell:ℝ) = (cell.1:ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le fit.lower_le)
  have lf := Nat.lt_floor_add_one (lower*h)
  have uf := Nat.floor_le (mul_nonneg lowerNN hp.le)
  constructor
  · apply (add_le_add_right (lower_div_coordinate positive left right) lower).trans ?_
    rw [add_comm]
    apply (le_div_iff₀ hp).mpr
    rw [add_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [he, lf]
  · calc
      _ ≤ lower + (lowerGap lower h cell:ℝ)/h := by
        apply (div_le_iff₀ hp).mpr
        rw [add_mul, div_mul_cancel₀ _ hp.ne']
        linarith only [he, uf]
      _ ≤ _ := by
        gcongr

/-- Index projection at the positive-frequency endpoint. -/
theorem upper_row_window {g lower upper h h₀ h₁ : ℝ} {cell : Cell}
    (positive : 0 < h₀) (left : h₀ ≤ h) (right : h ≤ h₁) (upperNN : 0 ≤ upper)
    (fit : Footprint g lower upper h cell) :
    upper - ((upperGap upper h cell:ℝ)+1)/h₀ ≤ (cell.1:ℝ)/h ∧
      (cell.1:ℝ)/h ≤ upper - (upperGap upper h cell:ℝ)/h₁ := by
  have hp := positive.trans_le left
  have he : (cell.1:ℝ) + (upperGap upper h cell:ℝ) = (⌊upper*h⌋₊:ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le fit.upper_le)
  have lf := Nat.lt_floor_add_one (upper*h)
  have uf := Nat.floor_le (mul_nonneg upperNN hp.le)
  constructor
  · apply (sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) positive left) upper).trans ?_
    apply (le_div_iff₀ hp).mpr
    rw [sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [he, lf]
  · apply le_trans _ (sub_le_sub_left (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp right) upper)
    apply (div_le_iff₀ hp).mpr
    rw [sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [he, uf]

/-- The column interval shares the degree deficit of the row shell. -/
theorem column_window {g lower upper h h₀ h₁ leftRow rightRow : ℝ} {cell : Cell}
    (positive : 0 < h₀) (left : h₀ ≤ h) (right : h ≤ h₁) (gNN : 0 ≤ g)
    (fit : Footprint g lower upper h cell)
    (row_lower : leftRow ≤ (cell.1:ℝ)/h) (row_upper : (cell.1:ℝ)/h ≤ rightRow) :
    g - rightRow - ((degreeGap g h cell:ℝ)+1)/h₀ ≤ (cell.2:ℝ)/h ∧
      (cell.2:ℝ)/h ≤ g - leftRow - (degreeGap g h cell:ℝ)/h₁ := by
  have hp := positive.trans_le left
  have hd : (cell.1:ℝ) + cell.2 + (degreeGap g h cell:ℝ) = (⌊g*h⌋₊:ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le fit.degree_le)
  have lf := Nat.lt_floor_add_one (g*h)
  have uf := Nat.floor_le (mul_nonneg gNN hp.le)
  have rowLo := (le_div_iff₀ hp).mp row_lower
  have rowHi := (div_le_iff₀ hp).mp row_upper
  constructor
  · apply (sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) positive left) _).trans ?_
    apply (le_div_iff₀ hp).mpr
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [hd, lf, rowHi]
  · apply le_trans _ (sub_le_sub_left (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp right) _)
    apply (div_le_iff₀ hp).mpr
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [hd, uf, rowLo]

private theorem degree_bound {g lower upper h : ℝ} {cell : Cell}
    (nonneg : 0 ≤ g*h) (fit : Footprint g lower upper h cell) :
    (degree cell:ℝ) ≤ g*h - (degreeGap g h cell:ℝ) := by
  have he : (degree cell:ℝ) + (degreeGap g h cell:ℝ) = (⌊g*h⌋₊:ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le fit.degree_le)
  linarith only [he, Nat.floor_le nonneg]

/-- The normalized column-diagonal scale decreases geometrically in
both degree deficit and the distance from the lower row endpoint. -/
theorem column_diagonal_shell {g lower upper h : ℝ} (nonneg : 0 ≤ g*h)
    {cell : Cell} (fit : Footprint g lower upper h cell) :
    sqrt (area cell * col cell) / (2:ℝ)^(h/2) ≤
      (2:ℝ)^((g-lower/2-1/2)*h + 1/2 - (degreeGap g h cell:ℝ) - (lowerGap lower h cell:ℝ)/2) := by
  have he : (⌊lower*h⌋₊:ℝ) + (lowerGap lower h cell:ℝ) = (cell.1:ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le fit.lower_le)
  have hd := degree_bound nonneg fit
  have hf := Nat.lt_floor_add_one (lower*h)
  have hdegree : (degree cell:ℝ) = (cell.1:ℝ)+cell.2 := by simp [degree]
  rw [sqrt_eq_rpow, area, col, ← pow_add, ← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← rpow_sub (by norm_num : (0:ℝ) < 2)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith only [he, hf, hd, hdegree]

/-- Dividing by the square-root height turns the positive-frequency
scale into a joint geometric moment at the opposite row endpoint. -/
theorem positive_shell {g lower upper h r r₀ : ℝ} (nonneg : 0 ≤ g*h) (upperNN : 0 ≤ upper*h)
    (r₀pos : 0 < r₀) (radius : r₀ * (2:ℝ)^(h/2) ≤ r)
    {cell : Cell} (fit : Footprint g lower upper h cell) :
    positiveScale ((2:ℝ)^h) r cell / (2:ℝ)^(h/2) ≤ r₀^(-(1/6:ℝ)) *
      (2:ℝ)^(((4*g+upper-5/2)/6)*h - (4*(degreeGap g h cell:ℝ)+(upperGap upper h cell:ℝ))/6) := by
  have p2 : 0 < (2:ℝ) := by norm_num
  have pr : 0 < r := (mul_pos r₀pos (rpow_pos_of_pos p2 _)).trans_le radius
  have he : (cell.1:ℝ) + (upperGap upper h cell:ℝ) = (⌊upper*h⌋₊:ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le fit.upper_le)
  have hd := degree_bound nonneg fit
  have hi := Nat.floor_le upperNN
  let power := ((h/2 + 4*(degree cell:ℝ) + cell.1)/6) - h/2
  have hp : positiveScale ((2:ℝ)^h) r cell / (2:ℝ)^(h/2) ≤
      ((2:ℝ)^h * area cell^4 * row cell / (r₀ * (2:ℝ)^(h/2)))^(1/6:ℝ) / (2:ℝ)^(h/2) := by
    unfold positiveScale
    apply div_le_div_of_nonneg_right _ (rpow_nonneg p2.le _)
    apply rpow_le_rpow (by unfold area row col; positivity) _ (by norm_num)
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_left ..) (by unfold area; positivity)) pr.le).trans
      (div_le_div_of_nonneg_left (by unfold area row; positivity)
        (mul_pos r₀pos (rpow_pos_of_pos p2 _)) radius)
  have eq : ((2:ℝ)^h * area cell^4 * row cell / (r₀ * (2:ℝ)^(h/2)))^(1/6:ℝ) / (2:ℝ)^(h/2) =
      r₀^(-(1/6:ℝ)) * (2:ℝ)^power := by
    unfold area row
    rw [← rpow_natCast (2:ℝ) (degree cell), ← rpow_natCast (2:ℝ) cell.1,
      ← rpow_mul_natCast p2.le, ← rpow_add p2, ← rpow_add p2,
      mul_comm r₀ ((2:ℝ)^(h/2)), div_mul_eq_div_div, ← rpow_sub p2]
    simp only [div_eq_mul_inv]
    rw [mul_comm _ r₀⁻¹, mul_rpow (inv_nonneg.mpr r₀pos.le) (rpow_nonneg p2.le _),
      inv_rpow r₀pos.le, ← rpow_neg r₀pos.le, ← rpow_mul p2.le,
      mul_assoc, ← rpow_neg p2.le, ← rpow_add p2]
    congr 2
    dsimp only [power]
    ring
  rw [eq] at hp
  apply hp.trans (mul_le_mul_of_nonneg_left _ (rpow_nonneg r₀pos.le _))
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  dsimp only [power]
  linarith only [hd, hi, he]

theorem row_diagonal_shell {g lower upper h : ℝ} (nonneg : 0 ≤ g*h) (upperNN : 0 ≤ upper*h)
    {cell : Cell} (fit : Footprint g lower upper h cell) :
    sqrt (area cell * row cell) / (2:ℝ)^(h/2) ≤
      (2:ℝ)^(((g+upper-1)/2)*h - ((degreeGap g h cell:ℝ)+(upperGap upper h cell:ℝ))/2) := by
  have he : (cell.1:ℝ) + (upperGap upper h cell:ℝ) = (⌊upper*h⌋₊:ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le fit.upper_le)
  have hd := degree_bound nonneg fit
  have hi := Nat.floor_le upperNN
  rw [sqrt_eq_rpow, area, row, ← pow_add, ← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← rpow_sub (by norm_num : (0:ℝ) < 2)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith only [he, hd, hi]

theorem reciprocal_shell {g lower upper h : ℝ} (nonneg : 0 ≤ g*h) (upperNN : 0 ≤ upper*h)
    {cell : Cell} (fit : Footprint g lower upper h cell) :
    reciprocalScale ((2:ℝ)^h) cell / (2:ℝ)^(h/2) ≤
      (2:ℝ)^(((3*g+upper-2)/2)*h - (3*(degreeGap g h cell:ℝ)+(upperGap upper h cell:ℝ))/2) := by
  have p2 : 0 < (2:ℝ) := by norm_num
  have he : (cell.1:ℝ) + (upperGap upper h cell:ℝ) = (⌊upper*h⌋₊:ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le fit.upper_le)
  have hd := degree_bound nonneg fit
  have hi := Nat.floor_le upperNN
  have mono : reciprocalScale ((2:ℝ)^h) cell ≤ sqrt (area cell^3 * row cell / (2:ℝ)^h) := by
    unfold reciprocalScale
    exact sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left ..)
      (by unfold area; positivity)) (rpow_nonneg p2.le _))
  apply (div_le_div_of_nonneg_right mono (rpow_nonneg p2.le _)).trans
  rw [sqrt_eq_rpow, area, row, ← rpow_natCast (2:ℝ) (degree cell), ← rpow_natCast (2:ℝ) cell.1,
    ← rpow_mul_natCast p2.le, ← rpow_add p2, ← rpow_sub p2, ← rpow_mul p2.le, ← rpow_sub p2]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith only [he, hd, hi]

/-- Beyond a fixed shell depth, the two coordinates sum independent
geometric tails, even when only some rectangles are occupied. -/
theorem geometric_tail (K : Finset (ℕ × ℕ)) {a b : ℝ}
    (ap : 0 ≤ a) (au : a < 1) (bp : 0 ≤ b) (bu : b < 1) (depth : ℕ)
    (beyond : ∀ p ∈ K, depth ≤ p.1) :
    ∑ p ∈ K, a^p.1*b^p.2 ≤ a^depth / ((1-a)*(1-b)) := by
  let ir := Ico depth (K.sup Prod.fst + 1)
  let jr := range (K.sup Prod.snd + 1)
  have subset : K ⊆ ir ×ˢ jr := by
    intro p hp
    exact mem_product.mpr ⟨mem_Ico.mpr ⟨beyond p hp, Nat.lt_succ_of_le (le_sup hp)⟩,
      mem_range.mpr (Nat.lt_succ_of_le (le_sup hp))⟩
  calc
    _ ≤ ∑ p ∈ ir ×ˢ jr, a^p.1*b^p.2 :=
      sum_le_sum_of_subset_of_nonneg subset (fun p _ _ => mul_nonneg (pow_nonneg ap _) (pow_nonneg bp _))
    _ = (∑ i ∈ ir, a^i) * (∑ j ∈ jr, b^j) := by
      rw [sum_product]
      simp_rw [← mul_sum]
      rw [sum_mul]
    _ ≤ (a^depth/(1-a)) * (1/(1-b)) := by
      refine mul_le_mul (geom_sum_Ico_le_of_lt_one ap au) ?_ ?_ (by positivity)
      · rw [show (1:ℝ) = b^0 by simp]
        simpa [Nat.Ico_zero_eq_range] using
          (geom_sum_Ico_le_of_lt_one (m:=0) (n:=K.sup Prod.snd+1) bp bu)
      · exact sum_nonneg (fun _ _ => pow_nonneg bp _)
    _ = _ := by rw [← mul_div_assoc, mul_one, div_div]

/-- At heights starting at 1821 both principal scales leave enough
radius for the unfurled D7 estimate, uniformly over the refined rows. -/
theorem radius_covers_shell {g lower upper h r : ℝ} {cell : Cell}
    (height : 1821 ≤ h) (gNN : 0 ≤ g) (gCap : g ≤ 0.55)
    (lowerMin : 0.132 ≤ lower) (ordered : lower ≤ upper) (upperMax : upper ≤ 0.187)
    (rad : 0.4851 * (2:ℝ)^(h/2) ≤ r) (fit : Footprint g lower upper h cell) :
    200 * balanceScale ((2:ℝ)^h) r cell ≤ r := by
  let base : ℝ := (2:ℝ)^(h/2)
  have bpos : 0 < base := rpow_pos_of_pos (by norm_num) _
  have hNN : 0 ≤ h := by linarith
  have gH := mul_nonneg gNN hNN
  have upperH := mul_nonneg (show 0 ≤ upper by linarith) hNN
  have compress (rate add : ℝ) (hr : rate ≤ -0.016) (ha : add ≤ 0.5) :
      rate*h + add ≤ -12 := by
    have bound := mul_le_mul_of_nonneg_right hr hNN
    linarith only [bound, height, ha]
  have power_cap : (2:ℝ)^(-(12:ℝ)) = 1/4096 := by
    rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have compare (exponent : ℝ) (cap : exponent ≤ -12) : (2:ℝ)^exponent ≤ 1/4096 :=
    (rpow_le_rpow_of_exponent_le (by norm_num) cap).trans_eq power_cap
  have colNN : 0 ≤ (degreeGap g h cell:ℝ) := Nat.cast_nonneg _
  have lowerNN : 0 ≤ (lowerGap lower h cell:ℝ) := Nat.cast_nonneg _
  have upperNN : 0 ≤ (upperGap upper h cell:ℝ) := Nat.cast_nonneg _
  have dr : sqrt (area cell * row cell) / base ≤ 1/4096 :=
    (row_diagonal_shell gH upperH fit).trans (compare _ (by
      have edge := compress ((g+upper-1)/2) 0 (by linarith) (by norm_num)
      linarith only [edge, colNN, upperNN]))
  have dc : sqrt (area cell * col cell) / base ≤ 1/4096 :=
    (column_diagonal_shell gH fit).trans (compare _ (by
      have edge := compress (g-lower/2-1/2) 0.5 (by linarith) le_rfl
      linarith only [edge, colNN, lowerNN]))
  have rp : reciprocalScale ((2:ℝ)^h) cell / base ≤ 1/4096 :=
    (reciprocal_shell gH upperH fit).trans (compare _ (by
      have edge := compress ((3*g+upper-2)/2) 0 (by linarith) (by norm_num)
      linarith only [edge, colNN, upperNN]))
  have radConst : (0.4851:ℝ)^(-(1/6:ℝ)) ≤ 2 := by
    apply le_of_pow_le_pow_left₀ (n:=6) (by decide) (by positivity)
    rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 0.4851),
      show (-(1/6:ℝ))*(6:ℕ) = -1 by norm_num, rpow_neg_one]
    norm_num
  have pp : positiveScale ((2:ℝ)^h) r cell / base ≤ 2*(1/4096) :=
    (positive_shell gH upperH (by norm_num : (0:ℝ) < 0.4851) rad fit).trans
      (mul_le_mul radConst (compare _ (by
        have edge := compress ((4*g+upper-5/2)/6) 0 (by linarith) (by norm_num)
        linarith only [edge, colNN, upperNN])) (rpow_nonneg (by norm_num) _) (by norm_num))
  have diag : diagonalScale cell ≤ (1/4096)*base := by
    rcases le_total (row cell) (col cell) with hrc | hcr
    · simpa only [diagonalScale, max_eq_right hrc] using (div_le_iff₀ bpos).mp dc
    · simpa only [diagonalScale, max_eq_left hcr] using (div_le_iff₀ bpos).mp dr
  have interaction : balanceScale ((2:ℝ)^h) r cell ≤ (1/1024)*base := by
    have reciproc := (div_le_iff₀ bpos).mp rp
    have pos := (div_le_iff₀ bpos).mp pp
    unfold balanceScale
    refine max_le (diag.trans ?_) (max_le ?_ (reciproc.trans ?_)) <;>
      linarith only [pos, bpos.le]
  exact (mul_le_mul_of_nonneg_left interaction (by norm_num)).trans (by
    have rd : 0.4851*base ≤ r := rad
    linarith only [rd, bpos.le])

/-- A left-endpoint bound for the linear normalization times the
exponential scale. It uses the elementary exponential inequality. -/
theorem linear_decay_at {h₀ h decay : ℝ} (positive : 0 < h₀) (left : h₀ ≤ h)
    (fast : 1 ≤ decay*h₀) : h*exp (-decay*h) ≤ h₀*exp (-decay*h₀) := by
  have d : 1/h₀ ≤ decay := (div_le_iff₀ positive).mpr fast
  have step : h / h₀ ≤ exp (decay*(h-h₀)) := by
    have bd := mul_le_mul_of_nonneg_right d (sub_nonneg.mpr left)
    rw [show (1/h₀)*(h-h₀) = h/h₀-1 by field_simp] at bd
    exact (show h/h₀ ≤ decay*(h-h₀)+1 by linarith only [bd]).trans (add_one_le_exp _)
  have inc := (div_le_iff₀ positive).mp step
  calc
    _ ≤ (exp (decay*(h-h₀))*h₀)*exp (-decay*h) :=
      mul_le_mul_of_nonneg_right inc (exp_nonneg _)
    _ = _ := by
      rw [mul_comm (exp _) h₀, mul_assoc, ← exp_add]
      congr 2
      ring

#print axioms lower_row_window
#print axioms upper_row_window
#print axioms column_window
#print axioms column_diagonal_shell
#print axioms positive_shell
#print axioms row_diagonal_shell
#print axioms reciprocal_shell
#print axioms geometric_tail
#print axioms radius_covers_shell
#print axioms linear_decay_at

end
end OppermannP2.ScoreSieveShellEnvelope
