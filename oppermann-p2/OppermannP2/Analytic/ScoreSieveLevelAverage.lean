import OppermannP2.Analytic.ScoreTieFourier
import OppermannP2.Analytic.ScoreSievePacketBudget

/-! A common triangular shift keeps the Fourier frequency sum in the
joint product of the comparison gates. -/

namespace OppermannP2.ScoreSieveLevelAverage

open Finset Complex LegendreP2.Comparison
open private bounded_ext from OppermannP2.Analytic.ScoreSieveWordMasksTransport
open scoped Classical

noncomputable section

def boxPhase {N : ℕ} [NeZero N] (W : ℕ) (frequency : ZMod N) : ℂ :=
  (W : ℂ)⁻¹ * ∑ u ∈ range W, ZMod.stdAddChar (frequency*(u : ZMod N))

private theorem sum_character {N : ℕ} [NeZero N] {ι : Type*} (s : Finset ι) (f : ι → ZMod N) :
    ZMod.stdAddChar (∑ j ∈ s, f j) = ∏ j ∈ s, ZMod.stdAddChar (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert j rest fresh ih =>
    rw [sum_insert fresh,prod_insert fresh,AddChar.map_add_eq_mul,ih]

private theorem shift_phase {N : ℕ} [NeZero N] (W : ℕ) (t : ZMod N) :
    (W : ℂ)⁻¹^2 * (∑ u ∈ range W, ∑ v ∈ range W,
      ZMod.stdAddChar (t*((u : ZMod N)+(v : ZMod N)))) = boxPhase W t ^ 2 := by
  simp_rw [mul_add,AddChar.map_add_eq_mul,← mul_sum]
  rw [← sum_mul]
  unfold boxPhase
  ring

private theorem shift_product {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (a : ι → ZMod N → ℂ) (address : ι → ZMod N) (s : ZMod N) (f : ι → ZMod N) :
    (∏ j, a j (f j)*ZMod.stdAddChar (f j*(address j+s))) =
      (∏ j, a j (f j)*ZMod.stdAddChar (f j*address j))*
        ZMod.stdAddChar ((∑ j, f j)*s) := by
  rw [sum_mul, sum_character, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rw [mul_assoc, ← AddChar.map_add_eq_mul, mul_add]

/-- Averaging the common shift before taking norms couples the formerly
independent Fourier frequencies through their sum. -/
theorem joint_shift_expansion {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι] (W : ℕ)
    (a : ι → ZMod N → ℂ) (address : ι → ZMod N) :
    (W : ℂ)⁻¹^2 * (∑ u ∈ range W, ∑ v ∈ range W, ∏ j,
      ∑ f : ZMod N, a j f*ZMod.stdAddChar (f*(address j+(u : ZMod N)+(v : ZMod N)))) =
    ∑ frequencies : ι → ZMod N,
      (∏ j, a j (frequencies j)*ZMod.stdAddChar (frequencies j*address j))*
        boxPhase W (∑ j, frequencies j)^2 := by
  simp_rw [add_assoc (address _), Fintype.prod_sum, shift_product]
  simp_rw [sum_comm (s:=range W) (t:=univ)]
  rw [mul_sum]
  apply sum_congr rfl
  intro f _
  simp_rw [← mul_sum]
  rw [mul_left_comm, shift_phase]

#print axioms joint_shift_expansion

def jointShiftCost {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι] (W : ℕ)
    (a : ι → ZMod N → ℂ) : ℝ :=
  ∑ f : ι → ZMod N, (∏ j, ‖a j (f j)‖)*‖boxPhase W (∑ j, f j)‖^2

/-- Fourier transform of the truncated shift measure. The coefficient is
local to the row and is retained inside the row factor of the expansion. -/
def rowPhase {N : ℕ} [NeZero N] (W : ℕ) (weight : ℕ → ℂ) (t : ZMod N) : ℂ :=
  (W:ℂ)⁻¹^2 * ∑ u ∈ range W, ∑ v ∈ range W,
    weight (u+v) * ZMod.stdAddChar (t * ((u:ZMod N)+(v:ZMod N)))

private theorem weighted_shift_expansion {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (W : ℕ) (weight : ℕ → ℂ) (a : ι → ZMod N → ℂ) (address rate : ι → ZMod N) :
    ((W : ℂ)⁻¹^2 * ∑ u ∈ range W, ∑ v ∈ range W, weight (u+v) * ∏ l,
      ∑ t : ZMod N, a l t * ZMod.stdAddChar (t * (address l + rate l*((u:ZMod N)+(v:ZMod N))))) =
    ∑ f : ι → ZMod N, (∏ l, a l (f l) * ZMod.stdAddChar (f l * address l)) *
      rowPhase W weight (∑ l, f l * rate l) := by
  have step (u v : ℕ) :
      weight (u+v) * (∏ l, ∑ t : ZMod N, a l t * ZMod.stdAddChar
        (t * (address l+rate l*((u:ZMod N)+(v:ZMod N))))) =
      ∑ f : ι → ZMod N, (∏ l, a l (f l) * ZMod.stdAddChar (f l * address l)) *
        (weight (u+v) * ZMod.stdAddChar ((∑ l, f l * rate l) * ((u:ZMod N)+(v:ZMod N)))) := by
    rw [Fintype.prod_sum]
    rw [mul_sum]
    apply sum_congr rfl
    intro f _
    have h : (∏ l, a l (f l) * ZMod.stdAddChar (f l * (address l+rate l*((u:ZMod N)+(v:ZMod N))))) =
        (∏ l, a l (f l) * ZMod.stdAddChar (f l * address l)) *
          ZMod.stdAddChar ((∑ l, f l * rate l) * ((u:ZMod N)+(v:ZMod N))) := by
      rw [sum_mul, sum_character, ← prod_mul_distrib]
      apply prod_congr rfl
      intro l _
      rw [mul_assoc, ← AddChar.map_add_eq_mul]
      congr 2
      ring
    rw [h]
    ring
  simp_rw [step]
  simp_rw [sum_comm (s := range W) (t := univ)]
  rw [mul_sum]
  apply sum_congr rfl
  intro f _
  simp_rw [← mul_sum]
  unfold rowPhase
  ring

/-- Each comparison contributes its own multiple of the shared shift.
An unshifted order comparison contributes zero to the resulting phase.
Both axes can carry endpoint differences or other local coefficients. -/
theorem transport_shifted_factors {N : ℕ} [NeZero N] {ι α β : Type*}
    [Fintype ι] (W : ℕ) (rate : ι → ZMod N) (a : ι → ZMod N → ℂ)
    (left : ι → α → ZMod N) (right : ι → β → ZMod N)
    (rowCoeff : ι → α → ZMod N → ℂ) (rowBound : ι → ZMod N → ℝ)
    (hnrow : ∀ l t, 0 ≤ rowBound l t)
    (hrow : ∀ l i t, ‖rowCoeff l i t‖ ≤ rowBound l t)
    (column : ι → β → ZMod N → ℂ) (columnBound : ι → ZMod N → ℝ)
    (hncol : ∀ l t, 0 ≤ columnBound l t)
    (hcol : ∀ l j t, ‖column l j t‖ ≤ columnBound l t)
    (weight : α → ℕ → ℂ) (envelope : ZMod N → ℝ)
    (envelope_nonneg : ∀ t, 0 ≤ envelope t)
    (phaseBound : ∀ i t, ‖rowPhase W (weight i) t‖ ≤ envelope t)
    {I : Finset α} {J : Finset β} {K : α → β → ℂ} {S : ℝ} (hK : Bounded I J K S) :
    Bounded I J (fun i j =>
      ((W : ℂ)⁻¹^2 * ∑ u ∈ range W, ∑ v ∈ range W, weight i (u+v) * ∏ l,
        ∑ t : ZMod N, (a l t * rowCoeff l i t * column l j t) * ZMod.stdAddChar
          (t * (left l i+right l j+rate l*((u:ZMod N)+(v:ZMod N))))) * K i j)
      ((∑ f : ι → ZMod N, (∏ l, ‖a l (f l)‖ * rowBound l (f l) * columnBound l (f l)) *
        envelope (∑ l, f l * rate l)) * S) := by
  let freq (f : ι → ZMod N) := ∑ l, f l * rate l
  let C (f : ι → ZMod N) := ∏ l, a l (f l)
  let A (f : ι → ZMod N) (i : α) := ∏ l, rowCoeff l i (f l) * ZMod.stdAddChar (f l * left l i)
  let L (f : ι → ZMod N) (i : α) :=
    A f i * rowPhase W (weight i) (freq f)
  let R (f : ι → ZMod N) (j : β) :=
    ∏ l, column l j (f l) * ZMod.stdAddChar (f l * right l j)
  let CR (f : ι → ZMod N) := ∏ l, columnBound l (f l)
  let CL (f : ι → ZMod N) := (∏ l, rowBound l (f l)) * envelope (freq f)
  let val (f : ι → ZMod N) (i : α) (j : β) := C f * (L f i * R f j * K i j)
  have unit (z : ZMod N) : ‖(ZMod.stdAddChar z : ℂ)‖ = 1 := Circle.norm_coe _
  have leftBound (f : ι → ZMod N) (i : α) : ‖L f i‖ ≤ CL f := by
    simp only [L, A, CL, norm_mul, Complex.norm_prod, unit, mul_one]
    exact mul_le_mul (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => hrow l i (f l)))
      (phaseBound i (freq f)) (norm_nonneg _) (prod_nonneg fun l _ => hnrow l (f l))
  have rightBound (f : ι → ZMod N) (j : β) : ‖R f j‖ ≤ CR f := by
    simp only [R, CR, Complex.norm_prod, norm_mul, unit, mul_one]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => hcol l j (f l))
  have single (f : ι → ZMod N) : Bounded I J (val f)
      ((‖C f‖ * CR f * CL f) * S) := by
    intro u v hu hv
    have e0 : 0 ≤ CL f := mul_nonneg (prod_nonneg fun l _ => hnrow l (f l)) (envelope_nonneg _)
    by_cases zero : CL f = 0
    · have lh (i : α) : L f i = 0 := norm_le_zero_iff.mp (zero ▸ leftBound f i)
      simp [val, lh, zero]
    have cr0 : 0 ≤ CR f := prod_nonneg (fun l _ => hncol l (f l))
    by_cases empty : CR f = 0
    · have rh (j : β) : R f j = 0 := norm_le_zero_iff.mp (empty ▸ rightBound f j)
      simp [val, rh, empty]
    have ep := lt_of_le_of_ne e0 (Ne.symm zero)
    let scale : ℂ := (CL f:ℝ)
    have sn : scale ≠ 0 := Complex.ofReal_ne_zero.mpr zero
    have normScale : ‖scale‖ = CL f := by simp [scale, abs_of_pos ep]
    let colScale : ℂ := (CR f : ℝ)
    have csn : colScale ≠ 0 := Complex.ofReal_ne_zero.mpr empty
    have normColScale : ‖colScale‖ = CR f := by simp [colScale, abs_of_nonneg cr0]
    let l (i : α) := L f i / scale
    let r (j : β) := R f j / colScale
    have test := ScoreSieveWordMasks.transport_local hK l r
      (fun i => by rw [show l i = L f i / scale from rfl, norm_div, normScale];
                   exact (div_le_one ep).mpr (leftBound f i))
      (fun j => by rw [show r j = R f j / colScale from rfl, norm_div, normColScale]
                   exact (div_le_one (lt_of_le_of_ne cr0 (Ne.symm empty))).mpr (rightBound f j))
    have rearrange i j : u i*v j*val f i j =
        (C f * colScale * scale) * (u i*v j*(l i*r j*K i j)) := by
      have eqL : scale * l i = L f i := by dsimp [l]; exact mul_div_cancel₀ _ sn
      have eqR : colScale * r j = R f j := by dsimp [r]; exact mul_div_cancel₀ _ csn
      simp only [val, ← eqL, ← eqR]
      ring
    simp_rw [rearrange, ← mul_sum]
    rw [norm_mul, norm_mul, norm_mul, normScale, normColScale]
    exact mul_le_mul_of_nonneg_left (test u v hu hv) (mul_nonneg (mul_nonneg (norm_nonneg _) cr0) e0)
  have summed := ScoreSieveWordMasks.transport_packet_sum (univ : Finset (ι → ZMod N))
    val (fun f => (‖C f‖ * CR f * CL f)*S) (fun f _ => single f)
  rw [← sum_mul] at summed
  have cost (f : ι → ZMod N) : ‖C f‖ * CR f * CL f =
      (∏ l, ‖a l (f l)‖ * rowBound l (f l) * columnBound l (f l)) * envelope (freq f) := by
    simp only [C, CR, CL, Complex.norm_prod, prod_mul_distrib]
    ring
  simp only [cost, freq] at summed
  apply bounded_ext summed
  intro i j
  rw [weighted_shift_expansion, sum_mul]
  apply sum_congr rfl
  intro f _
  have phases : (∏ l, (a l (f l) * rowCoeff l i (f l) * column l j (f l)) *
      ZMod.stdAddChar (f l * (left l i+right l j))) =
      C f * (A f i * R f j) := by
    dsimp only [C, A, R]
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro l _
    rw [mul_add, AddChar.map_add_eq_mul]
    ring
  rw [phases]
  dsimp only [val,L,freq]
  ring

#print axioms transport_shifted_factors

/-- Comparisons whose shift rate is zero are paid by their individual
Fourier masses. The shared shift cost is kept for the remaining gates. -/
theorem static_cost_factors {N : ℕ} [NeZero N] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rate : ι → ZMod N) (a : ι → ZMod N → ℝ) (b : κ → ZMod N → ℝ)
    (envelope : ZMod N → ℝ) :
    (∑ f : (ι ⊕ κ) → ZMod N, (∏ l, Sum.elim a b l (f l)) *
      envelope (∑ l, f l * Sum.elim rate (fun _ => 0) l)) =
    (∑ f : ι → ZMod N, (∏ l, a l (f l)) * envelope (∑ l, f l * rate l)) *
      ∏ l, ∑ t : ZMod N, b l t := by
  let e := Equiv.sumArrowEquivProdArrow ι κ (ZMod N)
  rw [← e.symm.sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.prod_sum_type, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    e, Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr,
    mul_zero, sum_const_zero, add_zero]
  rw [Fintype.prod_sum, sum_mul]
  apply sum_congr rfl
  intro f _
  rw [mul_sum]
  apply sum_congr rfl
  intro g _
  ring

#print axioms static_cost_factors

private theorem flip_bound {α β : Type*} {I : Finset α} {J : Finset β}
    {K : α → β → ℂ} {S : ℝ} (hK : Bounded I J K S) :
    Bounded J I (fun j i => K i j) S := by
  intro v u hv hu
  rw [sum_comm]
  simpa only [mul_comm (v _)] using hK u v hu hv

/-- The prefix rank truncation and fused interval endpoints can both
depend on the same physical column. -/
theorem transport_column_clipped_factors {N : ℕ} [NeZero N] {ι α β : Type*}
    [Fintype ι] (W : ℕ) (rate : ι → ZMod N) (a : ι → ZMod N → ℂ)
    (left : ι → α → ZMod N) (right : ι → β → ZMod N)
    (column : ι → β → ZMod N → ℂ) (columnBound : ι → ZMod N → ℝ)
    (hncol : ∀ l t, 0 ≤ columnBound l t)
    (hcol : ∀ l j t, ‖column l j t‖ ≤ columnBound l t)
    (weight : β → ℕ → ℂ) (envelope : ZMod N → ℝ)
    (envelope_nonneg : ∀ t, 0 ≤ envelope t)
    (phaseBound : ∀ j t, ‖rowPhase W (weight j) t‖ ≤ envelope t)
    {I : Finset α} {J : Finset β} {K : α → β → ℂ} {S : ℝ} (hK : Bounded I J K S) :
    Bounded I J (fun i j =>
      ((W : ℂ)⁻¹^2 * ∑ u ∈ range W, ∑ v ∈ range W, weight j (u+v) * ∏ l,
        ∑ t : ZMod N, (a l t * column l j t) * ZMod.stdAddChar
          (t * (left l i+right l j+rate l*((u:ZMod N)+(v:ZMod N))))) * K i j)
      ((∑ f : ι → ZMod N, (∏ l, ‖a l (f l)‖ * columnBound l (f l)) *
        envelope (∑ l, f l * rate l)) * S) := by
  have h := transport_shifted_factors W rate a right left column columnBound hncol hcol
    (fun _ _ _ => 1) (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ _ _ => by simp)
    weight envelope envelope_nonneg phaseBound (flip_bound hK)
  simpa only [mul_one, add_comm (right _ _)] using flip_bound h

#print axioms transport_column_clipped_factors

/-- All comparisons have the same shift and only the column carries
endpoint coefficients. -/
theorem transport_weighted_joint_shift_columns {N : ℕ} [NeZero N] {ι α β : Type*}
    [Fintype ι] (W : ℕ) (a : ι → ZMod N → ℂ)
    (left : ι → α → ZMod N) (right : ι → β → ZMod N)
    (column : ι → β → ZMod N → ℂ) (columnBound : ι → ZMod N → ℝ)
    (hncol : ∀ l t, 0 ≤ columnBound l t)
    (hcol : ∀ l j t, ‖column l j t‖ ≤ columnBound l t)
    (weight : α → ℕ → ℂ) (envelope : ZMod N → ℝ)
    (envelope_nonneg : ∀ t, 0 ≤ envelope t)
    (phaseBound : ∀ i t, ‖rowPhase W (weight i) t‖ ≤ envelope t)
    {I : Finset α} {J : Finset β} {K : α → β → ℂ} {S : ℝ} (hK : Bounded I J K S) :
    Bounded I J (fun i j =>
      ((W : ℂ)⁻¹^2 * ∑ u ∈ range W, ∑ v ∈ range W, weight i (u+v) * ∏ l,
        ∑ t : ZMod N, (a l t * column l j t) * ZMod.stdAddChar
          (t * (left l i+right l j+(u:ZMod N)+(v:ZMod N)))) * K i j)
      ((∑ f : ι → ZMod N, (∏ l, ‖a l (f l)‖ * columnBound l (f l)) *
        envelope (∑ l, f l)) * S) := by
  simpa only [mul_one, one_mul, ← add_assoc] using
    transport_shifted_factors W (fun _ => 1) a left right (fun _ _ _ => 1) (fun _ _ => 1)
      (fun _ _ => zero_le_one) (fun _ _ _ => by simp) column columnBound hncol hcol
      weight envelope envelope_nonneg phaseBound hK

#print axioms transport_weighted_joint_shift_columns

/-- Row-local stopping contributes an envelope on the Fourier transform
of the truncated shift, with no extra comparison frequency. -/
theorem transport_weighted_joint_shift {N : ℕ} [NeZero N] {ι α β : Type*} [Fintype ι]
    (W : ℕ) (a : ι → ZMod N → ℂ) (left : ι → α → ZMod N) (right : ι → β → ZMod N)
    (weight : α → ℕ → ℂ) (envelope : ZMod N → ℝ)
    (envelope_nonneg : ∀ t, 0 ≤ envelope t)
    (phaseBound : ∀ i t, ‖rowPhase W (weight i) t‖ ≤ envelope t)
    {I : Finset α} {J : Finset β} {K : α → β → ℂ} {S : ℝ} (hK : Bounded I J K S) :
    Bounded I J (fun i j =>
      ((W : ℂ)⁻¹^2 * ∑ u ∈ range W, ∑ v ∈ range W, weight i (u+v) * ∏ l,
        ∑ t : ZMod N, a l t * ZMod.stdAddChar
          (t * (left l i+right l j+(u:ZMod N)+(v:ZMod N)))) * K i j)
      ((∑ f : ι → ZMod N, (∏ l, ‖a l (f l)‖) * envelope (∑ l, f l)) * S) := by
  simpa only [mul_one] using transport_weighted_joint_shift_columns W a left right
    (fun _ _ _ => 1) (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ _ _ => by simp)
    weight envelope envelope_nonneg phaseBound hK

#print axioms transport_weighted_joint_shift

private theorem rowPhase_full {N : ℕ} [NeZero N] (W : ℕ) (s : ZMod N) :
    rowPhase W (fun _ => 1) s = boxPhase W s ^ 2 := by
  unfold rowPhase
  simp only [one_mul]
  exact shift_phase W s

/-- The shared Fourier costs control the separated bilinear norm of the
shifted masks on any pair of finite axes. -/
theorem transport_joint_shift {N : ℕ} [NeZero N] {ι α β : Type*} [Fintype ι]
    (W : ℕ) (a : ι → ZMod N → ℂ) (left : ι → α → ZMod N) (right : ι → β → ZMod N)
    {I : Finset α} {J : Finset β} {K : α → β → ℂ} {S : ℝ} (hK : Bounded I J K S) :
    Bounded I J (fun i j =>
      ((W : ℂ)⁻¹^2 * (∑ u ∈ range W, ∑ v ∈ range W, ∏ l,
        ∑ t : ZMod N, a l t*ZMod.stdAddChar (t*(left l i+right l j+(u : ZMod N)+(v : ZMod N)))))*K i j)
      (jointShiftCost W a*S) := by
  simpa only [rowPhase_full, norm_pow, one_mul, jointShiftCost] using
    transport_weighted_joint_shift W a left right (fun _ _ => 1)
      (fun s => ‖boxPhase W s‖ ^ 2) (fun _ => sq_nonneg _)
      (fun _ s => by rw [rowPhase_full, norm_pow]) hK

#print axioms transport_joint_shift

end
end OppermannP2.ScoreSieveLevelAverage
