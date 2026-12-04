import OppermannP2.HalfBlock
import LegendreP2.Elementary

/-! The integer D3 cofactor recurrence for the actual half-window tent.
A child modulus adds its score to the same address, including the original
offset. Bounds are rounded upwards individually, as in the numerical table. -/

namespace OppermannP2.HalfTable
open Finset LegendreP2 LegendreP2.BlockSieve

def scale : ℕ := 2 ^ 43

abbrev Table := Bool → ℕ → ℕ

def flip (upper : Bool) (order : ℕ) : Bool := if Even order then upper else !upper

/-- The upper and lower words for the relative cofactor error. -/
def Bounds (offset n left width : ℕ) (P : Finset ℕ) (t : Table) : Prop :=
  ∀ d s, 0 < d → d ^ 16 * 2 ^ offset ≤ 2 ^ s → s < width →
    -((t false s : ℝ) / scale) ≤ HalfBlock.T n left d P / V P - 1 ∧
    HalfBlock.T n left d P / V P - 1 ≤ (t true s : ℝ) / scale

def coeffWord (mass : ℕ) (cap : Option ℕ) (i : ℕ) : ℕ :=
  if cap.any (· < i) then 0 else (Elementary.enclose scale 1 0 mass i).2

def roundProduct (a b : ℕ) : ℕ := Elementary.up (a * b) scale

def reciprocalWord (mass : ℕ) : ℕ := Elementary.up (scale * scale) (scale - mass)

def partialWord (t : Table) (mass : ℕ) (cap : Option ℕ) (s v : ℕ) (b : Bool) : ℕ → ℕ
  | 0 => t b s
  | j + 1 => partialWord t mass cap s v b j +
      roundProduct (t (flip b (j + 1)) (s + (j + 1) * v)) (coeffWord mass cap (j + 1))

def candidate (t : Table) (mass : ℕ) (cap : Option ℕ) (s v : ℕ) (b : Bool) (j : ℕ) : ℕ :=
  roundProduct (partialWord t mass cap s v b j + coeffWord mass cap (j + 1)) (reciprocalWord mass)

/-- The last readable order, limited by the table width and explicit block
cardinality. An implicit block can use orders up through 12. -/
def lastOrder (width s v : ℕ) (cap : Option ℕ) : ℕ :=
  min (min 12 ((width - 1 - s) / v)) (cap.elim 12 (· + 1))

def best (t : Table) (mass : ℕ) (cap : Option ℕ) (s v : ℕ) (b : Bool) : ℕ → ℕ
  | 0 => if b then candidate t mass cap s v b 0 else scale
  | j + 1 =>
    if b = decide (Even (j + 1)) then
      min (best t mass cap s v b j) (candidate t mass cap s v b (j + 1))
    else best t mass cap s v b j

private def runOrders (t : Table) (sym : ℕ → ℕ) (ratio s v : ℕ) (b : Bool) : ℕ → ℕ × ℕ
  | 0 =>
    let part := t b s
    (part, if b then roundProduct (part + sym 1) ratio else scale)
  | j + 1 =>
    let prev := runOrders t sym ratio s v b j
    let part := prev.1 + roundProduct (t (flip b (j + 1)) (s + (j + 1) * v)) (sym (j + 1))
    (part, if b = decide (Even (j + 1)) then
      min prev.2 (roundProduct (part + sym (j + 2)) ratio) else prev.2)

private theorem runOrders_spec (t : Table) (mass : ℕ) (cap : Option ℕ) (s v : ℕ) (b : Bool) (j : ℕ) :
    runOrders t (coeffWord mass cap) (reciprocalWord mass) s v b j =
      (partialWord t mass cap s v b j, best t mass cap s v b j) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [runOrders, ih, partialWord, best, candidate, Nat.add_assoc]

/-- The run keeps the subtotal and best candidate together. All orders
in a block share its reciprocal multiplier and cached coefficients. -/
def next (width v mass : ℕ) (cap : Option ℕ) (t : Table) : Table :=
  let words := Array.ofFn fun j : Fin 14 => coeffWord mass cap j
  let sym := fun j => match words[j]? with
    | some w => w
    | none => coeffWord mass cap j
  let ratio := reciprocalWord mass
  fun b s => (runOrders t sym ratio s v b (lastOrder width s v cap)).2

theorem next_eq_best (width v mass : ℕ) (cap : Option ℕ) (t : Table) (b : Bool) (s : ℕ) :
    next width v mass cap t b s = best t mass cap s v b (lastOrder width s v cap) := by
  have cache (j : ℕ) :
      (match (Array.ofFn fun i : Fin 14 => coeffWord mass cap i)[j]? with
      | some w => w
      | none => coeffWord mass cap j) = coeffWord mass cap j := by
    by_cases hj : j < 14 <;> simp [hj]
  unfold next
  simp only [cache]
  exact congrArg Prod.snd (runOrders_spec t mass cap s v b (lastOrder width s v cap))

/-- Materialize both lanes so each block reads the preceding block once. -/
def materialize (width : ℕ) (t : Table) : Array ℕ × Array ℕ :=
  (Array.ofFn (fun s : Fin width => t false s), Array.ofFn (fun s : Fin width => t true s))

def read (w : Array ℕ × Array ℕ) : Table := fun b s => (if b then w.2 else w.1)[s]?.getD 0

@[simp] theorem read_materialize (width : ℕ) (t : Table) (b : Bool) {s : ℕ} (hs : s < width) :
    read (materialize width t) b s = t b s := by
  cases b <;> simp [read, materialize, hs]

private theorem scalePos : 0 < (scale : ℝ) := by norm_num [scale]

private theorem roundUpper (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / b ≤ Elementary.up a b := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr
  exact_mod_cast (show a ≤ Elementary.up a b * b from by
    rw [Nat.mul_comm]
    exact (ceilDiv_le_iff_le_mul hb).mp (le_refl (a ⌈/⌉ b)))

private theorem roundProduct_sound (a b : ℕ) :
    (a : ℝ) / scale * ((b : ℝ) / scale) ≤ (roundProduct a b : ℝ) / scale := by
  apply (le_div_iff₀ scalePos).mpr
  calc
    _ = ((a * b : ℕ) : ℝ) / scale := by push_cast; field_simp
    _ ≤ _ := roundUpper _ _ (by decide)

private theorem coeffWord_zero (mass : ℕ) (cap : Option ℕ) : coeffWord mass cap 0 = scale := by
  cases cap <;> simp [coeffWord, Elementary.enclose]

private theorem coeffWord_sound {B : Finset ℕ} (pr : ∀ p ∈ B, p.Prime)
    {mass : ℕ} {cap : Option ℕ} (size : ∀ c, cap = some c → B.card ≤ c)
    (hMass : (scale : ℝ) * ∑ p ∈ B, (p : ℝ)⁻¹ ≤ mass) (i : ℕ) :
    coeff B i ≤ (coeffWord mass cap i : ℝ) / scale := by
  apply (le_div_iff₀ scalePos).mpr
  unfold coeffWord
  split_ifs with h
  · cases cap with
    | none => simp at h
    | some c =>
      have lt : c < i := by simpa using h
      have empty := Finset.powersetCard_eq_empty.mpr ((size c rfl).trans_lt lt)
      simp [coeff, empty]
  · rw [mul_comm]
    exact (Elementary.reciprocal_enclose (low := 0) B (by decide : 0 < scale) (by decide : 0 < 1)
      (fun p hp => (pr p hp).pos) (by simp only [Nat.cast_zero]; positivity)
      hMass i).2

private theorem reciprocalWord_sound {mass : ℕ} (hm : mass < scale) :
    (1 - (mass : ℝ) / scale)⁻¹ ≤ (reciprocalWord mass : ℝ) / scale := by
  apply (le_div_iff₀ scalePos).mpr
  have h := roundUpper (scale * scale) (scale - mass) (by omega)
  rw [Nat.cast_mul, Nat.cast_sub hm.le] at h
  refine le_trans ?_ h
  rw [show 1 - (mass : ℝ) / scale = ((scale : ℝ) - mass) / scale by
    rw [sub_div, div_self scalePos.ne'], inv_div, div_mul_eq_mul_div]

private theorem partial_sound (t : Table) (mass : ℕ) (cap : Option ℕ) (s v : ℕ) (b : Bool) (j : ℕ) :
    (∑ i ∈ range (j + 1), ((coeffWord mass cap i : ℝ) / scale) *
      ((t (flip b i) (s + i * v) : ℝ) / scale)) ≤ (partialWord t mass cap s v b j : ℝ) / scale := by
  induction j with
  | zero => simp [coeffWord_zero, partialWord, flip, scalePos.ne']
  | succ j ih =>
    rw [sum_range_succ, partialWord, Nat.cast_add, add_div]
    exact add_le_add ih (by simpa only [mul_comm] using
      (roundProduct_sound (t (flip b (j + 1)) (s + (j + 1) * v)) (coeffWord mass cap (j + 1))))

private theorem divisor_score {v i : ℕ} {B U : Finset ℕ} (score : ∀ p ∈ B, p ^ 16 ≤ 2 ^ v)
    (hU : U ∈ B.powersetCard i) : (divisor U) ^ 16 ≤ 2 ^ (i * v) := by
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hU
  rw [divisor, ← Finset.prod_pow, ← size, Nat.mul_comm U.card v, pow_mul]
  simpa only [Finset.prod_const] using Finset.prod_le_prod (s := U) (fun p hp => score p (sub hp))

private theorem signed_word {n left d i j s v : ℕ} {P U : Finset ℕ} {t : Table} {b : Bool}
    (pr : ∀ p ∈ P, p.Prime) (par : b = decide (Even j))
    (h : -((t false (s + i * v) : ℝ) / scale) ≤
        HalfBlock.T n left (d * divisor U) P / V P - 1 ∧
      HalfBlock.T n left (d * divisor U) P / V P - 1 ≤ (t true (s + i * v) : ℝ) / scale) :
    (-1 : ℝ) ^ j * (-1 : ℝ) ^ i * (HalfBlock.T n left (d * divisor U) P - V P) ≤
      V P * ((t (flip b i) (s + i * v) : ℝ) / scale) := by
  have vp := V_pos pr
  rw [div_sub_one vp.ne'] at h
  rw [← pow_add]
  have parity : flip b i = decide (Even (j + i)) := by
    by_cases hj : Even j <;> by_cases hi : Even i <;> simp [par, flip, Nat.even_add, hj, hi]
  by_cases he : Even (j + i)
  · simp only [he.neg_one_pow, one_mul, parity, decide_eq_true he]
    simpa [mul_comm] using (div_le_iff₀ vp).mp h.2
  · simp only [(Nat.not_even_iff_odd.mp he).neg_one_pow, neg_one_mul, parity, decide_eq_false he]
    have lower := (le_div_iff₀ vp).mp h.1
    linarith

private theorem estimate {offset n left width d s v mass : ℕ} {P B : Finset ℕ} {cap : Option ℕ}
    {t : Table} (hd : 0 < d) (hs : d ^ 16 * 2 ^ offset ≤ 2 ^ s)
    (dis : Disjoint P B) (pr : ∀ p ∈ P, p.Prime) (br : ∀ p ∈ B, p.Prime)
    (score : ∀ p ∈ B, p ^ 16 ≤ 2 ^ v) (size : ∀ c, cap = some c → B.card ≤ c)
    (hMass : (scale : ℝ) * ∑ p ∈ B, (p : ℝ)⁻¹ ≤ mass) (fits : mass < scale)
    (old : Bounds offset n left width P t)
    (b : Bool) (j : ℕ) (par : b = decide (Even j)) (slot : s + j * v < width) :
    (-1 : ℝ) ^ j * (HalfBlock.T n left d (P ∪ B) / V (P ∪ B) - 1) ≤
      (candidate t mass cap s v b j : ℝ) / scale := by
  let e := fun i => (t (flip b i) (s + i * v) : ℝ) / scale
  let u := fun i => (coeffWord mass cap i : ℝ) / scale
  have hα : (mass : ℝ) / scale < 1 := (div_lt_one scalePos).mpr (Nat.cast_lt.mpr fits)
  have massLe : (∑ p ∈ B, (p : ℝ)⁻¹) ≤ (mass : ℝ) / scale :=
    (le_div_iff₀ scalePos).mpr (by simpa [mul_comm] using hMass)
  have prior (i : ℕ) (hi : i ≤ j) (U : Finset ℕ) (hU : U ∈ B.powersetCard i) :
      (-1 : ℝ) ^ j * (-1 : ℝ) ^ i * (HalfBlock.T n left (d * divisor U) P - V P) ≤ V P * e i := by
    have child : (d * divisor U) ^ 16 * 2 ^ offset ≤ 2 ^ (s + i * v) := by
      simpa only [mul_pow, pow_add, mul_right_comm] using Nat.mul_le_mul hs (divisor_score score hU)
    have pos : 0 < d * divisor U :=
      Nat.mul_pos hd (Finset.prod_pos (fun p hp => (br p ((mem_powersetCard.mp hU).1 hp)).pos))
    exact signed_word pr par (old _ _ pos child ((Nat.add_le_add_left (Nat.mul_le_mul_right v hi) s).trans_lt slot))
  have main := HalfBlock.d3_candidate n left d j e u hd dis pr br hα massLe
    (fun _ => div_nonneg (Nat.cast_nonneg _) scalePos.le) (coeffWord_sound br size hMass) prior
  let rounded := partialWord t mass cap s v b j + coeffWord mass cap (j + 1)
  have hRounded : u (j + 1) + ∑ i ∈ range (j + 1), u i * e i ≤ (rounded : ℝ) / scale := by
    calc
      _ ≤ (coeffWord mass cap (j + 1) : ℝ) / scale + (partialWord t mass cap s v b j : ℝ) / scale :=
        add_le_add le_rfl (partial_sound t mass cap s v b j)
      _ = (rounded : ℝ) / scale := by
        dsimp only [rounded]
        rw [Nat.cast_add, add_div, add_comm]
  let density := 1 - (mass : ℝ) / scale
  have hWord : density⁻¹ ≤ (reciprocalWord mass : ℝ) / scale := reciprocalWord_sound fits
  have hPos : 0 ≤ density⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hα.le)
  have hRoundedPos : 0 ≤ (rounded : ℝ) / scale := div_nonneg (Nat.cast_nonneg _) scalePos.le
  have hProduct : (u (j + 1) + ∑ i ∈ range (j + 1), u i * e i) * density⁻¹ ≤
      ((rounded : ℝ) / scale) * ((reciprocalWord mass : ℝ) / scale) :=
    mul_le_mul hRounded hWord hPos hRoundedPos
  have hEstimate : (-1 : ℝ) ^ j * (HalfBlock.T n left d (P ∪ B) / V (P ∪ B) - 1) ≤
      (u (j + 1) + ∑ i ∈ range (j + 1), u i * e i) * density⁻¹ := by
    simpa only [density, div_eq_mul_inv (u (j + 1) + ∑ i ∈ range (j + 1), u i * e i)] using main
  change _ ≤ (roundProduct rounded (reciprocalWord mass) : ℝ) / scale
  exact hEstimate.trans (hProduct.trans (roundProduct_sound rounded (reciprocalWord mass)))

private theorem best_sound (t : Table) (mass : ℕ) (cap : Option ℕ) (s v : ℕ) (b : Bool)
    (j : ℕ) {x : ℝ} (first : x ≤ (best t mass cap s v b 0 : ℝ) / scale)
    (bounds : ∀ i ≤ j, b = decide (Even i) → x ≤ (candidate t mass cap s v b i : ℝ) / scale) :
    x ≤ (best t mass cap s v b j : ℝ) / scale := by
  induction j with
  | zero => exact first
  | succ j ih =>
    have old := ih (fun i hi parity => bounds i hi.step parity)
    rw [best]
    split
    · rename_i parity
      have new := bounds (j + 1) le_rfl parity
      by_cases order : best t mass cap s v b j ≤ candidate t mass cap s v b (j + 1)
      · rwa [min_eq_left order]
      · rw [min_eq_right (le_of_not_ge order)]
        exact new
    · exact old

/-- All lanes of the rounded D3 block update bound the actual half-tent
cofactor mass at the shifted divisor scores. -/
theorem next_sound {offset n left width v mass : ℕ} {P B : Finset ℕ} {cap : Option ℕ}
    {t : Table} (hv : 0 < v) (dis : Disjoint P B) (pr : ∀ p ∈ P, p.Prime)
    (br : ∀ p ∈ B, p.Prime) (score : ∀ p ∈ B, p ^ 16 ≤ 2 ^ v)
    (size : ∀ c, cap = some c → B.card ≤ c)
    (hMass : (scale : ℝ) * ∑ p ∈ B, (p : ℝ)⁻¹ ≤ mass) (fits : mass < scale)
    (old : Bounds offset n left width P t) :
    Bounds offset n left width (P ∪ B) (next width v mass cap t) := by
  intro d s hd hs hw
  have slot (j : ℕ) (hj : j ≤ lastOrder width s v cap) : s + j * v < width := by
    have small : j ≤ (width - 1 - s) / v := hj.trans ((min_le_left ..).trans (min_le_right ..))
    have mulLe := (Nat.le_div_iff_mul_le hv).mp small
    omega
  let x := HalfBlock.T n left d (P ∪ B) / V (P ∪ B) - 1
  have estimates (b : Bool) (j : ℕ) (hj : j ≤ lastOrder width s v cap) (par : b = decide (Even j)) :
      (-1 : ℝ) ^ j * x ≤ (candidate t mass cap s v b j : ℝ) / scale :=
    estimate hd hs dis pr br score size hMass fits old b j par (slot j hj)
  have lower : ∀ j ≤ lastOrder width s v cap, false = decide (Even j) →
      -x ≤ (candidate t mass cap s v false j : ℝ) / scale := by
    intro j hj parity
    have odd : Odd j := Nat.not_even_iff_odd.mp (by simpa using parity.symm)
    simpa only [odd.neg_one_pow, neg_one_mul] using estimates false j hj parity
  have upper : ∀ j ≤ lastOrder width s v cap, true = decide (Even j) →
      x ≤ (candidate t mass cap s v true j : ℝ) / scale := by
    intro j hj parity
    have even : Even j := by simpa using parity.symm
    simpa only [even.neg_one_pow, one_mul] using estimates true j hj parity
  have non : 0 ≤ HalfBlock.T n left d (P ∪ B) / V (P ∪ B) := by
    apply div_nonneg _ (V_pos (fun p hp => (mem_union.mp hp).elim (pr p) (br p))).le
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro m _
    split_ifs
    · exact le_max_left ..
    · rfl
  have startLower : -x ≤ (best t mass cap s v false 0 : ℝ) / scale := by
    change -(HalfBlock.T n left d (P ∪ B) / V (P ∪ B) - 1) ≤ (scale : ℝ) / scale
    rw [div_self scalePos.ne', neg_sub]
    exact sub_le_self _ non
  have zeroEven : Even (0 : ℕ) := ⟨0, rfl⟩
  have zeroParity : true = decide (Even (0 : ℕ)) := (decide_eq_true zeroEven).symm
  have startUpper : x ≤ (best t mass cap s v true 0 : ℝ) / scale := by
    rw [best.eq_1, ite_eq_left (show true = true from rfl)]
    exact upper 0 (Nat.zero_le _) zeroParity
  simp only [next_eq_best]
  change -((best t mass cap s v false (lastOrder width s v cap) : ℝ) / scale) ≤ x ∧
    x ≤ (best t mass cap s v true (lastOrder width s v cap) : ℝ) / scale
  constructor
  · rw [neg_le]
    exact best_sound t mass cap s v false (lastOrder width s v cap) startLower lower
  · exact best_sound t mass cap s v true (lastOrder width s v cap) startUpper upper

end OppermannP2.HalfTable
