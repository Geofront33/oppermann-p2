import OppermannP2.Analytic.AdaptivePackedArithmetic
import OppermannP2.Analytic.AdaptiveProfiles
import OppermannP2.HalfTablePacked

/-! One packed adaptive error or support update. All coefficients are read
from the appropriate sieve packet. The masks may be certified separately
from the arithmetic and represent the same choice used by the scalar proof. -/

namespace OppermannP2.AdaptivePackedStep

open Finset LegendreP2.FiniteSieve.SimdWords
open LegendreP2.DyadicRosserSchedule (packet)
open AdaptiveReplay (Orders choose choose_sound)
open AdaptiveBracket (childDirection validOrder)
open HalfTable.Packed (Rows lane read)

/-- Mask arguments are the sign and the order. The absent order is the
empty lower polynomial. Each selected lane is filled with all ones. -/
abbrev Masks := Bool → Option ℕ → ℕ

def MasksCorrect (K v : ℕ) (orders : Orders) (masks : Masks) : Prop :=
  ∀ b o i, i < K →
    digit (masks b o) i = if choose orders v b i = o then radix-1 else 0

/-- The relative-error table adds the alternating truncation loss, then
divides by the new sieve volume. A support profile only sums its terms. -/
inductive Output
  | error (rho : ℕ) (failure : ℕ → ℕ)
  | profile

def Output.empty : Output → ℕ
  | .error .. => AdaptiveWords.unit
  | .profile => 0

def Output.value : Output → ℕ → ℕ → ℕ
  | .error rho failure, order, subtotal =>
      AdaptiveWords.mulWord (subtotal + failure (order+1)) rho
  | .profile, _, subtotal => subtotal

def Output.finish (K : ℕ) : Output → ℕ → ℕ → Option ℕ
  | .error rho failure, order, subtotal =>
      if failure (order+1) < radix then
        (checkedAdd K subtotal (splat K (failure (order+1)))).bind
          (fun total => AdaptivePackedArithmetic.mulWord K total rho)
      else none
  | .profile, _, subtotal => some subtotal

private theorem finish_get {K i t subtotal out : ℕ} {kind : Output}
    (h : kind.finish K t subtotal = some out) (hi : i < K) :
    digit out i = kind.value t (digit subtotal i) := by
  cases kind with
  | profile =>
      change some subtotal = some out at h
      cases h
      rfl
  | error rho failure =>
      simp only [Output.finish] at h
      split_ifs at h with fit
      · obtain ⟨total, htotal, hout⟩ := Option.bind_eq_some_iff.mp h
        rw [AdaptivePackedArithmetic.mulWord_get hout hi, checkedAdd_get htotal,
          digit_splat _ _ _ fit, ite_eq_left hi]
        rfl

private theorem empty_fits (kind : Output) : kind.empty < radix := by
  cases kind <;> norm_num [Output.empty, AdaptiveWords.unit, radix, width]

private theorem mask_all (w i : ℕ) : digit w i &&& (radix-1) = digit w i := by
  unfold radix at ⊢
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (digit_lt _ _)

/-- Rows from the previous score are shifted to align them with the
levels at which the current subset has been removed. -/
def term (K v : ℕ) (coeff : ℕ → ℕ) (old : Rows) (b : Bool) (t : ℕ) : Option ℕ :=
  AdaptivePackedArithmetic.mulWord K
    (AdaptivePackedArithmetic.raise K (t*v) (lane old (childDirection b t))) (coeff t)

private theorem term_get {K v : ℕ} {coeff : ℕ → ℕ} {old : Rows} {b : Bool}
    {t out i : ℕ} (h : term K v coeff old b t = some out) (hi : i < K) (shift : t*v ≤ i) :
    digit out i = AdaptiveWords.mulWord (coeff t) (read old (childDirection b t) (i-t*v)) := by
  rw [AdaptivePackedArithmetic.mulWord_get h hi, AdaptivePackedArithmetic.raise_get hi shift]
  simp only [AdaptiveWords.mulWord, HalfTable.Packed.read, Nat.mul_comm (digit _ _) (coeff t)]

/-- Build all prefixes of the term sum and retain the answer selected in
each output lane. The leading value represents the empty sum. -/
def scan (K v : ℕ) (coeff : ℕ → ℕ) (kind : Output) (old : Rows)
    (masks : Masks) (b : Bool) : ℕ → Option (ℕ × ℕ)
  | 0 => some (0, splat K kind.empty &&& masks b none)
  | count+1 => do
      let saved ← scan K v coeff kind old masks b count
      let next ← term K v coeff old b count
      let subtotal ← checkedAdd K saved.1 next
      let finished ← kind.finish K count subtotal
      return (subtotal, saved.2 ||| (finished &&& masks b (some count)))

private theorem scan_split {K v : ℕ} {coeff : ℕ → ℕ} {kind : Output} {old : Rows}
    {masks : Masks} {b : Bool} {t : ℕ} {out : ℕ × ℕ}
    (h : scan K v coeff kind old masks b (t+1) = some out) :
    ∃ saved next finished,
      scan K v coeff kind old masks b t = some saved ∧ term K v coeff old b t = some next ∧
      checkedAdd K saved.1 next = some out.1 ∧
      kind.finish K t out.1 = some finished ∧ out.2 = saved.2 ||| (finished &&& masks b (some t)) := by
  change (scan K v coeff kind old masks b t).bind (fun saved =>
    (term K v coeff old b t).bind (fun next =>
      (checkedAdd K saved.1 next).bind (fun subtotal =>
        (kind.finish K t subtotal).bind
          (fun finished => some (subtotal, saved.2 ||| (finished &&& masks b (some t))))))) = some out at h
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨saved, hs, next, hn, total, ht, finished, hf, eq⟩ := h
  cases eq
  exact ⟨saved, next, finished, hs, hn, ht, hf, rfl⟩

private theorem scan_sum {K v : ℕ} {coeff : ℕ → ℕ} {kind : Output} {old : Rows}
    {masks : Masks} {b : Bool} {t i : ℕ} {out : ℕ × ℕ}
    (h : scan K v coeff kind old masks b t = some out) (hi : i < K)
    (valid : ∀ u < t, u*v ≤ i) :
    digit out.1 i = ∑ u ∈ range t,
      AdaptiveWords.mulWord (coeff u) (read old (childDirection b u) (i-u*v)) := by
  induction t generalizing out with
  | zero =>
      simp only [scan, Option.some.injEq] at h
      subst out
      simp [digit]
  | succ t ih =>
      obtain ⟨saved, next, _, hs, hn, ht, _, _⟩ := scan_split h
      rw [checkedAdd_get ht, ih hs (fun u hu => valid u (by omega)),
        term_get hn hi (valid t (by omega)), sum_range_succ]

private def tentative (kind : Output) (coeff : ℕ → ℕ) (old : Rows) (v : ℕ)
    (b : Bool) (i count : ℕ) (choice : Option ℕ) : ℕ :=
  match choice with
  | none => kind.empty
  | some order =>
      if order < count then kind.value order (AdaptiveWords.rowWord coeff (read old) v b i order)
      else 0

theorem scan_get {K v : ℕ} {coeff : ℕ → ℕ} {kind : Output} {old : Rows}
    {masks : Masks} {orders : Orders} {b : Bool} {t i : ℕ} {out : ℕ × ℕ}
    (h : scan K v coeff kind old masks b t = some out) (hi : i < K)
    (correct : MasksCorrect K v orders masks) :
    digit out.2 i = tentative kind coeff old v b i t (choose orders v b i) := by
  induction t generalizing out with
  | zero =>
      simp only [scan, Option.some.injEq] at h
      subst out
      rw [digit_and, digit_splat _ _ _ (empty_fits kind), ite_eq_left hi, correct b none i hi]
      cases picked : choose orders v b i with
      | none =>
          simp only [tentative, ite_true]
          change kind.empty &&& (2^width-1) = kind.empty
          rw [Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_eq_of_lt (empty_fits kind)
      | some order => simp [tentative]
  | succ t ih =>
      obtain ⟨prev, _, finished, hp, _, _, hf, eq⟩ := scan_split h
      rw [eq, digit_or, ih hp, digit_and, correct b (some t) i hi]
      cases picked : choose orders v b i with
      | none => simp [tentative]
      | some order =>
          by_cases equal : order = t
          · subst order
            have fit : t*v ≤ i := by
              have spec := choose_sound orders v b i
              rw [picked] at spec
              exact spec.2.1
            have sums := scan_sum h hi (fun u hu => (Nat.mul_le_mul_right v (by omega : u ≤ t)).trans fit)
            have last := finish_get hf hi
            simp only [tentative, ite_true, lt_irrefl, ite_false,
              Nat.lt_succ_self, Nat.zero_or]
            rw [mask_all, last, sums, AdaptiveWords.rowWord]
          · have orderBound : order < t+1 ↔ order < t := by omega
            simp [tentative, equal, orderBound]

/-- Scan only orders that can reach a finite level. -/
def scanLength (K v : ℕ) : ℕ := min 18 ((K-1)/v+1)

/-- Apply the same packed operation to both sign lanes. Empty prime groups
leave the two predecessor rows unchanged. -/
def step (K v : ℕ) (active : Bool) (coeff : ℕ → ℕ) (kind : Output)
    (old : Rows) (masks : Masks) : Option Rows :=
  if active then do
    let lo ← scan K v coeff kind old masks false (scanLength K v)
    let hi ← scan K v coeff kind old masks true (scanLength K v)
    return (lo.2, hi.2)
  else some old

theorem step_get {K v : ℕ} {active : Bool} {coeff : ℕ → ℕ} {kind : Output}
    {old out : Rows} {masks : Masks} {orders : Orders} (h : step K v active coeff kind old masks = some out)
    {i : ℕ} (hi : i < K) (hv : 0 < v) (b : Bool) (correct : MasksCorrect K v orders masks) :
    read out b i =
      if active then
        match choose orders v b i with
        | none => kind.empty
        | some order => kind.value order (AdaptiveWords.rowWord coeff (read old) v b i order)
      else read old b i := by
  cases active with
  | false =>
      simp only [step, Bool.false_eq_true, ite_false, Option.some.injEq] at h
      subst out
      rfl
  | true =>
      change (scan K v coeff kind old masks false (scanLength K v)).bind (fun lo =>
        (scan K v coeff kind old masks true (scanLength K v)).bind
          (fun up => some (lo.2, up.2))) = some out at h
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨lo, hlo, up, hup, rfl⟩ := h
      have readout : read (lo.2, up.2) b i =
          tentative kind coeff old v b i (scanLength K v) (choose orders v b i) := by
        cases b
        · exact scan_get (b := false) (out := lo) hlo hi correct
        · exact scan_get (b := true) (out := up) hup hi correct
      rw [readout, ite_eq_left (show true = true from rfl)]
      have spec := choose_sound orders v b i
      cases picked : choose orders v b i with
      | none => rfl
      | some order =>
          have legal : validOrder b order ∧ order*v ≤ i ∧ order < 18 := by
            simpa only [picked] using spec
          have range : order < scanLength K v := by
            apply lt_min legal.2.2
            exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hv).mpr (legal.2.1.trans (by omega)))
          simp [tentative, range]

/-- The packed relative error step agrees with the verified scalar step. -/
theorem error_get {K v : ℕ} {old out : Rows} {masks : Masks} {orders : Orders}
    (h : step K v ((packet v).ell 1 != 0) (packet v).ell
        (.error (packet v).rho (packet v).fail) old masks = some out)
    (hv : 0 < v) {i : ℕ} (hi : i < K) (b : Bool)
    (correct : MasksCorrect K v orders masks) :
    read out b i = AdaptiveReplay.stepError orders v (read old) b i := by
  have result := step_get h hi hv b correct
  by_cases skip : (packet v).ell 1 = 0
  · simpa only [skip, bne_self_eq_false, Bool.false_eq_true, ite_false,
        AdaptiveReplay.stepError, ite_true] using result
  · have active : ((packet v).ell 1 != 0) = true := bne_iff_ne.mpr skip
    rw [ite_eq_left active] at result
    rw [result, AdaptiveReplay.stepError, ite_eq_right skip]
    cases choose orders v b i <;> rfl

/-- A packed support profile uses the same selection with no finishing charge. -/
theorem profile_get {K v : ℕ} {old out : Rows} {masks : Masks} {orders : Orders}
    {coeff : AdaptiveProfiles.Coefficients}
    (h : step K v ((packet v).ell 1 != 0) (coeff v) .profile old masks = some out)
    (hv : 0 < v) {i : ℕ} (hi : i < K) (b : Bool)
    (correct : MasksCorrect K v orders masks) :
    read out b i = AdaptiveProfiles.stepProfile orders coeff v (read old) b i := by
  have result := step_get h hi hv b correct
  by_cases skip : (packet v).ell 1 = 0
  · simpa only [skip, bne_self_eq_false, Bool.false_eq_true, ite_false,
        AdaptiveProfiles.stepProfile, ite_true] using result
  · have active : ((packet v).ell 1 != 0) = true := bne_iff_ne.mpr skip
    rw [ite_eq_left active] at result
    rw [result, AdaptiveProfiles.stepProfile, ite_eq_right skip]
    cases choose orders v b i <;> rfl

end OppermannP2.AdaptivePackedStep
