import OppermannP2.Analytic.ScoreSieveIntegerStrip
import OppermannP2.Analytic.ScoreSieveLocalOrder

namespace OppermannP2.ScoreSievePrefixCoupon

open Finset LegendreP2.Comparison
open private bounded_ext bounded_add transport_weighted_eq guard_row from OppermannP2.Analytic.ScoreSieveWordMasksTransport
open private cutoff cutoff_lt cutoff_compare from OppermannP2.Analytic.ScoreSieveIntegerStrip
open scoped Classical

noncomputable section

set_option maxHeartbeats 600000

def pairSet (W : ℕ) : Finset (ℕ × ℕ) := (range W) ×ˢ (range W)

def shiftVal (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) + p.2

def massAt (W : ℕ) (x : ℤ) : ℝ :=
  (((pairSet W).filter fun p => shiftVal p = x).card : ℝ) / (W : ℝ)^2

def cdf (W : ℕ) (x : ℤ) : ℝ :=
  (((pairSet W).filter fun p => shiftVal p ≤ x).card : ℝ) / (W : ℝ)^2

theorem massAt_bound (W : ℕ) (hW : 0 < W) (x : ℤ) : massAt W x ≤ 1/(W:ℝ) := by
  classical
  have hreal : (0:ℝ)<W := by exact_mod_cast hW
  have hc : ((pairSet W).filter fun p => shiftVal p = x).card ≤ W := by
    calc
      _ ≤ (range W).card := by
        apply card_le_card_of_injOn Prod.fst
        · intro p hp
          exact (mem_product.mp (mem_filter.mp hp).1).1
        · intro p hp q hq he
          have hp' := (mem_filter.mp hp).2
          have hq' := (mem_filter.mp hq).2
          unfold shiftVal at hp' hq'
          exact Prod.ext he (by omega)
      _ = W := card_range W
  unfold massAt
  apply (div_le_iff₀ (by positivity)).mpr
  rw [show 1/(W:ℝ)*(W:ℝ)^2 = W by field_simp]
  exact_mod_cast hc

theorem cdf_succ (W : ℕ) (x : ℤ) : cdf W (x+1) = cdf W x + massAt W (x+1) := by
  have hs : (pairSet W).filter (fun p => shiftVal p ≤ x+1) =
    ((pairSet W).filter fun p => shiftVal p ≤ x) ∪
    ((pairSet W).filter fun p => shiftVal p = x+1) := by
    ext p
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hm, hv⟩
      by_cases hh : shiftVal p ≤ x
      · exact Or.inl ⟨hm, hh⟩
      · exact Or.inr ⟨hm, by omega⟩
    · rintro (⟨hm, hv⟩ | ⟨hm, hv⟩) <;> exact ⟨hm, by omega⟩
  have hd : Disjoint ((pairSet W).filter fun p => shiftVal p ≤ x)
      ((pairSet W).filter fun p => shiftVal p = x+1) := by
    rw [disjoint_left]
    intro p hp hq
    have := (mem_filter.mp hp).2
    have := (mem_filter.mp hq).2
    omega
  simp only [cdf, massAt, hs, card_union_of_disjoint hd, Nat.cast_add, add_div]

theorem adjacent_bound (W : ℕ) (hW : 0<W) (x : ℤ) :
    ‖((cdf W x - cdf W (x+1) : ℝ) : ℂ)‖ ≤ 1/(W:ℝ) := by
  rw [cdf_succ, show cdf W x - (cdf W x + massAt W (x+1)) = -massAt W (x+1) by ring]
  have hn : 0 ≤ massAt W (x+1) := by unfold massAt; positivity
  simpa only [Complex.norm_real, norm_neg, Real.norm_of_nonneg hn] using massAt_bound W hW (x+1)

theorem max_step {T : Type*} [AddGroup T] (F : ℤ → T) (R C : ℤ) :
    F (max R (C+1)) - F (max R C) =
    if R < C+1 then F (C+1)-F C else 0 := by
  split_ifs with hc
  · rw [max_eq_right (by omega : R ≤ C+1), max_eq_right (by omega : R ≤ C)]
  · rw [max_eq_left (by omega : C+1 ≤ R), max_eq_left (by omega : C ≤ R), sub_self]

theorem telescope (F : ℤ → ℂ) (R C a : ℤ) (N : ℕ) :
    F (max R (a + N + C)) = F (max R (a+C)) +
      ∑ k ∈ range N, if R < a+k+1+C then F (a+k+1+C)-F (a+k+C) else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ← add_assoc, ← ih]
    push_cast
    have h := max_step F R (a+N+C)
    rw [show a+(N:ℤ)+1+C = a+N+C+1 by ring, ← h]
    abel

theorem paddedLess {α β : Type*} {A : Finset α} {B : Finset β}
    {F : α → β → ℂ} {S y : ℝ} (hF : Bounded A B F S) (hS : 0 ≤ S)
    {D : ℕ} [NeZero D] (hy : 1000000 ≤ y) (hD : D = ⌈y⌉₊)
    (R : α → ℕ) (hR : ∀ i, R i + 1 < D) (q : β → ℤ) :
    Bounded A B (fun i j => (if (R i : ℤ) < q j then 1 else 0) * F i j)
      ((1.02 + 0.32 * Real.log y) * S) := by
  have hpos : 0 < D := Nat.pos_of_ne_zero (NeZero.ne _)
  have h := ScoreTie.transport_less A B hF hS hy hD R (fun j => cutoff D (q j))
    (fun i => by have := hR i; omega) (fun j => cutoff_lt hpos (q j))
  apply bounded_ext h
  intro i j
  by_cases hc : (R i:ℤ) < q j
  · rw [ite_eq_left hc, ite_eq_left ((cutoff_compare (hR i) (q j)).mpr hc)]
  · have hn : ¬ R i < cutoff D (q j) := fun hn => hc ((cutoff_compare (hR i) (q j)).mp hn)
    rw [ite_eq_right hc, ite_eq_right hn]

theorem cdf_cast (W : ℕ) (x : ℤ) :
    (cdf W x : ℂ) = ∑ s ∈ pairSet W, if shiftVal s ≤ x then (1/(W:ℂ)^2) else 0 := by
  rw [← Finset.sum_filter]
  simp [cdf, div_eq_mul_inv]

theorem boundedSum {α β ι : Type*} {A : Finset α} {B : Finset β}
    (I : Finset ι) (F : ι → α → β → ℂ) (C : ι → ℝ)
    (h : ∀ t ∈ I, Bounded A B (F t) (C t)) :
    Bounded A B (fun i j => ∑ t ∈ I, F t i j) (∑ t ∈ I, C t) := by
  induction I using Finset.induction_on with
  | empty =>
    intro f g hf hg
    simp
  | insert t I ht ih =>
    simp only [sum_insert ht]
    exact bounded_add (h _ (mem_insert_self ..))
      (ih (fun s hs => h s (mem_insert_of_mem hs)))

theorem boundedScalar {α β : Type*} {A : Finset α} {B : Finset β}
    {F : α → β → ℂ} {S : ℝ} (h : Bounded A B F S) (z : ℂ) :
    Bounded A B (fun i j => z*F i j) (‖z‖*S) := by
  intro a b ha hb
  have eq : (∑ i ∈ A, ∑ j ∈ B, a i * b j * (z*F i j)) =
      z * ∑ i ∈ A, ∑ j ∈ B, a i * b j * F i j := by
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [eq, norm_mul]
  exact mul_le_mul_of_nonneg_left (h a b ha hb) (norm_nonneg _)

theorem transportCoupon {α β : Type*} {A : Finset α} {B : Finset β}
    {F : α → β → ℂ} {S c : ℝ} (h : Bounded A B F S) (hc : 0<c)
    (rowTest : α → Prop) (g : β → ℂ) (hg : ∀ j, ‖g j‖ ≤ c) :
    Bounded A B (fun i j => ((if rowTest i then 1 else 0)*g j)*F i j) (c*S) := by
  have loc := ScoreSieveWordMasks.transport_local h
    (fun i => if rowTest i then 1 else 0)
    (fun j => g j/(c:ℂ))
    (fun i => by split_ifs <;> simp)
    (fun j => by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]
      exact (div_le_one hc).mpr (hg j))
  have wrap := boundedScalar loc (c:ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg hc.le] at wrap
  apply bounded_ext wrap
  intro i j
  have cn : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp

theorem shifted_base_value {α β : Type*} {A : Finset α} {B : Finset β}
    {F : α → β → ℂ} {S y : ℝ} (hF : Bounded A B F S) (hS : 0 ≤ S)
    {D : ℕ} [NeZero D] (hy : 1000000 ≤ y) (hD : D = ⌈y⌉₊)
    (W : ℕ) (hW : 0 < W) (a : ℤ)
    (R : α → ℕ) (hR : ∀ i, R i+1<D) (C Bcap : β → ℤ) :
    Bounded A B (fun i j => ((cdf W (Bcap j-max (R i:ℤ) (a+C j)) : ℝ) : ℂ)*F i j)
      ((1.02+0.32*Real.log y)*S) := by
  let J := 1.02+0.32*Real.log y
  let oneTerm (s : ℕ × ℕ) i j :=
    (1/(W:ℂ)^2) * ((if a+C j ≤ Bcap j-shiftVal s then 1 else 0) *
      ((if (R i:ℤ) < Bcap j-shiftVal s+1 then 1 else 0)*F i j))
  have termBound (s : ℕ × ℕ) :
      Bounded A B (oneTerm s) ((1/(W:ℝ)^2)*(J*S)) := by
    have limited := paddedLess hF hS hy hD R hR (fun j => Bcap j-shiftVal s+1)
    have loc := ScoreSieveWordMasks.transport_local limited (fun _ => 1)
      (fun j => if a+C j ≤ Bcap j-shiftVal s then 1 else 0) (by simp)
      (fun j => by split_ifs <;> simp)
    have hh := boundedScalar loc (1/(W:ℂ)^2)
    rw [norm_div, norm_one, norm_pow, Complex.norm_natCast] at hh
    simpa only [oneTerm, one_mul, J] using hh
  have combined := boundedSum (pairSet W) oneTerm _ (fun s _ => termBound s)
  have hwreal : (W:ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have cEq : (∑ _ ∈ pairSet W, (1/(W:ℝ)^2)*(J*S)) = J*S := by
    simp [pairSet]
    field_simp
  rw [cEq] at combined
  apply bounded_ext combined
  intro i j
  rw [cdf_cast W, sum_mul]
  apply sum_congr rfl
  intro s _
  unfold oneTerm
  have he : (shiftVal s ≤ Bcap j - max (R i:ℤ) (a+C j)) ↔
      a+C j ≤ Bcap j-shiftVal s ∧ (R i:ℤ) < Bcap j-shiftVal s+1 := by
    rw [le_sub_comm, max_le_iff]
    omega
  by_cases h₁ : a+C j ≤ Bcap j-shiftVal s
  · by_cases h₂ : (R i:ℤ) < Bcap j-shiftVal s+1
    · rw [ite_eq_left h₁, ite_eq_left h₂, ite_eq_left (he.mpr ⟨h₁,h₂⟩)]
      simp
    · rw [ite_eq_left h₁, ite_eq_right h₂, ite_eq_right (fun hh => h₂ (he.mp hh).2)]
      simp
  · rw [ite_eq_right h₁, ite_eq_right (fun hh => h₁ (he.mp hh).1)]
    simp

/-- Marked rectangle after averaging a common triangular score shift.
The offset is the short score minus the common lower endpoint. -/
theorem transport_marked {α β : Type*} {A : Finset α} {B : Finset β}
    {F : α → β → ℂ} {S y : ℝ} (hF : Bounded A B F S) (hS : 0 ≤ S)
    {D : ℕ} [NeZero D] (hy : 1000000 ≤ y) (hD : D = ⌈y⌉₊)
    (W : ℕ) (hW : 0 < W) (a : ℤ) (span : ℕ)
    (offset R : α → ℕ) (hoffset : ∀ i, offset i ≤ span)
    (hR : ∀ i, R i+1<D) (C Bcap : β → ℤ) :
    Bounded A B (fun i j => ((cdf W (Bcap j-max (R i:ℤ) (a+offset i+C j)) : ℝ) : ℂ)*F i j)
      ((1.02+0.32*Real.log y)*(1+(span:ℝ)/W)*S) := by
  let J := 1.02+0.32*Real.log y
  let diff (k : ℕ) j := ((cdf W (Bcap j-(a+k+1+C j)) -
    cdf W (Bcap j-(a+k+C j)) : ℝ) : ℂ)
  let piece (k : ℕ) i j := ((if k < offset i then 1 else 0)*diff k j)*
    ((if (R i:ℤ) < a+k+1+C j then 1 else 0)*F i j)
  have hWreal : (0:ℝ)<W := by exact_mod_cast hW
  have pieceBound (k : ℕ) : Bounded A B (piece k) ((1/(W:ℝ))*(J*S)) := by
    have hd (j : β) : ‖diff k j‖ ≤ 1/(W:ℝ) := by
      have h := adjacent_bound W hW (Bcap j-(a+k+1+C j))
      have eq : Bcap j-(a+(k:ℤ)+1+C j)+1 = Bcap j-(a+k+C j) := by ring
      simpa only [diff, eq] using h
    have tr := transportCoupon (paddedLess hF hS hy hD R hR (fun j => a+k+1+C j))
      (one_div_pos.mpr hWreal) (fun i => k < offset i) (diff k) hd
    apply bounded_ext tr
    intro i j
    by_cases hr : k < offset i <;> by_cases hc : (R i:ℤ) < a+k+1+C j <;> simp [piece,hr,hc]
  have comb := boundedSum (range span) piece _ (fun k _ => pieceBound k)
  have bt := shifted_base_value hF hS hy hD W hW a R hR C Bcap
  have full := bounded_add bt comb
  have pay : J*S + (∑ _ ∈ range span, (1/(W:ℝ))*(J*S)) =
      J*(1+(span:ℝ)/W)*S := by simp; ring
  change Bounded A B _ (J*S + ∑ _ ∈ range span, (1/(W:ℝ))*(J*S)) at full
  rw [pay] at full
  apply bounded_ext full
  intro i j
  have eq := telescope (fun x => (cdf W (Bcap j-x):ℂ)) (R i:ℤ) (C j) a (offset i)
  rw [eq, add_mul]
  congr 1
  calc
    _ = ∑ k ∈ (range span).filter (fun k => k < offset i), piece k i j := by
      rw [Finset.sum_filter]
      apply sum_congr rfl
      intro k _
      by_cases h : k < offset i <;> simp [piece, h]
    _ = ∑ k ∈ range (offset i),
        (if (R i:ℤ) < a+k+1+C j then diff k j else 0)*F i j := by
      have filt : (range span).filter (fun k => k < offset i) = range (offset i) := by
        ext k
        simp only [mem_filter,mem_range]
        have hi := hoffset i
        omega
      rw [filt]
      apply sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      by_cases h : (R i:ℤ) < a+k+1+C j <;> simp [piece, hk', h]
    _ = _ := by simp only [sum_mul, ← Complex.ofReal_sub, diff]

theorem cdf_unit (W : ℕ) (hW : 0<W) (x : ℤ) : ‖(cdf W x:ℂ)‖ ≤ 1 := by
  have hn : 0 ≤ cdf W x := by unfold cdf; positivity
  rw [Complex.norm_real, Real.norm_of_nonneg hn]
  unfold cdf
  have hreal : (0:ℝ)<W := by exact_mod_cast hW
  apply (div_le_one (by positivity)).mpr
  have h := card_filter_le (s := pairSet W) (fun p => shiftVal p ≤ x)
  simpa only [pairSet, card_product, card_range, Nat.cast_mul, pow_two] using
    (show (((pairSet W).filter fun p => shiftVal p ≤ x).card:ℝ) ≤ ((pairSet W).card:ℝ) from by exact_mod_cast h)

theorem telescope_plain (F : ℤ→ℂ) (a : ℤ) (N : ℕ) :
    F (a+N)=F a+∑ k ∈ range N, (F (a+k+1)-F (a+k)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ←add_assoc, ←ih]
    push_cast
    abel

/-- When the row's internal test is automatic, no comparison is charged. -/
theorem transport_base {α β : Type*} {A : Finset α} {B : Finset β}
    {F : α → β → ℂ} {S : ℝ} (hF : Bounded A B F S)
    (W : ℕ) (hW : 0<W) (a : ℤ) (span : ℕ)
    (offset : α → ℕ) (hoffset : ∀ i, offset i ≤ span) (C Bcap : β → ℤ) :
    Bounded A B (fun i j => (cdf W (Bcap j-(a+offset i+C j)):ℂ)*F i j)
      ((1+(span:ℝ)/W)*S) := by
  let diff (k : ℕ) j := ((cdf W (Bcap j-(a+k+1+C j)) -
    cdf W (Bcap j-(a+k+C j)) : ℝ) : ℂ)
  let piece (k : ℕ) i j := ((if k < offset i then 1 else 0)*diff k j)*F i j
  have hWreal : (0:ℝ)<W := by exact_mod_cast hW
  have pieceBound (k : ℕ) : Bounded A B (piece k) ((1/(W:ℝ))*S) := by
    have hd (j : β) : ‖diff k j‖ ≤ 1/(W:ℝ) := by
      have h := adjacent_bound W hW (Bcap j-(a+k+1+C j))
      have eq : Bcap j-(a+(k:ℤ)+1+C j)+1 = Bcap j-(a+k+C j) := by ring
      simpa only [diff, eq] using h
    have tr := transportCoupon hF (one_div_pos.mpr hWreal) (fun i => k < offset i) (diff k) hd
    apply bounded_ext tr
    intro i j
    by_cases hr : k < offset i <;> simp [piece,hr]
  have comb := boundedSum (range span) piece _ (fun k _ => pieceBound k)
  have bt := ScoreSieveWordMasks.transport_local hF (fun _ => (1:ℂ))
    (fun j => (cdf W (Bcap j-(a+C j)):ℂ)) (by simp) (fun j => cdf_unit W hW _)
  simp only [one_mul] at bt
  have full := bounded_add bt comb
  have pay : S + (∑ _ ∈ range span, (1/(W:ℝ))*S) = (1+(span:ℝ)/W)*S := by
    simp
    ring
  rw [pay] at full
  apply bounded_ext full
  intro i j
  have eq := telescope_plain (fun x => (cdf W (Bcap j-(x+C j)):ℂ)) a (offset i)
  rw [eq, add_mul]
  congr 1
  calc
    _ = ∑ k ∈ (range span).filter (fun k => k < offset i), piece k i j := by
      rw [Finset.sum_filter]
      apply sum_congr rfl
      intro k _
      by_cases h : k < offset i <;> simp [piece, h]
    _ = ∑ k ∈ range (offset i), diff k j*F i j := by
      have filt : (range span).filter (fun k => k < offset i) = range (offset i) := by
        ext k
        simp only [mem_filter,mem_range]
        have hi := hoffset i
        omega
      rw [filt]
      apply sum_congr rfl
      intro k hk
      simp [piece, mem_range.mp hk]
    _ = _ := by simp only [sum_mul, ← Complex.ofReal_sub, diff]

/-- With a shared ordinary prime and an ordered seam, the strict branch
vanishes. This applies to every fixed common terminal-score assignment. -/
theorem shared_seam {τ : Type*} [LinearOrder τ] {rowMin colMax key : τ}
    (rowLe : rowMin ≤ key) (colLe : key ≤ colMax) (seam : colMax ≤ rowMin) :
    colMax = rowMin ∧ key = rowMin :=
  ⟨le_antisymm seam (rowLe.trans colLe), le_antisymm (colLe.trans seam) rowLe⟩

/-- A finite probability average of a uniformly priced kernel has
the same price. This can be applied after fixing the common scores. -/
theorem transport_score_average {α β ι : Type*} {A : Finset α} {B : Finset β}
    (I : Finset ι) (ω : ι → ℝ)
    (hn : ∀ t ∈ I, 0 ≤ ω t) (ht : (∑ t ∈ I, ω t) = 1)
    {F : ι → α → β → ℂ} {S : ℝ} (hF : ∀ t ∈ I, Bounded A B (F t) S) :
    Bounded A B (fun i j => ∑ t ∈ I, (ω t:ℂ)*F t i j) S := by
  have h := boundedSum I (fun t i j => (ω t:ℂ)*F t i j) (fun t => ω t*S)
    (fun t hm => by
      simpa only [Complex.norm_real, Real.norm_of_nonneg (hn _ hm)]
        using boundedScalar (hF _ hm) (ω t:ℂ))
  rw [← sum_mul, ht, one_mul] at h
  exact h

/-- The CDF is the average over the two independent uniform coordinates
used in the existing shifted sieve. -/
theorem cdf_double (W : ℕ) (x : ℤ) :
    (cdf W x:ℂ) = (W:ℂ)⁻¹^2 *
      ∑ u ∈ range W, ∑ v ∈ range W, if (u:ℤ)+v ≤ x then 1 else 0 := by
  rw [cdf_cast, pairSet, Finset.sum_product]
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  change (if (u:ℤ)+v ≤ x then 1/(W:ℂ)^2 else 0) =
    (W:ℂ)⁻¹^2 * (if (u:ℤ)+v ≤ x then 1 else 0)
  by_cases h : (u:ℤ)+v ≤ x <;> simp [h, inv_pow, one_div]

/-- On a nonidentity fold, only the tied seam survives. The coordinates
are those of the original axes after substituting the folded products.
This operator has unit cost for every fixed common score assignment. -/
theorem transport_tied_fold {α β : Type*} {A : Finset α} {B : Finset β}
    {F : α → β → ℂ} {S : ℝ} {D : ℕ} [NeZero D]
    (hF : Bounded A B F S) (left : α → ℕ) (right : β → ℕ)
    (hleft : ∀ i, left i<D) (hright : ∀ j, right j<D)
    (nleft : α → ℕ) (nright : β → ℕ) (eligible : α → Prop) :
    Bounded A B (fun i j => (ScoreSieveWordMasks.bit (eligible i) *
      (ScoreSieveWordMasks.bit (left i=right j) *
        ScoreSieveWordMasks.tieWeight (nleft i) (nright j))) * F i j) S := by
  have h := guard_row (transport_weighted_eq hF left right hleft hright nleft nright) eligible
  apply bounded_ext h
  intro i j
  ring

/-- A single crossed, marked, nonidentity Möbius packet. All functions
are evaluated at the original axes; the kernel can use the quotients. -/
theorem transport_folded_marked {α β : Type*} {A : Finset α} {B : Finset β}
    {F : α → β → ℂ} {S y : ℝ} (hF : Bounded A B F S) (hS : 0 ≤ S)
    {D : ℕ} [NeZero D] (hy : 1000000 ≤ y) (hD : D = ⌈y⌉₊)
    (W : ℕ) (hW : 0<W) (a : ℤ) (span : ℕ)
    (offset R : α → ℕ) (hoffset : ∀ i, offset i ≤ span)
    (hR : ∀ i, R i+1<D) (C Bcap : β → ℤ)
    (left : α → ℕ) (right : β → ℕ)
    (hleft : ∀ i, left i<D) (hright : ∀ j, right j<D)
    (nleft : α → ℕ) (nright : β → ℕ) (eligible : α → Prop) :
    Bounded A B (fun i j => (cdf W (Bcap j-max (R i:ℤ) (a+offset i+C j)):ℂ) *
      ((ScoreSieveWordMasks.bit (eligible i) *
        (ScoreSieveWordMasks.bit (left i=right j) *
          ScoreSieveWordMasks.tieWeight (nleft i) (nright j)))*F i j))
      ((1.02+0.32*Real.log y)*(1+(span:ℝ)/W)*S) := by
  have h := transport_tied_fold hF left right hleft hright nleft nright eligible
  exact transport_marked h hS hy hD W hW a span offset R hoffset hR C Bcap

/-- The arithmetic part of the dyadic short-box span. The premise on the
span comes from the physical log-width and the number of odd factors. -/
theorem span_cost (L : ℝ) (W span : ℕ) (hL : 1262 ≤ L) (hW : L ≤ W)
    (hThree : (1.09:ℝ) ≤ Real.log 3)
    (hspan : (span:ℝ) ≤ 2000*Real.log 2+(0.175*L+Real.log 2)/Real.log 3) :
    1+(span:ℝ)/W ≤ 2.27 := by
  have hw : (0:ℝ)<W := by linarith only [hL,hW]
  have ll : Real.log 2 ≤ 0.694 := by linarith only [Real.log_two_lt_d9]
  have hh : 0 ≤ 0.175*L+Real.log 2 := by
    have := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
    linarith only [this,hL]
  have hsmall : (span:ℝ) ≤ 1.27*W := calc
    _ ≤ 2000*Real.log 2+(0.175*L+Real.log 2)/Real.log 3 := hspan
    _ ≤ 2000*0.694+(0.175*L+0.694)/1.09 := by
      gcongr
    _ ≤ 1.27*L := by
      have hm : (0.175*L+0.694)/1.09 ≤ 1.27*L-2000*0.694 := by
        apply (div_le_iff₀ (by norm_num : (0:ℝ)<1.09)).mpr
        linarith only [hL]
      linarith only [hm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hW (by norm_num)
  have hdiv : (span:ℝ)/W ≤ 1.27 := (div_le_iff₀ hw).mpr hsmall
  linarith only [hdiv]

#print axioms adjacent_bound
#print axioms telescope
#print axioms transport_marked
#print axioms transport_base
#print axioms transport_score_average
#print axioms cdf_double
#print axioms transport_tied_fold
#print axioms transport_folded_marked
#print axioms span_cost

end

end OppermannP2.ScoreSievePrefixCoupon
