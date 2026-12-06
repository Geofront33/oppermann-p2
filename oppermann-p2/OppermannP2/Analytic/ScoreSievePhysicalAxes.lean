import OppermannP2.Analytic.ScoreSievePhysicalFootprint
import OppermannP2.Analytic.ScoreSieveDyadicPartition
import OppermannP2.Analytic.ScoreSieveWordMasksFibers
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Squarefree

/-! Distinct physical axes have distinct prime-set descriptions. -/

namespace OppermannP2.ScoreSievePhysicalAxes

open Finset Real ScoreSieveScoreGeometry ScoreSievePhysicalFootprint
open ScoreSieveDyadicBudget
open ScoreSieveFirstLayer ScoreSievePhysical
open LegendreP2.FullScore (Cell)
open LegendreP2.NestedWeights (accepted coefficient)
open scoped Classical

noncomputable section

abbrev PrimeAxes := Finset ℕ × Finset ℕ
abbrev MarkedAxes := ℕ × PrimeAxes

def product (s : Finset ℕ) : ℕ := ∏ q ∈ s, q

def encode (a : MarkedAxes) : Cell := (product a.2.1, a.1 * product a.2.2)

theorem encode_product {a : MarkedAxes} (h : Disjoint a.2.1 a.2.2) :
    (encode a).1 * (encode a).2 = a.1 * product (a.2.1 ∪ a.2.2) := by
  simp only [encode, product, prod_union h]
  ac_rfl

def Admissible (ordinary : Finset ℕ) (a : MarkedAxes) : Prop :=
  a.2.1 ⊆ ordinary ∧ a.2.2 ⊆ ordinary ∧
    (a.1 = 1 ∨ a.1.Prime ∧ Odd a.1 ∧ a.1 ∉ ordinary)

def decode (ordinary : Finset ℕ) (a : Cell) : MarkedAxes :=
  (product (a.2.primeFactors \ ordinary), a.1.primeFactors, a.2.primeFactors ∩ ordinary)

theorem product_pos {s : Finset ℕ} (h : ∀ q ∈ s, q.Prime) : 0 < product s :=
  Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun q hq => (h q hq).ne_zero)

theorem product_odd {s : Finset ℕ} (h : ∀ q ∈ s, Odd q) : Odd (product s) := by
  induction s using Finset.induction_on with
  | empty => simp [product]
  | insert p ps hp ih =>
    rw [product, prod_insert hp]
    exact (h p (mem_insert_self _ _)).mul (ih (fun q hq => h q (mem_insert_of_mem hq)))

theorem product_squarefree {s : Finset ℕ} (h : ∀ q ∈ s, q.Prime) : Squarefree (product s) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq different
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (h p hp) (h q hq)).mpr different)
  · exact fun p hp => (h p hp).squarefree

theorem encoded_odd {ordinary : Finset ℕ} {a : MarkedAxes}
    (h : Admissible ordinary a) (hO : ∀ p ∈ ordinary, Odd p) :
    Odd (encode a).1 ∧ Odd (encode a).2 := by
  have markOdd : Odd a.1 := h.2.2.elim (fun e => e ▸ odd_one) (fun hp => hp.2.1)
  exact ⟨product_odd (fun q hq => hO q (h.1 hq)),
    markOdd.mul (product_odd (fun q hq => hO q (h.2.1 hq)))⟩

private theorem column_factors {ordinary : Finset ℕ} {a : MarkedAxes}
    (h : Admissible ordinary a) (hO : ∀ p ∈ ordinary, p.Prime) :
    (encode a).2.primeFactors = if a.1 = 1 then a.2.2 else insert a.1 a.2.2 := by
  have hp : ∀ q ∈ a.2.2, q.Prime := fun q hq => hO q (h.2.1 hq)
  change (a.1 * product a.2.2).primeFactors = _
  by_cases e : a.1 = 1
  · rw [ite_eq_left e, e, one_mul]
    exact Nat.primeFactors_prod hp
  · have prime := h.2.2.resolve_left e
    rw [ite_eq_right e, Nat.primeFactors_mul prime.1.ne_zero (product_pos hp).ne', prime.1.primeFactors]
    rw [show (product a.2.2).primeFactors = a.2.2 from Nat.primeFactors_prod hp, singleton_union]

/-- Factoring the two physical integers recovers the row set, the
ordinary column set, and the separate mark. -/
theorem decode_encode {ordinary : Finset ℕ} {a : MarkedAxes}
    (h : Admissible ordinary a) (hO : ∀ p ∈ ordinary, p.Prime) :
    decode ordinary (encode a) = a := by
  have hrow : (encode a).1.primeFactors = a.2.1 := Nat.primeFactors_prod fun q hq => hO q (h.1 hq)
  have hcol := column_factors h hO
  unfold decode
  rw [hrow, hcol]
  by_cases e : a.1 = 1
  · rw [ite_eq_left e, sdiff_eq_empty_iff_subset.mpr h.2.1, inter_eq_left.mpr h.2.1]
    apply Prod.ext
    · simpa [product] using e.symm
    · rfl
  · have hn := (h.2.2.resolve_left e).2.2
    rw [ite_eq_right e]
    have hdiff : insert a.1 a.2.2 \ ordinary = {a.1} := by
      ext p
      simp only [mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h' | h', hout⟩
        · exact h'
        · exact (hout (h.2.1 h')).elim
      · rintro rfl
        exact ⟨Or.inl rfl, hn⟩
    have hinter : insert a.1 a.2.2 ∩ ordinary = a.2.2 := by
      ext p
      simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨rfl | hp, hi⟩
        · exact (hn hi).elim
        · exact hp
      · exact fun hp => ⟨Or.inr hp, h.2.1 hp⟩
    rw [hdiff, hinter]
    exact Prod.ext (by simp [product]) rfl

/-- The marked axes inject even when the supports of the base and all
marked terms are combined before partitioning into rectangles. -/
theorem encode_injOn {ordinary : Finset ℕ} (hO : ∀ p ∈ ordinary, p.Prime) :
    Set.InjOn encode {a | Admissible ordinary a} := by
  intro a ha b hb eq
  rw [← decode_encode ha hO, ← decode_encode hb hO, eq]

/-- The Möbius fold uses the gcd of the complete physical axes. The
external mark is automatically coprime to the ordinary row. -/
theorem encoded_coprime_iff {ordinary : Finset ℕ} {a : MarkedAxes}
    (h : Admissible ordinary a) (hO : ∀ p ∈ ordinary, p.Prime) :
    (encode a).1.Coprime (encode a).2 ↔ Disjoint a.2.1 a.2.2 := by
  have hr : (encode a).1 ≠ 0 := (product_pos (fun q hq => hO q (h.1 hq))).ne'
  have hm : 0 < a.1 := h.2.2.elim (fun e => e ▸ Nat.one_pos) (fun hp => hp.1.pos)
  have hc : (encode a).2 ≠ 0 :=
    Nat.mul_ne_zero hm.ne' (product_pos (fun q hq => hO q (h.2.1 hq))).ne'
  have hrow : (encode a).1.primeFactors = a.2.1 := Nat.primeFactors_prod fun q hq => hO q (h.1 hq)
  rw [← Nat.disjoint_primeFactors hr hc, hrow, column_factors h hO]
  by_cases e : a.1 = 1
  · rw [ite_eq_left e]
  · rw [ite_eq_right e, disjoint_insert_right]
    exact ⟨fun hh => hh.2, fun hd =>
      ⟨fun hm => (h.2.2.resolve_left e).2.2 (h.1 hm), hd⟩⟩

theorem encoded_squarefree {ordinary : Finset ℕ} {a : MarkedAxes}
    (h : Admissible ordinary a) (hO : ∀ p ∈ ordinary, p.Prime) :
    Squarefree (encode a).1 ∧ Squarefree (encode a).2 := by
  have hprime (q : ℕ) (hq : q ∈ a.2.2) : q.Prime := hO q (h.2.1 hq)
  refine ⟨product_squarefree (fun q hq => hO q (h.1 hq)), ?_⟩
  change Squarefree (a.1 * product a.2.2)
  rcases h.2.2 with hp | hp
  · rw [hp, one_mul]
    exact product_squarefree hprime
  · have hc : a.1.Coprime (product a.2.2) := by
      apply (Nat.disjoint_primeFactors hp.1.ne_zero (product_pos hprime).ne').mp
      rw [hp.1.primeFactors, show (product a.2.2).primeFactors = a.2.2 from Nat.primeFactors_prod hprime]
      exact disjoint_singleton_left.mpr (fun hin => hp.2.2 (h.2.1 hin))
    exact (Nat.squarefree_mul hc).mpr ⟨hp.1.squarefree, product_squarefree hprime⟩

/-- A routed word determines the finite outside-row and middle-column
prime sets before they are encoded as physical axes. -/
def ofPieces {xs : List ℕ} (v : Pieces xs) (p : ℕ) : MarkedAxes :=
  (p, (v.pre ++ v.suf).toFinset, v.mid.toFinset)

theorem encode_ofPieces {xs : List ℕ} (v : Pieces xs) (p : ℕ) (nd : xs.Nodup) :
    encode (ofPieces v p) = (rowFactor v, columnFactor v p) := by
  have h : (v.pre ++ v.mid ++ v.suf).Nodup := v.join ▸ nd
  obtain ⟨hleft, hright, hdis⟩ := List.nodup_append.mp h
  obtain ⟨hpre, hmid, _⟩ := List.nodup_append.mp hleft
  have hrow : (v.pre ++ v.suf).Nodup := List.nodup_append.mpr
    ⟨hpre, hright, fun a ha b hb => hdis a (List.mem_append_left _ ha) b hb⟩
  simp only [encode, ofPieces, product, rowFactor, columnFactor,
    List.prod_toFinset _ hrow, List.prod_toFinset _ hmid, List.map_id', List.prod_append]

/-- Combining a family of ordinary two-axis fibers indexes each entry by
its own mark, including the unit mark of the base term. -/
def markedSupport (marks : Finset ℕ) (family : ℕ → Finset PrimeAxes) : Finset MarkedAxes :=
  marks.biUnion (fun p => (family p).image fun a => (p, a))

theorem mem_markedSupport {marks : Finset ℕ} {family : ℕ → Finset PrimeAxes} {a : MarkedAxes} :
    a ∈ markedSupport marks family ↔ a.1 ∈ marks ∧ a.2 ∈ family a.1 := by
  simp only [markedSupport, mem_biUnion, mem_image]
  constructor
  · rintro ⟨p, hp, b, hb, rfl⟩
    exact ⟨hp, hb⟩
  · rintro ⟨hp, ha⟩
    exact ⟨a.1, hp, a.2, ha, rfl⟩

theorem sum_markedSupport (marks : Finset ℕ) (family : ℕ → Finset PrimeAxes)
    (f : MarkedAxes → ℝ) :
    (∑ a ∈ markedSupport marks family, f a) =
      ∑ p ∈ marks, ∑ a ∈ family p, f (p, a) := by
  unfold markedSupport
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro p _
    rw [sum_image (fun a _ b _ h => congrArg Prod.snd h)]
  · intro p hp q hq ne
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨x, _, ex⟩ := mem_image.mp ha
    obtain ⟨y, _, ey⟩ := mem_image.mp hb
    exact ne (congrArg Prod.fst (ex.trans ey.symm))

def physicalSupport (source : Finset MarkedAxes) : Finset Cell := source.image encode

theorem mem_physicalSupport {ordinary : Finset ℕ} {source : Finset MarkedAxes}
    (h : ∀ a ∈ source, Admissible ordinary a) (hO : ∀ p ∈ ordinary, p.Prime) {k : Cell} :
    k ∈ physicalSupport source ↔ decode ordinary k ∈ source ∧ encode (decode ordinary k) = k := by
  unfold physicalSupport
  constructor
  · intro hk
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hk
    rw [decode_encode (h a ha) hO]
    exact ⟨ha, rfl⟩
  · rintro ⟨hk, hk'⟩
    exact mem_image.mpr ⟨_, hk, hk'⟩

theorem physicalSupport_odd {ordinary : Finset ℕ} {source : Finset MarkedAxes}
    (h : ∀ a ∈ source, Admissible ordinary a) (hO : ∀ p ∈ ordinary, Odd p) :
    ∀ k ∈ physicalSupport source, Odd k.1 ∧ Odd k.2 := by
  intro k hk
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hk
  exact encoded_odd (h a ha) hO

theorem sum_physicalSupport {ordinary : Finset ℕ} (source : Finset MarkedAxes)
    (h : ∀ a ∈ source, Admissible ordinary a) (hO : ∀ p ∈ ordinary, p.Prime)
    (f : MarkedAxes → ℝ) :
    (∑ k ∈ physicalSupport source, f (decode ordinary k)) = ∑ a ∈ source, f a := by
  unfold physicalSupport
  rw [sum_image (fun a ha b hb eq => encode_injOn hO (h a ha) (h b hb) eq)]
  exact sum_congr rfl fun a ha => by rw [decode_encode (h a ha) hO]

def ordinarySet (X : ℝ) : Finset ℕ := (primesBelow (exp ((31 / 250 : ℝ) * log X))).toFinset

theorem mem_ordinarySet {X : ℝ} {p : ℕ} :
    p ∈ ordinarySet X ↔ p.Prime ∧ 3 ≤ p ∧ (p : ℝ) < exp ((31 / 250 : ℝ) * log X) := by
  unfold ordinarySet
  rw [List.mem_toFinset]
  exact (primesBelow_spec _).complete p

theorem ordinarySet_primes (X : ℝ) : ∀ p ∈ ordinarySet X, p.Prime :=
  fun _ h => (mem_ordinarySet.mp h).1

theorem ordinarySet_odd (X : ℝ) : ∀ p ∈ ordinarySet X, Odd p :=
  fun _ h => (ordinarySet_primes X _ h).odd_iff.mpr (mem_ordinarySet.mp h).2.1

theorem admissible_of_actual {X : ℝ} (hL : 1000 ≤ log X) {a : MarkedAxes}
    (hrow : a.2.1 ⊆ ordinarySet X) (hcol : a.2.2 ⊆ ordinarySet X)
    (mark : a.1 = 1 ∨ a.1 ∈ markedPrimes (log X)) :
    Admissible (ordinarySet X) a := by
  refine ⟨hrow, hcol, mark.imp_right ?_⟩
  intro hm
  obtain ⟨prime, lo, _⟩ := mem_markedPrimes.mp hm
  have lower : (3 : ℝ) ≤ exp ((31 / 250 : ℝ) * log X) := by
    apply le_trans _ (add_one_le_exp _)
    linarith
  have three : 3 ≤ a.1 := by exact_mod_cast lower.trans lo
  exact ⟨prime, prime.odd_iff.mpr three, fun h => (mem_ordinarySet.mp h).2.2.not_ge lo⟩

/-- An admissible marked pair enters one physical cell, and an accepted
routing witness certifies all scale bounds at that cell. -/
theorem routed_pair_footprint {X : ℝ} (xp : 0 < X) (hL : 1000 ≤ log X)
    {xs : List ℕ} (v : Pieces xs) (nd : xs.Nodup) {p cap : ℕ}
    (level : ValidLevel X p cap)
    (ordinary : ∀ q ∈ xs, q ∈ ordinarySet X)
    (env : Envelope eulerCharge (EulerScoreLaw.delta * (cap : ℝ)) xs)
    (route : Route eulerCharge (alpha * log X) (EulerScoreLaw.delta * (cap : ℝ)) v) :
    let k := dyadicIndex (encode (ofPieces v p))
    Footprint X {k} ∧
      (alpha * log X ≤ scoreSum eulerCharge xs → X ^ physicalAlpha / 2 ≤ LegendreP2.FullScore.row k) := by
  have pp : 0 < p := level.elim (fun e => e.1 ▸ Nat.one_pos)
    (fun h => (mem_markedPrimes.mp h.1).1.pos)
  have hOr (q : ℕ) (hq : q ∈ xs) :=
    (mem_ordinarySet.mp (ordinary q hq)).2
  obtain ⟨hr, hc⟩ := factors_pos v pp (fun q hq => (by decide : 1 ≤ 3).trans (hOr q hq).1)
  rw [encode_ofPieces v p nd]
  exact of_euler_route xp hL v level (fun q hq => ⟨(hOr q hq).1, (hOr q hq).2.le⟩) env route _
    (log2_box hr) (log2_box hc).1

def acceptedWords (X : ℝ) (terminal : ℕ → ℤ) (cap : ℕ) (checked : Bool) : Finset (List ℕ) :=
  (LegendreP2.NestedDivisors.terms (primesBelow (exp ((31 / 250 : ℝ) * log X)))).filter
    (accepted (fun s q => s - EulerScoreLaw.charge q) (fun s q => terminal q < s) (cap : ℤ) checked)

def acceptedModuli (X : ℝ) (terminal : ℕ → ℤ) (cap : ℕ) (checked : Bool) : Finset (Finset ℕ) :=
  (acceptedWords X terminal cap checked).image List.toFinset

theorem accepted_word_sublist {X : ℝ} {terminal : ℕ → ℤ} {cap : ℕ} {checked : Bool}
    {xs : List ℕ} (h : xs ∈ acceptedWords X terminal cap checked) :
    xs.Sublist (primesBelow (exp ((31 / 250 : ℝ) * log X))) :=
  List.mem_sublists'.mp (List.mem_toFinset.mp (mem_filter.mp h).1)

theorem accepted_word_descending {X : ℝ} {terminal : ℕ → ℤ} {cap : ℕ} {checked : Bool}
    {xs : List ℕ} (h : xs ∈ acceptedWords X terminal cap checked) : xs.Pairwise (· > ·) :=
  (primesBelow_spec _).descending.sublist (accepted_word_sublist h)

theorem accepted_word_inj {X : ℝ} {terminal : ℕ → ℤ} {cap : ℕ} {checked : Bool}
    {xs ys : List ℕ} (hx : xs ∈ acceptedWords X terminal cap checked)
    (hy : ys ∈ acceptedWords X terminal cap checked) (h : xs.toFinset = ys.toFinset) : xs = ys := by
  apply (accepted_word_descending hx).eq_of_mem_iff (accepted_word_descending hy)
  intro q
  rw [← List.mem_toFinset, h, List.mem_toFinset]

/-- Remove rejected words and replace each accepted word by its ordinary
prime set, retaining exactly one term and the original sign. -/
theorem remainder_eq_accepted_moduli (span origin mark : ℕ) (X : ℝ) (terminal : ℕ → ℤ)
    (cap : ℕ) (checked : Bool) :
    ScoreSieveHardExpansion.remainder span origin mark terminal EulerScoreLaw.charge (cap : ℤ) checked
      (primesBelow (exp ((31 / 250 : ℝ) * log X))) =
    ∑ d ∈ acceptedModuli X terminal cap checked,
      (-1 : ℝ) ^ d.card * ScoreSieveOddTent.discrepancy span origin (mark * product d) := by
  calc
    _ = ∑ xs ∈ acceptedWords X terminal cap checked,
        (-1 : ℝ) ^ xs.length * ScoreSieveOddTent.discrepancy span origin (mark * xs.prod) := by
      unfold ScoreSieveHardExpansion.remainder acceptedWords
      rw [sum_filter]
      apply sum_congr rfl
      intro xs _
      unfold ScoreSieveHardExpansion.sign coefficient
      split_ifs <;> simp
    _ = _ := by
      unfold acceptedModuli
      rw [sum_image (fun x hx y hy h => accepted_word_inj hx hy h)]
      apply sum_congr rfl
      intro xs hxs
      have nd := (accepted_word_descending hxs).nodup
      rw [List.toFinset_card_of_nodup nd]
      simp only [product, List.prod_toFinset _ nd, List.map_id']

/-- The accepted-word support comes with a valid two-ended selection for
each marked or unmarked recursion level. -/
theorem select_accepted_word {X : ℝ} (hL : 1000 ≤ log X) {p cap : ℕ}
    {terminal : ℕ → ℤ} {checked : Bool} {xs : List ℕ}
    (level : ValidLevel X p cap) (mode : checked = false → p = 1)
    (choices : ∀ q ∈ ordinarySet X, ∃ w > 0, (terminal q, w) ∈ EulerScoreLaw.law q)
    (word : xs ∈ acceptedWords X terminal cap checked) :
    ∃ v : Pieces xs, Route eulerCharge (alpha * log X) (EulerScoreLaw.delta * (cap : ℝ)) v := by
  have lp : 0 < log X := by linarith
  have hmem (q : ℕ) (hq : q ∈ xs) :
      q ∈ primesBelow (exp ((31 / 250 : ℝ) * log X)) := (accepted_word_sublist word).subset hq
  have hOrd (q : ℕ) (hq : q ∈ xs) : q ∈ ordinarySet X := List.mem_toFinset.mpr (hmem q hq)
  have hordered : xs.Pairwise fun a b => EulerScoreLaw.charge b ≤ EulerScoreLaw.charge a :=
    (accepted_word_descending word).imp fun h => EulerScoreLaw.charge_mono h.le
  have hEnv := accepted_envelope hL level mode hmem (fun q hq => choices q (hOrd q hq)) hordered
    (mem_filter.mp word).2
  have hrow (q : ℕ) (hq : q ∈ xs) : eulerCharge q ≤ (31 / 250 : ℝ) * log X + EulerScoreLaw.delta := by
    obtain ⟨prime, hq3, hqhi⟩ := mem_ordinarySet.mp (hOrd q hq)
    have hLog := log_le_log (Nat.cast_pos.mpr prime.pos) hqhi.le
    rw [log_exp] at hLog
    exact (charge_rounding hq3).2.trans (add_le_add_left hLog _)
  have hcap : (31 / 250 : ℝ) * log X + EulerScoreLaw.delta < alpha * log X := by
    norm_num
    linarith
  have hn (q : ℕ) (_ : q ∈ xs) : 0 ≤ eulerCharge q := by
    change 0 ≤ EulerScoreLaw.delta * (EulerScoreLaw.charge q : ℝ)
    have hc : (0 : ℝ) ≤ EulerScoreLaw.charge q := by
      exact_mod_cast (show 0 ≤ EulerScoreLaw.charge q from Int.natCast_nonneg _)
    positivity
  have ho : xs.Pairwise fun a b => eulerCharge b ≤ eulerCharge a := by
    apply hordered.imp
    intro a b h
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num : 0 ≤ EulerScoreLaw.delta)
  obtain ⟨v, hv, _⟩ := select (by positivity : 0 < alpha * log X)
    (by positivity : 0 ≤ (31 / 250 : ℝ) * log X + EulerScoreLaw.delta)
    hcap (by positivity : 0 ≤ EulerScoreLaw.delta * (cap : ℝ)) ho hn hrow hEnv
  exact ⟨v, hv⟩

open ScoreSieveWordMasks (axes bin fiberWeight mem_axes sum_axes_eq_sum_moduli)

/-- Data for a supported mark and a fixed choice of terminal scores. -/
structure AxisLevel (X : ℝ) (terminal : ℕ → ℤ) (p cap : ℕ) (checked : Bool) : Prop where
  log_lower : 1000 ≤ log X
  valid : ValidLevel X p cap
  base_mode : checked = false → p = 1
  choices : ∀ q ∈ ordinarySet X, ∃ w > 0, (terminal q, w) ∈ EulerScoreLaw.law q

def primeWord (d : Finset ℕ) : List ℕ := d.sort (· ≥ ·)

theorem primeWord_mem {X : ℝ} {terminal : ℕ → ℤ} {cap : ℕ} {checked : Bool}
    {d : Finset ℕ} (hd : d ∈ acceptedModuli X terminal cap checked) :
    primeWord d ∈ acceptedWords X terminal cap checked := by
  obtain ⟨xs, hxs, rfl⟩ := mem_image.mp hd
  unfold primeWord
  rw [(List.toFinset_sort (r := (· ≥ ·)) (accepted_word_descending hxs).nodup).mpr
    ((accepted_word_descending hxs).imp fun h => h.le)]
  exact hxs

theorem primeWord_toFinset (d : Finset ℕ) : (primeWord d).toFinset = d := sort_toFinset _ _

theorem acceptedModuli_subset {X : ℝ} {terminal : ℕ → ℤ} {cap : ℕ} {checked : Bool}
    {d : Finset ℕ} (hd : d ∈ acceptedModuli X terminal cap checked) : d ⊆ ordinarySet X := by
  obtain ⟨xs, hx, rfl⟩ := mem_image.mp hd
  intro q hq
  exact List.mem_toFinset.mpr ((accepted_word_sublist hx).subset (List.mem_toFinset.mp hq))

def canonicalPieces {X : ℝ} {terminal : ℕ → ℤ} {p cap : ℕ} {checked : Bool}
    (level : AxisLevel X terminal p cap checked) (d : Finset ℕ) : Pieces (primeWord d) :=
  if hd : d ∈ acceptedModuli X terminal cap checked then
    Classical.choose (select_accepted_word level.log_lower level.valid level.base_mode level.choices
      (primeWord_mem hd))
  else ⟨primeWord d, [], [], by simp⟩

theorem canonical_route {X : ℝ} {terminal : ℕ → ℤ} {p cap : ℕ} {checked : Bool}
    (level : AxisLevel X terminal p cap checked) {d : Finset ℕ}
    (hd : d ∈ acceptedModuli X terminal cap checked) :
    Route eulerCharge (alpha * log X) (EulerScoreLaw.delta * (cap : ℝ)) (canonicalPieces level d) := by
  rw [canonicalPieces, dite_eq_left hd]
  exact Classical.choose_spec (select_accepted_word level.log_lower level.valid level.base_mode
    level.choices (primeWord_mem hd))

theorem ofPieces_union {xs : List ℕ} (v : Pieces xs) (p : ℕ) :
    (ofPieces v p).2.1 ∪ (ofPieces v p).2.2 = xs.toFinset := by
  simp only [ofPieces, List.toFinset_append, v.join]
  ac_rfl

theorem ofPieces_disjoint {xs : List ℕ} (v : Pieces xs) (p : ℕ) (hn : xs.Nodup) :
    Disjoint (ofPieces v p).2.1 (ofPieces v p).2.2 := by
  unfold ofPieces
  apply disjoint_left.mpr
  intro q hr hc
  have hn' : (v.pre ++ v.mid ++ v.suf).Nodup := v.join ▸ hn
  obtain ⟨hleft, _, hlast⟩ := List.nodup_append.mp hn'
  obtain ⟨_, _, hfirst⟩ := List.nodup_append.mp hleft
  have hc' : q ∈ v.mid := List.mem_toFinset.mp hc
  rcases List.mem_append.mp (List.mem_toFinset.mp hr) with hp | hs
  · exact hfirst q hp q hc' rfl
  · exact hlast q (List.mem_append_right _ hc') q hs rfl

def rowCount {X : ℝ} {terminal : ℕ → ℤ} {p cap : ℕ} {checked : Bool}
    (level : AxisLevel X terminal p cap checked) (key : ℕ → ℕ) (d : Finset ℕ) (i : ℕ) : ℕ :=
  (bin (ofPieces (canonicalPieces level d) p).2.1 key i).card

theorem rowCount_fits {X : ℝ} {terminal : ℕ → ℤ} {p cap : ℕ} {checked : Bool}
    (level : AxisLevel X terminal p cap checked) (key : ℕ → ℕ) (d : Finset ℕ) (i : ℕ) :
    rowCount level key d i ≤ (bin d key i).card := by
  apply card_le_card
  intro q hq
  simp only [bin, mem_filter] at hq ⊢
  refine ⟨?_, hq.2⟩
  rw [← primeWord_toFinset d, ← ofPieces_union (canonicalPieces level d) p]
  exact mem_union_left _ hq.1

def acceptedAxes {X : ℝ} {terminal : ℕ → ℤ} {p cap : ℕ} {checked : Bool}
    (level : AxisLevel X terminal p cap checked) (key : ℕ → ℕ) : Finset PrimeAxes :=
  @Finset.biUnion _ _ (Classical.decEq _) (acceptedModuli X terminal cap checked)
    (fun d => axes d key (rowCount level key d))

private theorem classical_union (a b : Finset ℕ) :
    (letI : DecidableEq ℕ := Classical.decEq ℕ; a ∪ b) = a ∪ b := by
  ext q
  simp only [mem_union]

theorem mem_acceptedAxes {X : ℝ} {terminal : ℕ → ℤ} {p cap : ℕ} {checked : Bool}
    {level : AxisLevel X terminal p cap checked} {key : ℕ → ℕ} {a : PrimeAxes} :
    a ∈ acceptedAxes level key ↔
      a.1 ∪ a.2 ∈ acceptedModuli X terminal cap checked ∧
      a ∈ axes (a.1 ∪ a.2) key (rowCount level key (a.1 ∪ a.2)) := by
  simp only [acceptedAxes, mem_biUnion]
  constructor
  · rintro ⟨d, hd, ha⟩
    have hun := (mem_axes.mp ha).1
    rw [classical_union] at hun
    rw [hun]
    exact ⟨hd, ha⟩
  · rintro ⟨hd, ha⟩
    exact ⟨a.1 ∪ a.2, hd, ha⟩

theorem acceptedAxes_admissible {X : ℝ} {terminal : ℕ → ℤ} {p cap : ℕ} {checked : Bool}
    {level : AxisLevel X terminal p cap checked} {key : ℕ → ℕ} {a : PrimeAxes}
    (ha : a ∈ acceptedAxes level key) : Admissible (ordinarySet X) (p, a) := by
  have hall := acceptedModuli_subset (mem_acceptedAxes.mp ha).1
  exact admissible_of_actual level.log_lower (subset_union_left.trans hall) (subset_union_right.trans hall)
    (level.valid.imp (fun h => h.1) (fun h => h.1))

/-- The accepted support uses the canonical row multiplicities, with
exact original sign and reciprocal-binomial total weight. -/
theorem remainder_eq_accepted_axes (span origin : ℕ) {X : ℝ} {terminal : ℕ → ℤ}
    {p cap : ℕ} {checked : Bool} (level : AxisLevel X terminal p cap checked) (key : ℕ → ℕ) :
    ScoreSieveHardExpansion.remainder span origin p terminal EulerScoreLaw.charge (cap : ℤ) checked
      (primesBelow (exp ((31 / 250 : ℝ) * log X))) =
    ∑ a ∈ acceptedAxes level key,
      fiberWeight (a.1 ∪ a.2) key (rowCount level key (a.1 ∪ a.2)) *
        ((-1 : ℝ) ^ (a.1.card + a.2.card) *
          ScoreSieveOddTent.discrepancy span origin ((encode (p, a)).1 * (encode (p, a)).2)) := by
  rw [remainder_eq_accepted_moduli span origin p X terminal cap checked,
    ← sum_axes_eq_sum_moduli _ key (rowCount level key) (fun d _ i _ => rowCount_fits level key d i)]
  refine sum_congr ?_ ?_
  · ext a
    simp only [acceptedAxes, mem_biUnion]
  intro a ha
  obtain ⟨d, _, hd'⟩ := mem_biUnion.mp ha
  have hd := (mem_axes.mp hd').2.1
  simp only [classical_union]
  rw [card_union_of_disjoint hd, encode_product hd]

end

end OppermannP2.ScoreSievePhysicalAxes
