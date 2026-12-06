module

public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Induction
public import Mathlib.Data.List.Pairwise
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace OppermannP2.ScoreSieveScoreGeometry

variable {ι : Type*}

def scoreSum (charge : ι → ℝ) (xs : List ι) : ℝ := (xs.map charge).sum

@[simp] theorem scoreSum_nil (charge : ι → ℝ) : scoreSum charge [] = 0 := rfl

@[simp] theorem scoreSum_cons (charge : ι → ℝ) (q : ι) (xs : List ι) :
    scoreSum charge (q :: xs) = charge q + scoreSum charge xs := rfl

@[simp] theorem scoreSum_append (charge : ι → ℝ) (xs ys : List ι) :
    scoreSum charge (xs ++ ys) = scoreSum charge xs + scoreSum charge ys := by
  simp [scoreSum]

@[simp] theorem scoreSum_reverse (charge : ι → ℝ) (xs : List ι) :
    scoreSum charge xs.reverse = scoreSum charge xs := by
  simp [scoreSum]

theorem scoreSum_nonneg {charge : ι → ℝ} {xs : List ι}
    (hpos : ∀ q ∈ xs, 0 ≤ charge q) : 0 ≤ scoreSum charge xs := by
  apply List.sum_nonneg
  intro t ht
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
  exact hpos q hq

theorem scoreSum_take_mono {charge : ι → ℝ} {xs : List ι}
    (hpos : ∀ q ∈ xs, 0 ≤ charge q) :
    Monotone (fun n => scoreSum charge (xs.take n)) := by
  intro i j hij
  obtain ⟨zs, hzs⟩ := List.take_prefix_take_left (l := xs) hij
  have hz : 0 ≤ scoreSum charge zs := scoreSum_nonneg fun q hq =>
    hpos q (List.mem_of_mem_take (hzs ▸ List.mem_append_right _ hq))
  have hsum := congrArg (scoreSum charge) hzs
  simp only [scoreSum_append] at hsum
  change scoreSum charge (xs.take i) ≤ scoreSum charge (xs.take j)
  rw [← hsum]
  exact le_add_of_nonneg_right hz

/-- Equal charge words have the same first threshold-crossing position,
even when their underlying factors differ. This also applies to the reversed
suffix words, with the chosen prefix score as the initial charge. -/
theorem crossing_index_eq_of_same_scores
    {charge : ι → ℝ} {xs ys : List ι} {base A : ℝ} {i j : ℕ}
    (hpos : ∀ q ∈ xs, 0 ≤ charge q) (hword : xs.map charge = ys.map charge)
    (hi : base + scoreSum charge (xs.take i) < A)
    (hi' : A ≤ base + scoreSum charge (xs.take (i + 1)))
    (hj : base + scoreSum charge (ys.take j) < A)
    (hj' : A ≤ base + scoreSum charge (ys.take (j + 1))) :
    i = j := by
  have he (n : ℕ) : scoreSum charge (xs.take n) = scoreSum charge (ys.take n) := by
    simp only [scoreSum, List.map_take, hword]
  rw [← he] at hj hj'
  have hm := scoreSum_take_mono hpos
  rcases lt_trichotomy i j with h | h | h
  · have hs := hm (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge (hi'.trans (add_le_add_right hs _)) hj).elim
  · exact h
  · have hs := hm (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge (hj'.trans (add_le_add_right hs _)) hi).elim

theorem take_scores_at_split {charge : ι → ℝ} {xs before after : List ι} {q : ι}
    (hs : xs = before ++ q :: after) :
    scoreSum charge (xs.take before.length) = scoreSum charge before ∧
      scoreSum charge (xs.take (before.length + 1)) = scoreSum charge before + charge q := by
  subst xs
  simp [List.take_length_add_append]

private theorem length_score_le {charge : ι → ℝ} {xs : List ι} {w : ℝ}
    (hw : ∀ q ∈ xs, w ≤ charge q) : (xs.length : ℝ) * w ≤ scoreSum charge xs := by
  have h := List.length_nsmul_le_sum (xs.map charge) w (fun t ht => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
    exact hw q hq)
  simpa only [List.length_map, nsmul_eq_mul, scoreSum] using h

/-- The first position where adding prefix charges meets the threshold. -/
private theorem crossing (charge : ι → ℝ) (xs : List ι) {base A : ℝ}
    (hbase : base < A) (htotal : A ≤ base + scoreSum charge xs) :
    ∃ (before : List ι) (q : ι) (after : List ι),
      xs = before ++ q :: after ∧ base + scoreSum charge before < A ∧
        A ≤ base + scoreSum charge before + charge q := by
  induction xs generalizing base with
  | nil =>
    simp only [scoreSum_nil, add_zero] at htotal
    exact (hbase.not_ge htotal).elim
  | cons q qs ih =>
    by_cases hq : A ≤ base + charge q
    · exact ⟨[], q, qs, rfl, by simpa using hbase, by simpa using hq⟩
    · obtain ⟨before, r, after, hsplit, hlo, hhi⟩ :=
        ih (base := base + charge q) (lt_of_not_ge hq)
          (by simpa only [scoreSum_cons, add_assoc] using htotal)
      exact ⟨q :: before, r, after, by simp [hsplit],
        by simpa only [scoreSum_cons, add_assoc] using hlo,
        by simpa only [scoreSum_cons, add_assoc] using hhi⟩

/-- The prefix envelope is a strict bound at every position, with one extra
copy of the current charge beyond the score of the prefix through it. -/
def Envelope (charge : ι → ℝ) (budget : ℝ) (xs : List ι) : Prop :=
  ∀ before q after, xs = before ++ q :: after →
    scoreSum charge before + 2 * charge q < budget

theorem scoreSum_le_budget {charge : ι → ℝ} {budget : ℝ} {xs : List ι}
    (hbudget : 0 ≤ budget) (hpos : ∀ q ∈ xs, 0 ≤ charge q)
    (henv : Envelope charge budget xs) : scoreSum charge xs ≤ budget := by
  cases xs using List.reverseRecOn with
  | nil => simpa using hbudget
  | append_singleton before q =>
    have hm : q ∈ before ++ [q] := by simp
    have hq := hpos q hm
    have h := henv before q [] rfl
    simp only [scoreSum_append, scoreSum_cons, scoreSum_nil, add_zero]
    linarith only [h, hq]

/-- The axes use the outside blocks together on the row and the middle
block on the column. The lists retain the actual factors and their order. -/
structure Pieces (xs : List ι) where
  pre : List ι
  mid : List ι
  suf : List ι
  join : xs = pre ++ mid ++ suf

def Pieces.rowScore {xs : List ι} (v : Pieces xs) (charge : ι → ℝ) : ℝ :=
  scoreSum charge v.pre + scoreSum charge v.suf

theorem Pieces.score_balance {xs : List ι} (v : Pieces xs) (charge : ι → ℝ) :
    v.rowScore charge + scoreSum charge v.mid = scoreSum charge xs := by
  have h := congrArg (scoreSum charge) v.join
  simp only [scoreSum_append] at h
  unfold Pieces.rowScore
  linarith only [h]

/-- The prefix and suffix crossings retain the original order information
even when some charges coincide. -/
inductive Route (charge : ι → ℝ) (A budget : ℝ) {xs : List ι} (v : Pieces xs) : Prop
  | small (score : scoreSum charge xs < A) (pre : v.pre = xs)
      (mid : v.mid = []) (suf : v.suf = [])
  | front (s : List ι) (q : ι) (pre : v.pre = s ++ [q]) (suf : v.suf = [])
      (before : scoreSum charge s < A) (after : A ≤ scoreSum charge s + charge q)
      (short : charge q ≤ A / 3 ∨ scoreSum charge s ≤ 2 * A / 3)
      (dominates : ∀ p ∈ s, charge q ≤ charge p)
      (nonempty : s ≠ [])
  | ends (q r : ι) (t z : List ι)
      (rest : v.mid ++ v.suf = q :: t) (suf : v.suf = r :: z)
      (size : v.pre.length = 1 ∨ v.pre.length = 2)
      (before : scoreSum charge v.pre < A)
      (after : A ≤ scoreSum charge v.pre + charge q)
      (large : A / 3 < charge q ∧ 2 * A / 3 < scoreSum charge v.pre)
      (lastBefore : scoreSum charge v.pre + scoreSum charge z < A)
      (lastAfter : A ≤ scoreSum charge v.pre + scoreSum charge z + charge r)
      (dominates : ∀ p ∈ v.pre, charge q ≤ charge p)
      (combined : v.rowScore charge + scoreSum charge xs <
        budget + 2 * A - scoreSum charge v.pre)

/-- Two-ended greedy selection on additive scores. The bounds concern the
selected divisor itself and do not require strict ordering of distinct scores. -/
theorem select {charge : ι → ℝ} {xs : List ι} {A cap budget : ℝ}
    (hA : 0 < A) (hcap : 0 ≤ cap) (hcapA : cap < A) (hbudget : 0 ≤ budget)
    (ord : xs.Pairwise fun p q => charge q ≤ charge p)
    (pos : ∀ q ∈ xs, 0 ≤ charge q) (bounded : ∀ q ∈ xs, charge q ≤ cap)
    (henv : Envelope charge budget xs) :
    ∃ v : Pieces xs, Route charge A budget v ∧
      (scoreSum charge xs < A → v.mid = []) ∧
      (A ≤ scoreSum charge xs → A ≤ v.rowScore charge) ∧
      v.rowScore charge < A + cap ∧
      v.rowScore charge + scoreSum charge xs ≤ budget + 4 * A / 3 := by
  have htotal := scoreSum_le_budget hbudget pos henv
  by_cases small : scoreSum charge xs < A
  · let v : Pieces xs := ⟨xs, [], [], by simp⟩
    have hr : v.rowScore charge = scoreSum charge xs := by simp [v, Pieces.rowScore]
    refine ⟨v, .small small rfl rfl rfl, fun _ => rfl, fun h => (small.not_ge h).elim, ?_, ?_⟩
    · rw [hr]
      linarith only [small, hcap]
    · rw [hr]
      linarith only [small, htotal, hA]
  have large := le_of_not_gt small
  obtain ⟨s, q, t, hsplit, hbefore, hafter⟩ := crossing charge xs (base := 0)
    (by simpa using hA) (by simpa using large)
  simp only [zero_add] at hbefore hafter
  have hq : q ∈ xs := by simp [hsplit]
  have hqcap := bounded q hq
  have hqpos := pos q hq
  have hne : s ≠ [] := by
    rintro rfl
    simp only [scoreSum_nil, zero_add] at hafter
    exact (lt_of_le_of_lt hqcap hcapA).not_ge hafter
  have hdom (p : ι) (hp : p ∈ s) : charge q ≤ charge p :=
    (List.pairwise_append.mp (hsplit ▸ ord)).2.2 p hp q List.mem_cons_self
  have hlen := length_score_le hdom
  have hqpre : charge q ≤ scoreSum charge s := by
    have hlenpos : (1 : ℝ) ≤ s.length := by
      exact_mod_cast (Nat.succ_le_of_lt (List.length_pos_iff_ne_nil.mpr hne))
    have hm := mul_le_mul_of_nonneg_right hlenpos hqpos
    simpa only [one_mul] using hm.trans hlen
  by_cases short : charge q ≤ A / 3 ∨ scoreSum charge s ≤ 2 * A / 3
  · let v : Pieces xs := ⟨s ++ [q], t, [], by simp [hsplit]⟩
    have hr : v.rowScore charge = scoreSum charge s + charge q := by
      simp [v, Pieces.rowScore]
    have hrow : v.rowScore charge ≤ 4 * A / 3 := by
      rw [hr]
      rcases short with hsmall | hsmall
      · linarith only [hbefore, hsmall]
      · linarith only [hqpre, hsmall]
    refine ⟨v, .front s q rfl rfl hbefore hafter short hdom hne,
      fun h => (small h).elim, fun _ => by rwa [hr], ?_, ?_⟩
    · rw [hr]
      linarith only [hbefore, hqcap]
    · linarith only [htotal, hrow]
  have hqthird : A / 3 < charge q := lt_of_not_ge (fun h => short (.inl h))
  have hslarge : 2 * A / 3 < scoreSum charge s := lt_of_not_ge (fun h => short (.inr h))
  have hrev : A ≤ scoreSum charge s + scoreSum charge (q :: t).reverse := by
    simpa only [hsplit, scoreSum_append, scoreSum_reverse] using large
  obtain ⟨revTail, r, revMid, hrevsplit, hlastBefore, hlastAfter⟩ :=
    crossing charge (q :: t).reverse hbefore hrev
  have hlast : q :: t = revMid.reverse ++ r :: revTail.reverse := by
    simpa using congrArg List.reverse hrevsplit
  let v : Pieces xs := ⟨s, revMid.reverse, r :: revTail.reverse, by simp [hsplit, hlast]⟩
  have hr : v.rowScore charge = scoreSum charge s + scoreSum charge revTail + charge r := by
    simp only [v, Pieces.rowScore, scoreSum_cons, scoreSum_reverse]
    linarith
  have hrcap := bounded r (by rw [hsplit, hlast]; simp)
  have hEnv := henv (s ++ revMid.reverse) r revTail.reverse (by rw [hsplit, hlast]; simp)
  simp only [scoreSum_append, scoreSum_reverse] at hEnv
  have hdEq : scoreSum charge xs = scoreSum charge s + scoreSum charge revMid +
      charge r + scoreSum charge revTail := by
    rw [hsplit, hlast]
    simp only [scoreSum_append, scoreSum_reverse, scoreSum_cons]
    linarith
  have hcombined : v.rowScore charge + scoreSum charge xs < budget + 2 * A - scoreSum charge s := by
    rw [hr, hdEq]
    linarith only [hEnv, hlastBefore]
  have hsize : s.length = 1 ∨ s.length = 2 := by
    have hlenpos := List.length_pos_iff_ne_nil.mpr hne
    by_contra hn
    have hthree : (3 : ℝ) ≤ s.length := by
      exact_mod_cast (show 3 ≤ s.length by omega)
    have hqthree := (mul_le_mul_of_nonneg_right hthree hqpos).trans hlen
    linarith only [hbefore, hqthird, hqthree]
  have tr : Route charge A budget v :=
    .ends q r t revTail.reverse hlast.symm rfl hsize hbefore hafter ⟨hqthird, hslarge⟩
      (by simpa only [v, scoreSum_reverse] using hlastBefore)
      (by simpa only [v, scoreSum_reverse] using hlastAfter) hdom hcombined
  refine ⟨v, tr, fun h => (small h).elim, fun _ => by rwa [hr], ?_, ?_⟩
  · rw [hr]
    linarith only [hlastBefore, hrcap]
  · linarith only [hcombined, hslarge]

/-- Integer lattice scores are interpreted physically by multiplying their
real casts by the fixed positive mesh. -/
def scaledIntCharge (δ : ℝ) (charge : ι → ℤ) (p : ι) : ℝ := δ * (charge p : ℝ)

@[simp] theorem scoreSum_scaledIntCharge (δ : ℝ) (charge : ι → ℤ) (xs : List ι) :
    scoreSum (scaledIntCharge δ charge) xs = δ * (((xs.map charge).sum : ℤ) : ℝ) := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    simp only [scoreSum_cons, scaledIntCharge, ih, List.map_cons, List.sum_cons, Int.cast_add,
      mul_add]

theorem envelope_scaledIntCharge {δ : ℝ} {charge : ι → ℤ} {xs : List ι} {budget : ℤ}
    (hδ : 0 < δ) (henv : ∀ before q after, xs = before ++ q :: after →
      (before.map charge).sum + 2 * charge q < budget) :
    Envelope (scaledIntCharge δ charge) (δ * (budget : ℝ)) xs := by
  intro before q after hsplit
  have h : (((before.map charge).sum : ℤ) : ℝ) + 2 * (charge q : ℝ) < (budget : ℝ) := by
    exact_mod_cast henv before q after hsplit
  simp only [scoreSum_scaledIntCharge, scaledIntCharge]
  have hh := mul_lt_mul_of_pos_left h hδ
  rw [mul_add, mul_left_comm δ 2 (charge q : ℝ)] at hh
  exact hh

/-- Adapter for accepted sieve words with integer prefix budgets and a real
geometric threshold. The cap is stated in physical score units. -/
theorem select_scaledInt {charge : ℕ → ℤ} {xs : List ℕ} {δ A cap : ℝ} {budget : ℤ}
    (hδ : 0 < δ) (hA : 0 < A) (hcap : 0 ≤ cap) (hcapA : cap < A)
    (hbudget : 0 ≤ budget) (ord : xs.Pairwise fun p q => charge q ≤ charge p)
    (pos : ∀ q ∈ xs, 0 < charge q)
    (bounded : ∀ q ∈ xs, δ * (charge q : ℝ) ≤ cap)
    (henv : ∀ before q after, xs = before ++ q :: after →
      (before.map charge).sum + 2 * charge q < budget) :
    let b := scaledIntCharge δ charge
    ∃ v : Pieces xs, Route b A (δ * (budget : ℝ)) v ∧
      (scoreSum b xs < A → v.mid = []) ∧ (A ≤ scoreSum b xs → A ≤ v.rowScore b) ∧
      v.rowScore b < A + cap ∧ v.rowScore b + scoreSum b xs ≤ δ * (budget : ℝ) + 4 * A / 3 := by
  have hbud : (0 : ℝ) ≤ budget := by exact_mod_cast hbudget
  have horder : xs.Pairwise fun p q => scaledIntCharge δ charge q ≤ scaledIntCharge δ charge p :=
    ord.imp fun h => mul_le_mul_of_nonneg_left (by exact_mod_cast h) hδ.le
  have hpos q (hq : q ∈ xs) : 0 ≤ scaledIntCharge δ charge q := by
    have h : (0 : ℝ) ≤ charge q := by exact_mod_cast (pos q hq).le
    exact mul_nonneg hδ.le h
  exact select hA hcap hcapA (mul_nonneg hδ.le hbud) horder hpos bounded
    (envelope_scaledIntCharge hδ henv)

private theorem eq_singleton_of_length {xs : List ι} (h : xs.length = 1) :
    ∃ p, xs = [p] := by
  cases xs with
  | nil => simp at h
  | cons p ps =>
    cases ps with
    | nil => exact ⟨p, rfl⟩
    | cons q qs => simp at h

/-- A row close to the product bound contains an ordinary factor in one
of two narrow score bands, or contains a pair in one such band. -/
inductive NearCorner (charge : ι → ℝ) (A W : ℝ) {xs : List ι} (v : Pieces xs) : Prop
  | frontLow (q : ι) (mem : q ∈ v.pre)
      (lo : A / 3 - W ≤ charge q) (hi : charge q ≤ A / 3)
  | frontHigh (p q : ι) (pre : v.pre = [p, q]) (suf : v.suf = [])
      (lo₁ : 2 * A / 3 - W ≤ charge p) (hi₁ : charge p ≤ 2 * A / 3)
      (lo₂ : 2 * A / 3 - W ≤ charge q) (hi₂ : charge q ≤ 2 * A / 3)
  | endsHigh (p : ι) (pre : v.pre = [p])
      (lo : 2 * A / 3 < charge p) (hi : charge p ≤ 2 * A / 3 + W)
  | endsLow (p q : ι) (pre : v.pre = [p, q])
      (lo₁ : A / 3 < charge p) (hi₁ : charge p ≤ A / 3 + W)
      (lo₂ : A / 3 < charge q) (hi₂ : charge q ≤ A / 3 + W)

theorem Route.nearCorner {charge : ι → ℝ} {xs : List ι} {v : Pieces xs}
    {A W budget : ℝ} (route : Route charge A budget v) (hA : 0 < A) (hW : W ≤ A / 9)
    (htotal : scoreSum charge xs ≤ budget)
    (hcorner : budget + 4 * A / 3 - W ≤ v.rowScore charge + scoreSum charge xs) :
    NearCorner charge A W v := by
  have hrow : 4 * A / 3 - W ≤ v.rowScore charge := by linarith only [hcorner, htotal]
  cases route with
  | small h hpre _ hsuf =>
    simp only [Pieces.rowScore, hpre, hsuf, scoreSum_nil, add_zero] at hrow
    exfalso
    linarith only [hrow, h, hA, hW]
  | front s q hpre hsuf hbefore _ hshort hdom hne =>
    simp only [Pieces.rowScore, hpre, hsuf, scoreSum_append, scoreSum_cons, scoreSum_nil,
      add_zero] at hrow
    rcases hshort with hsmall | hsmall
    · refine .frontLow q (by simp [hpre]) ?_ hsmall
      linarith only [hrow, hbefore]
    · have hq : 2 * A / 3 - W ≤ charge q := by linarith only [hrow, hsmall]
      have hqpos : 0 ≤ charge q := by linarith only [hq, hA, hW]
      have hlen : s.length = 1 := by
        have hlenpos := List.length_pos_iff_ne_nil.mpr hne
        by_contra hnot
        have htwo : (2 : ℝ) ≤ s.length := by
          exact_mod_cast (show 2 ≤ s.length by omega)
        have htwoq := (mul_le_mul_of_nonneg_right htwo hqpos).trans (length_score_le hdom)
        linarith only [hrow, hsmall, htwoq, hA, hW]
      obtain ⟨p, rfl⟩ := eq_singleton_of_length hlen
      have hqp := hdom p (by simp)
      have hp : charge p ≤ 2 * A / 3 := by simpa using hsmall
      exact .frontHigh p q hpre hsuf (hq.trans hqp) hp hq (hqp.trans hp)
  | ends q _ _ _ _ _ hsize _ _ hlarge _ _ hdom hcombined =>
    have hpre : scoreSum charge v.pre ≤ 2 * A / 3 + W := by
      linarith only [hcorner, hcombined]
    rcases hsize with hlen | hlen
    · obtain ⟨p, hs⟩ := eq_singleton_of_length hlen
      exact .endsHigh p hs (by simpa [hs] using hlarge.2) (by simpa [hs] using hpre)
    · obtain ⟨p, r, hs⟩ := List.length_eq_two.mp hlen
      have hp := hlarge.1.trans_le (hdom p (by simp [hs]))
      have hr := hlarge.1.trans_le (hdom r (by simp [hs]))
      have hpr : charge p + charge r ≤ 2 * A / 3 + W := by simpa [hs] using hpre
      exact .endsLow p r hs hp (by linarith only [hpr, hr]) hr (by linarith only [hpr, hp])

/-- Physical factors in the corner bands. Rounding the scores upward by
at most one mesh unit widens only the lower endpoints. -/
inductive PhysicalCorner (physical : ι → ℝ) (A W δ : ℝ) {xs : List ι} (v : Pieces xs) : Prop
  | frontLow (q : ι) (mem : q ∈ v.pre)
      (lo : A / 3 - W - δ ≤ physical q) (hi : physical q ≤ A / 3)
  | frontHigh (p q : ι) (pre : v.pre = [p, q]) (suf : v.suf = [])
      (lo₁ : 2 * A / 3 - W - δ ≤ physical p) (hi₁ : physical p ≤ 2 * A / 3)
      (lo₂ : 2 * A / 3 - W - δ ≤ physical q) (hi₂ : physical q ≤ 2 * A / 3)
  | endsHigh (p : ι) (pre : v.pre = [p])
      (lo : 2 * A / 3 - δ < physical p) (hi : physical p ≤ 2 * A / 3 + W)
  | endsLow (p q : ι) (pre : v.pre = [p, q])
      (lo₁ : A / 3 - δ < physical p) (hi₁ : physical p ≤ A / 3 + W)
      (lo₂ : A / 3 - δ < physical q) (hi₂ : physical q ≤ A / 3 + W)

theorem NearCorner.physical {charge physical : ι → ℝ} {A W δ : ℝ} {xs : List ι} {v : Pieces xs}
    (corner : NearCorner charge A W v)
    (rounding : ∀ p ∈ v.pre, physical p ≤ charge p ∧ charge p ≤ physical p + δ) :
    PhysicalCorner physical A W δ v := by
  cases corner with
  | frontLow q hq lo hi =>
    have h := rounding q hq
    exact .frontLow q hq (by linarith only [lo, h.2]) (h.1.trans hi)
  | frontHigh p q pre suf lo₁ hi₁ lo₂ hi₂ =>
    have hp := rounding p (by simp [pre])
    have hq := rounding q (by simp [pre])
    exact .frontHigh p q pre suf (by linarith only [lo₁, hp.2]) (hp.1.trans hi₁)
      (by linarith only [lo₂, hq.2]) (hq.1.trans hi₂)
  | endsHigh p pre lo hi =>
    have h := rounding p (by simp [pre])
    exact .endsHigh p pre (by linarith only [lo, h.2]) (h.1.trans hi)
  | endsLow p q pre lo₁ hi₁ lo₂ hi₂ =>
    have hp := rounding p (by simp [pre])
    have hq := rounding q (by simp [pre])
    exact .endsLow p q pre (by linarith only [lo₁, hp.2]) (hp.1.trans hi₁)
      (by linarith only [lo₂, hq.2]) (hq.1.trans hi₂)

/-- One-unit rounding of integer scores supplies the physical bands, for
example with `physical p = log (p : ℝ)`. -/
theorem NearCorner.physical_scaledInt
    {charge : ι → ℤ} {physical : ι → ℝ} {A W δ : ℝ} {xs : List ι} {v : Pieces xs}
    (corner : NearCorner (scaledIntCharge δ charge) A W v) (hδ : 0 < δ)
    (rounding : ∀ p ∈ v.pre, physical p / δ ≤ (charge p : ℝ) ∧
      (charge p : ℝ) ≤ physical p / δ + 1) :
    PhysicalCorner physical A W δ v := by
  apply corner.physical
  intro p hp
  obtain ⟨lo, hi⟩ := rounding p hp
  have hlo := mul_le_mul_of_nonneg_left lo hδ.le
  have hhi := mul_le_mul_of_nonneg_left hi hδ.le
  have hcancel : δ * (physical p / δ) = physical p := by
    rw [mul_comm, div_mul_cancel₀ _ hδ.ne']
  rw [hcancel] at hlo
  rw [mul_add, hcancel, mul_one] at hhi
  exact ⟨hlo, hhi⟩

end OppermannP2.ScoreSieveScoreGeometry
