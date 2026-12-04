import OppermannP2.DyadicBand
import OppermannP2.SieveSquareLoss

/-! The Legendre double-mark argument for a window inside either open half.
The square-loss term uses the width of that window. -/

namespace OppermannP2.SievePointwise

noncomputable def score (p : ℕ) : ℝ := 4 * Real.logb 2 (p : ℝ)

/-- Integer power comparisons are exact enclosures of the logarithmic score. -/
theorem score_le_iff_pow_le {m v : ℕ} (hm : 0 < m) :
    score m ≤ v ↔ m^4 ≤ 2^v := by
  unfold score
  rw [← show Real.logb 2 ((m:ℝ)^4) = 4 * Real.logb 2 (m:ℝ) by norm_num [Real.logb_pow],
    Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
  norm_cast

theorem score_lt_iff_pow_lt {m v : ℕ} (hm : 0 < m) :
    score m < v ↔ m^4 < 2^v := by
  unfold score
  rw [← show Real.logb 2 ((m:ℝ)^4) = 4 * Real.logb 2 (m:ℝ) by norm_num [Real.logb_pow],
    Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), Real.rpow_natCast]
  norm_cast

/-- Above the score of 2, a prime cannot equal a quarter-height boundary.
This turns a rounded upper score into the strict cofactor cutoff required
by the refund attribution. -/
theorem prime_lt_of_score_le {p v : ℕ} (hp : p.Prime) (hv : 4 < v)
    (upper : score p ≤ v) : (p:ℝ) < (2:ℝ)^((v:ℝ)/4) := by
  have hlt : p^4 < 2^v := by
    refine lt_of_le_of_ne ((score_le_iff_pow_le hp.pos).mp upper) ?_
    intro eq
    have hdiv : p ∣ 2^v := eq ▸ dvd_pow_self p (by decide : 4 ≠ 0)
    have ht := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (lt_irrefl _)
      (eq ▸ (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hv : (2:ℕ)^4 < 2^v))
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  refine (Real.logb_lt_iff_lt_rpow (by norm_num) hp').mp ?_
  have h := (score_lt_iff_pow_lt hp.pos).mpr hlt
  unfold score at h
  linarith only [h]

/-- Each larger prime can receive one credit, paired with the least prime.
A selected pair uses an upper bound on the sum of the two true scores. -/
noncomputable def credit (J Y cap : ℝ) (selected : Bool) : ℝ :=
  if selected then max 0 (J - Y - cap) else 0

noncomputable def netCharge (J Y sq cap : ℝ) (selected : Bool) : ℝ :=
  max 0 (Y - sq) - credit J Y cap selected

private theorem credit_le {J Y sp sq cap : ℝ} {selected : Bool}
    (hcap : selected = true → sp + sq ≤ cap) :
    credit J Y cap selected ≤ max 0 (J - Y - sp - sq) := by
  cases selected with
  | false => exact le_max_left _ _
  | true =>
    simp only [credit, ite_true]
    exact max_le_max_left _ (by linarith [hcap rfl])

private theorem charge_nonneg {J Y sp sq cap : ℝ} {selected : Bool}
    (hrough : J - 2 * Y ≤ sp) (hcap : selected = true → sp + sq ≤ cap) :
    0 ≤ netCharge J Y sq cap selected := by
  apply sub_nonneg.mpr
  apply (credit_le hcap).trans
  apply max_le_max_left
  linarith

private theorem charge_of_far {J Y sp sq cap : ℝ} {selected : Bool}
    (hfar : J - Y ≤ sp + sq) (hcap : selected = true → sp + sq ≤ cap) :
    Y - sq ≤ netCharge J Y sq cap selected := by
  have h := credit_le (J := J) (Y := Y) hcap
  rw [max_eq_left (by linarith)] at h
  unfold netCharge
  linarith [le_max_right 0 (Y - sq)]

/-- Both branches are proved simultaneously. In the close-pair branch the
first two charges pay the entire numerator. In the other branch the first
three charges suffice. Additional primes pay nonnegative charges. -/
theorem three_charges {J Y x y z cy cz : ℝ} {byPair bzPair : Bool}
    (hrough : J - 2*Y ≤ x) (hyz : y ≤ z) (htotal : x + y + z ≤ J)
    (hcy : byPair = true → x + y ≤ cy) (hcz : bzPair = true → x + z ≤ cz) :
    3*Y - J ≤ max 0 (Y-x) + netCharge J Y y cy byPair + netCharge J Y z cz bzPair := by
  by_cases hfar : J - Y ≤ x + y
  · linarith [le_max_right 0 (Y-x), charge_of_far hfar hcy,
      charge_of_far (show J-Y ≤ x+z by linarith) hcz]
  · have hc := credit_le (J := J) (Y := Y) hcy
    rw [max_eq_right (by linarith)] at hc
    have hz := charge_nonneg (sq := z) hrough hcz
    unfold netCharge at hz ⊢
    linarith [le_max_right 0 (Y-x), le_max_right 0 (Y-y)]

/-- Signed weight numerator for an integer, charging its distinct prime
factors. The slot `p` of `selected p q` is always the least prime factor. -/
noncomputable def weight (J Y : ℝ) (cap : ℕ → ℕ → ℝ)
    (selected : ℕ → ℕ → Bool) (m : ℕ) : ℝ :=
  match m.primeFactorsList.dedup with
  | [] => 3 * Y - J
  | p :: ps => 3 * Y - J - max 0 (Y - score p) -
      (ps.map fun q => netCharge J Y (score q) (cap p q) (selected p q)).sum

private theorem sum_scores_prod (l : List ℕ) (h : ∀ p ∈ l, 0 < p) :
    (l.map score).sum = score l.prod := by
  induction l with
  | nil => simp [score]
  | cons a rest ih =>
    have ha := h a (by simp)
    have hr : ∀ p ∈ rest, 0 < p := fun p hp => h p (by simp [hp])
    have hprod : rest.prod ≠ 0 := by
      intro hzero
      have hz : 0 ∈ rest := List.prod_eq_zero_iff.mp hzero
      exact (lt_irrefl _) (hr 0 hz)
    simp only [List.map_cons, List.sum_cons, List.prod_cons, ih hr, score, Nat.cast_mul]
    rw [Real.logb_mul (by exact_mod_cast ha.ne') (by exact_mod_cast hprod)]
    ring

private theorem sum_map_nonneg {l : List ℕ} {f : ℕ → ℝ} (hf : ∀ p ∈ l, 0 ≤ f p) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    exact add_nonneg (hf p (by simp)) (ih (fun q hq => hf q (by simp [hq])))

/-- A squarefree rough integer with at least three prime factors cannot
contribute positive weight, for any choice of the admissible credits. The
total score is the logarithm of the actual integer. -/
theorem squarefree_weight_nonpos {m : ℕ} {J Y : ℝ} {cap : ℕ → ℕ → ℝ}
    {selected : ℕ → ℕ → Bool} (hsq : Squarefree m)
    (hthree : 3 ≤ m.primeFactorsList.length) (htotal : score m ≤ J)
    (hrough : ∀ p ∈ m.primeFactorsList, J - 2*Y ≤ score p)
    (hcap : ∀ p q, selected p q = true → score p + score q ≤ cap p q) :
    weight J Y cap selected m ≤ 0 := by
  have hsum : (m.primeFactorsList.map score).sum = score m := by
    rw [sum_scores_prod _ (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).pos),
      Nat.prod_primeFactorsList hsq.ne_zero]
  have hsort := (Nat.primeFactorsList_sorted m).pairwise
  have hprime : ∀ p ∈ m.primeFactorsList, Nat.Prime p :=
    fun _ hp => Nat.prime_of_mem_primeFactorsList hp
  unfold weight
  rw [hsq.nodup_primeFactorsList.dedup]
  cases he : m.primeFactorsList with
  | nil => simp [he] at hthree
  | cons p l =>
    cases l with
    | nil => simp [he] at hthree
    | cons q l =>
      cases l with
      | nil => simp [he] at hthree
      | cons r rest =>
        rw [he] at hsum hrough hsort hprime
        have hq : Nat.Prime q := hprime q (by simp)
        have hqr : q ≤ r := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 r (by simp)
        have hscoreQR : score q ≤ score r := by
          unfold score
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hq.pos)
            (by exact_mod_cast hqr)
        have hrest : 0 ≤ (rest.map score).sum := by
          apply sum_map_nonneg
          intro a ha
          have ha' := hprime a (by simp [ha])
          exact mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) (by exact_mod_cast ha'.one_le))
        simp only [List.map_cons, List.sum_cons] at hsum ⊢
        have hx := hrough p (by simp)
        have hfirst := three_charges (cy := cap p q) (cz := cap p r) hx hscoreQR
          (show score p + score q + score r ≤ J by linarith) (hcap p q) (hcap p r)
        have hremaining : 0 ≤ (rest.map fun t => netCharge J Y (score t)
            (cap p t) (selected p t)).sum := by
          apply sum_map_nonneg
          exact fun t _ => charge_nonneg hx (hcap p t)
        linarith

/-- The square-factor subtraction can charge each integer at most the initial
weight numerator. This bound also applies to nonsquarefree integers. -/
theorem weight_le_initial {m : ℕ} {J Y : ℝ} {cap : ℕ → ℕ → ℝ}
    {selected : ℕ → ℕ → Bool} (hrough : ∀ p ∈ m.primeFactorsList, J - 2*Y ≤ score p)
    (hcap : ∀ p q, selected p q = true → score p + score q ≤ cap p q) :
    weight J Y cap selected m ≤ 3 * Y - J := by
  unfold weight
  cases he : m.primeFactorsList.dedup with
  | nil => exact le_rfl
  | cons p ps =>
    have hmem : p ∈ m.primeFactorsList.dedup := he ▸ List.mem_cons_self
    have hr := hrough p (List.mem_dedup.mp hmem)
    have hrest : 0 ≤ (ps.map fun q =>
        netCharge J Y (score q) (cap p q) (selected p q)).sum :=
      sum_map_nonneg fun q _ => charge_nonneg hr (hcap p q)
    linarith [le_max_left 0 (Y-score p)]

/-- The rough-cofactor test in a contributing pair forces the smaller marked
prime to be the least prime and to appear exactly once. -/
theorem pair_forces_least {m p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hlt : p < q) (hd : p * q ∣ m)
    (hcofactor : ∀ r, Nat.Prime r → r ∣ m / (p*q) → p < r) :
    m.minFac = p ∧ ¬ p^2 ∣ m := by
  let k := m / (p*q)
  have he : (p*q)*k = m := Nat.mul_div_cancel' hd
  have hpd : p ∣ m := (dvd_mul_right p q).trans hd
  have hne : m ≠ 1 := fun hm => hp.not_dvd_one (hm ▸ hpd)
  have hr := Nat.minFac_prime hne
  have hrdvd : m.minFac ∣ p*(q*k) := by
    rw [← mul_assoc, he]
    exact Nat.minFac_dvd m
  have hmle := Nat.minFac_le_of_dvd hp.two_le hpd
  constructor
  · rcases hr.dvd_mul.mp hrdvd with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hr hp).mp h
    · rcases hr.dvd_mul.mp h with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hr hq).mp h
        omega
      · have := hcofactor _ hr h
        omega
  · intro hs
    have hpk : p ∣ q*k := (Nat.mul_dvd_mul_iff_left hp.pos).mp <| by
      rw [← mul_assoc, he, ← pow_two]
      exact hs
    rcases hp.dvd_mul.mp hpk with h | h
    · exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
    · exact lt_irrefl p (hcofactor _ hp h)

noncomputable def debit (Y : ℝ) (m : ℕ) : ℝ :=
  (m.primeFactorsList.dedup.map fun p => max 0 (Y - score p)).sum

noncomputable def refund (J Y : ℝ) (m : ℕ) : ℝ :=
  match m.primeFactorsList.dedup with
  | [] => 0
  | p :: qs => (qs.map fun q => max 0 (J - Y - (score p + score q))).sum

private theorem charge_difference (J Y : ℝ) (p : ℕ) (qs : List ℕ) :
    (qs.map (fun q => netCharge J Y (score q) (score p + score q) true)).sum =
    (qs.map (fun q => max 0 (Y - score q))).sum -
    (qs.map (fun q => max 0 (J - Y - (score p + score q)))).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih => simp only [List.map_cons, List.sum_cons, ih]; unfold netCharge credit; simp; ring

/-- Subset refunds (in either grid, with either cutoff on the cofactor) can
all be bounded by the same upper envelope on each actual integer. -/
theorem maximal_weight (J Y : ℝ) (m : ℕ) :
    weight J Y (fun p q => score p + score q) (fun _ _ => true) m =
      3 * Y - J - debit Y m + refund J Y m := by
  unfold weight debit refund
  cases m.primeFactorsList.dedup with
  | nil => simp
  | cons p qs => simp only [List.map_cons, List.sum_cons, charge_difference]; ring

/-- A proof that a rounded box credit belongs under the common upper
envelope, including when the box is left unused. -/
theorem selected_credit_le (J Y : ℝ) (p q : ℕ) (cap : ℝ) (useBox : Bool)
    (hcap : useBox = true → score p + score q ≤ cap) :
    credit J Y cap useBox ≤ max 0 (J - Y - (score p + score q)) := by
  simpa only [sub_add_eq_sub_sub] using credit_le (J := J) (Y := Y) hcap

/-- The list in the maximal refund contains each prime divisor other than
the smallest one exactly once. -/
theorem refund_eq_prime_sum {m : ℕ} (hm : 1 < m) (J Y : ℝ) :
    refund J Y m = ∑ q ∈ m.primeFactors.erase m.minFac,
      max 0 (J - Y - (score m.minFac + score q)) := by
  have hmem : m.minFac ∈ m.primeFactorsList.dedup := List.mem_dedup.mpr
    ((Nat.mem_primeFactorsList (by omega)).mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _⟩)
  have hs := (Nat.primeFactorsList_sorted m).pairwise.sublist (List.dedup_sublist _)
  have hnd := List.nodup_dedup m.primeFactorsList
  unfold refund
  cases he : m.primeFactorsList.dedup with
  | nil => simp [he] at hmem
  | cons p qs =>
    rw [he] at hs hnd hmem
    have hp : p ∈ m.primeFactorsList := List.mem_dedup.mp (he ▸ List.mem_cons_self)
    have hlow := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
      (Nat.dvd_of_mem_primeFactorsList hp)
    have heq : p = m.minFac := by
      apply le_antisymm _ hlow
      rcases List.mem_cons.mp hmem with h | h
      · exact h.ge
      · exact (List.pairwise_cons.mp hs).1 _ h
    subst p
    have hset : m.primeFactors.erase m.minFac = qs.toFinset := by
      ext q
      have hiff : q ∈ m.primeFactors ↔ q ∈ m.primeFactorsList.dedup :=
        Nat.mem_primeFactors_iff_mem_primeFactorsList.trans List.mem_dedup.symm
      simp only [Finset.mem_erase, hiff, he, List.mem_cons, List.mem_toFinset]
      have hnot := (List.nodup_cons.mp hnd).1
      aesop
    rw [hset, List.sum_toFinset _ (List.nodup_cons.mp hnd).2]

/-- Each distinct larger prime may receive a credit using any smaller
eligible prime and any enclosure of the two scores. The cofactor test alone
makes all these credits fit under the maximal refund, even for repeated
factors in the integer. -/
theorem eligible_refunds_le {m : ℕ} (hm : 1 < m) (J Y : ℝ) (qs : Finset ℕ)
    (first : ℕ → ℕ) (cap : ℕ → ℝ)
    (eligible : ∀ q ∈ qs, (first q).Prime ∧ q.Prime ∧ first q < q ∧ first q * q ∣ m ∧
      (∀ r, r.Prime → r ∣ m / (first q * q) → first q < r) ∧ score (first q) + score q ≤ cap q) :
    (∑ q ∈ qs, max 0 (J - Y - cap q)) ≤ refund J Y m := by
  rw [refund_eq_prime_sum hm]
  have least (q) (hq : q ∈ qs) : m.minFac = first q := by
    obtain ⟨hp, hq', hlt, hd, hc, _⟩ := eligible q hq
    exact (pair_forces_least hp hq' hlt hd hc).1
  have hsubset : qs ⊆ m.primeFactors.erase m.minFac := by
    intro q hq
    obtain ⟨_, hq', hlt, hd, _⟩ := eligible q hq
    rw [Finset.mem_erase, least q hq]
    exact ⟨hlt.ne', hq'.mem_primeFactors ((dvd_mul_left q (first q)).trans hd) (by omega)⟩
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (fun q _ _ => le_max_left (0:ℝ) (J-Y-(score m.minFac+score q))))
  apply Finset.sum_le_sum
  intro q hq
  rw [least q hq]
  exact max_le_max_left _ (by linarith [(eligible q hq).2.2.2.2.2])

/-- Within each common dyadic box the code keeps its fine-grid lower bound
and adds the positive excess of a coarse lower bound. -/
theorem merge_box_refunds {ι : Type*} (boxes : Finset ι)
    (fine coarse actual : ι → ℝ)
    (hf : ∀ i ∈ boxes, fine i ≤ actual i)
    (hc : ∀ i ∈ boxes, coarse i ≤ actual i) :
    (∑ i ∈ boxes, fine i) + ∑ i ∈ boxes, max 0 (coarse i - fine i)
      ≤ ∑ i ∈ boxes, actual i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi => by
    rcases le_total (coarse i) (fine i) with h | h
    · simpa [max_eq_left (sub_nonpos.mpr h)] using hf i hi
    · simpa [max_eq_right (sub_nonneg.mpr h)] using hc i hi

/-- For an integer greater than one, squarefreeness converts a factor count
of at most two to a prime or the product of two distinct primes. -/
theorem squarefree_isP2_of_length {m : ℕ} (hm : 1 < m)
    (hsq : Squarefree m) (hlen : m.primeFactorsList.length ≤ 2) : IsP2 m := by
  have hprod := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
  have hp (p) (hp : p ∈ m.primeFactorsList) := Nat.prime_of_mem_primeFactorsList hp
  have hnd := hsq.nodup_primeFactorsList
  generalize m.primeFactorsList = l at hlen hprod hp hnd
  cases l with
  | nil =>
    simp at hprod
    omega
  | cons p l =>
    cases l with
    | nil => exact .inl (by simpa [← hprod] using hp p (by simp))
    | cons q l =>
      cases l with
      | nil =>
        refine .inr ⟨p, q, hp p (by simp), hp q (by simp), ?_, by simpa using hprod.symm⟩
        intro h
        exact (List.nodup_cons.mp hnd).1 (by simp [h])
      | cons r l => simp at hlen

/-- Positive weighted mass beyond the square-factor loss yields a witness
in the given short window. -/
theorem witness_of_weight_sum {n a H : ℕ} (hn : 1 ≤ n) (s : Finset ℕ)
    {z J Y : ℝ} (hz : 1 < z) (hcompat : J - 2*Y ≤ 4 * Real.logb 2 z)
    (hlambda : 0 ≤ 3*Y - J) (hheight : score (n^2+2*n) ≤ J)
    (window : ℕ → ℝ) (cap : ℕ → ℕ → ℝ) (selected : ℕ → ℕ → Bool)
    (hwindow : ∀ m ∈ s, 0 ≤ window m ∧ window m ≤ 1)
    (inside : ∀ m ∈ s, n^2 < m ∧ m < (n+1)^2)
    (short : ∀ m ∈ s, a < m ∧ m ≤ a+H)
    (hrough : ∀ m ∈ s, ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p)
    (hcap : ∀ p q, selected p q = true → score p + score q ≤ cap p q)
    (hpositive : (3*Y-J) * (H / (z-1) + 2 * ((n^2+2*n : ℕ) : ℝ)^(1/3 : ℝ))
      < ∑ m ∈ s, window m * weight J Y cap selected m) :
    ∃ m ∈ s, IsP2 m := by
  classical
  let bad := s.filter (fun m => ¬Squarefree m)
  let err := fun m : ℕ => if ¬Squarefree m then 3*Y-J else 0
  have hbound := SieveSquareLoss.rough_nonsquarefree_card hz bad
    (fun m h => inside m (Finset.mem_filter.mp h).1)
    (fun m h => short m (Finset.mem_filter.mp h).1)
    (fun m h => hrough m (Finset.mem_filter.mp h).1)
    (fun _ h => (Finset.mem_filter.mp h).2)
  have herr : (∑ m ∈ s, err m) = (3*Y-J) * bad.card := by
    dsimp [err, bad]
    rw [← Finset.sum_filter]
    simp [mul_comm, sub_mul]
  by_contra he
  have hsum : ∑ m ∈ s, window m * weight J Y cap selected m ≤ ∑ m ∈ s, err m := by
    apply Finset.sum_le_sum
    intro m hm
    have hm1 : 1 < m := (Nat.one_le_pow 2 n hn).trans_lt (inside m hm).1
    have hx : m ≤ n^2+2*n := by nlinarith [(inside m hm).2]
    have hscore : score m ≤ J := by
      apply le_trans _ hheight
      unfold score
      exact mul_le_mul_of_nonneg_left
        (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (show 0 < m by omega))
          (by exact_mod_cast hx)) (by norm_num)
    have hrs : ∀ p ∈ m.primeFactorsList, J-2*Y ≤ score p := by
      intro p hp
      have hmem := (Nat.mem_primeFactorsList (by omega)).mp hp
      apply hcompat.trans
      exact mul_le_mul_of_nonneg_left
        (Real.logb_le_logb_of_le (by norm_num) (by linarith) (hrough m hm p hmem.1 hmem.2))
        (by norm_num)
    by_cases hsq : Squarefree m
    · have hlen : 3 ≤ m.primeFactorsList.length := by
        by_contra! h
        exact he ⟨m, hm, squarefree_isP2_of_length hm1 hsq (by omega)⟩
      simpa [err, hsq] using mul_nonpos_of_nonneg_of_nonpos (hwindow m hm).1
        (squarefree_weight_nonpos hsq hlen hscore hrs hcap)
    · simp only [err, ite_eq_left hsq]
      calc
        _ ≤ window m * (3*Y-J) := mul_le_mul_of_nonneg_left
          (weight_le_initial hrs hcap) (hwindow m hm).1
        _ ≤ 1 * (3*Y-J) := mul_le_mul_of_nonneg_right (hwindow m hm).2 hlambda
        _ = _ := one_mul _
  rw [herr] at hsum
  exact (not_lt_of_ge (hsum.trans (mul_le_mul_of_nonneg_left hbound hlambda))) hpositive

/-- Precisely the two floors in the nonnegative product `best*lambda/unit`
can be discarded in the safe direction. The other terms are signed integers. -/
theorem fixed_point_margin {Q B L : ℕ} {M F D : ℤ} (hQ : 0 < Q) {y g : ℝ}
    (hy : 0 < y) (hL : L*y ≤ Q*g)
    (hm : (0:ℤ) < ((B * L / Q : ℕ) : ℤ) - M - D + F) :
    (0:ℝ) < B*g - M*y - D*y + F*y := by
  have hfloor : ((B*L/Q : ℕ) : ℝ) * Q ≤ (B:ℝ)*L := by
    exact_mod_cast Nat.div_mul_le_self (B*L) Q
  have hprod : ((B*L/Q : ℕ) : ℝ) * y ≤ (B:ℝ) * g := by
    apply le_of_mul_le_mul_left (a := (Q:ℝ)) _ (by exact_mod_cast hQ)
    calc
      (Q:ℝ) * (((B*L/Q : ℕ) : ℝ) * y) = (((B*L/Q : ℕ) : ℝ)*Q)*y := by ring
      _ ≤ ((B:ℝ)*L)*y := mul_le_mul_of_nonneg_right hfloor hy.le
      _ = (B:ℝ)*(L*y) := by ring
      _ ≤ (B:ℝ)*(Q*g) := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)
      _ = (Q:ℝ)*((B:ℝ)*g) := by ring
  have hm' : (0:ℝ) < ((B*L/Q : ℕ) : ℝ) - M - D + F := by
    have h : (0:ℝ) < (((((B*L/Q:ℕ):ℤ) - M - D + F):ℤ):ℝ) := Int.cast_pos.mpr hm
    simpa only [Int.cast_add, Int.cast_sub, Int.cast_natCast] using h
  linarith only [mul_pos hm' hy, hprod]

/-- This conclusion becomes available once the individual C++ estimators are
related to the three actual sums below. `scale = n * V(z)` in the manuscript.
`B, M, F, D` are respectively `best, marked, refund, squares` in units Q;
`L` bounds Q times the normalized initial weight. -/
theorem witness_of_components {n a H : ℕ} (hn : 1 ≤ n)
    (s : Finset ℕ) (w : ℕ → ℝ) {z J Y scale : ℝ}
    (hz : 1 < z) (hy : 0 < Y) (hs : 0 < scale)
    (compat : J - 2*Y ≤ 4*Real.logb 2 z) (hg : 0 ≤ 3*Y-J)
    (height : score (n^2+2*n) ≤ J)
    (hw : ∀ m ∈ s, 0 ≤ w m ∧ w m ≤ 1)
    (inside : ∀ m ∈ s, n^2 < m ∧ m < (n+1)^2)
    (short : ∀ m ∈ s, a < m ∧ m ≤ a+H)
    (rough : ∀ m ∈ s, ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p)
    {Q B L : ℕ} {M F D : ℤ} (hQ : 0 < Q)
    (hL : (L:ℝ)*Y ≤ (Q:ℝ)*(3*Y-J))
    (base : (B:ℝ)*scale ≤ (Q:ℝ) * ∑ m ∈ s, w m)
    (marks : (Q:ℝ)*(∑ m ∈ s, w m * debit Y m) ≤ (M:ℝ)*Y*scale)
    (pairs : (F:ℝ)*Y*scale ≤ (Q:ℝ)*(∑ m ∈ s, w m * refund J Y m))
    (squares : (Q:ℝ)*(3*Y-J)*(H/(z-1)+2*((n^2+2*n : ℕ):ℝ)^(1/3:ℝ))
      ≤ (D:ℝ)*Y*scale)
    (margin : (0:ℤ) < ((B*L/Q:ℕ):ℤ) - M - D + F) : ∃ m ∈ s, IsP2 m := by
  apply witness_of_weight_sum hn s hz compat hg height w
    (fun p q => score p + score q) (fun _ _ => true) hw inside short rough
    (fun _ _ _ => le_rfl)
  have ew (m : ℕ) : w m * weight J Y (fun p q => score p + score q) (fun _ _ => true) m =
      w m * (3 * Y - J) - w m * debit Y m + w m * refund J Y m := by
    rw [maximal_weight]
    ring
  simp_rw [ew]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  apply lt_of_mul_lt_mul_left (a := (Q:ℝ)) _ (Nat.cast_nonneg _)
  have pos := fixed_point_margin hQ hy hL margin
  linarith only [mul_pos pos hs, mul_le_mul_of_nonneg_right base hg,
    marks, pairs, squares]

/-- The rough integers in the actual positive support of the half tent. -/
noncomputable def halfSupport (n a : ℕ) (z : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Ioo a (a + 2 * halfRadius n)).filter
    (fun m => ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p)

theorem mem_halfSupport {n a m : ℕ} {z : ℝ} :
    m ∈ halfSupport n a z ↔
      (a < m ∧ m < a + 2 * halfRadius n) ∧ (∀ p : ℕ, p.Prime → p ∣ m → z ≤ p) := by
  classical
  simp [halfSupport]

/-- The D9 lower-bound components for one concrete half tent on its open support. -/
structure HalfComponents (n a : ℕ) (z J Y scale : ℝ) where
  Q : ℕ
  B : ℕ
  L : ℕ
  M : ℤ
  F : ℤ
  D : ℤ
  q_pos : 0 < Q
  scale_pos : 0 < scale
  initial : (L:ℝ) * Y ≤ (Q:ℝ) * (3*Y-J)
  base : (B:ℝ) * scale ≤ (Q:ℝ) * ∑ m ∈ halfSupport n a z, halfTent n a m
  marks : (Q:ℝ) * (∑ m ∈ halfSupport n a z, halfTent n a m * debit Y m) ≤ (M:ℝ)*Y*scale
  pairs : (F:ℝ)*Y*scale ≤ (Q:ℝ) * (∑ m ∈ halfSupport n a z, halfTent n a m * refund J Y m)
  squares : (Q:ℝ) * (3*Y-J) * (((2 * halfRadius n : ℕ):ℝ)/(z-1) +
    2*((n^2+2*n : ℕ):ℝ)^(1/3:ℝ)) ≤ (D:ℝ)*Y*scale
  margin : (0:ℤ) < ((B*L/Q:ℕ):ℤ) - M - D + F

theorem HalfComponents.witness {n a : ℕ} {z J Y scale : ℝ}
    (c : HalfComponents n a z J Y scale) (hn : 2 ≤ n)
    (hz : 1 < z) (hy : 0 < Y) (compat : J - 2*Y ≤ 4*Real.logb 2 z)
    (initial_nonneg : 0 ≤ 3*Y-J) (height : score (n^2+2*n) ≤ J)
    (inside : ∀ m, 0 < halfTent n a m → n^2 < m ∧ m < (n+1)^2) :
    ∃ m ∈ halfSupport n a z, IsP2 m := by
  refine witness_of_components (a := a) (H := 2 * halfRadius n)
    (by omega : 1 ≤ n) (halfSupport n a z) (halfTent n a)
    hz hy c.scale_pos compat initial_nonneg height ?_ ?_ ?_ ?_
    c.q_pos c.initial c.base c.marks c.pairs c.squares c.margin
  · intro m _
    unfold halfTent
    exact ⟨le_max_left _ _, max_le (by norm_num) (sub_le_self _ (by positivity))⟩
  · intro m hm
    exact inside m ((halfTent_pos_iff hn).mpr (mem_halfSupport.mp hm).1)
  · intro m hm
    exact ⟨(mem_halfSupport.mp hm).1.1, (mem_halfSupport.mp hm).1.2.le⟩
  · exact fun m hm => (mem_halfSupport.mp hm).2

/-- Two sets of checked D9 input bounds give witnesses in the requested
open half-intervals, including at odd radii. -/
theorem holdsAt_of_halfComponents {n : ℕ} {z J Y scale : ℝ}
    (hn : 2 ≤ n) (hz : 1 < z) (hy : 0 < Y)
    (compat : J - 2*Y ≤ 4*Real.logb 2 z) (initial_nonneg : 0 ≤ 3*Y-J)
    (height : score (n^2+2*n) ≤ J)
    (lower : HalfComponents n (n^2) z J Y scale)
    (upper : HalfComponents n (n*(n+1)) z J Y scale) : HoldsAt n := by
  obtain ⟨m, hm, hp⟩ := lower.witness hn hz hy compat initial_nonneg height (fun _ h => by
    obtain ⟨lo, hi⟩ := lower_halfTent_support hn h
    exact ⟨lo, hi.trans (nested_endpoints n).2⟩)
  obtain ⟨k, hk, hq⟩ := upper.witness hn hz hy compat initial_nonneg height (fun _ h => by
    obtain ⟨lo, hi⟩ := upper_halfTent_support hn h
    exact ⟨(nested_endpoints n).1.trans_lt lo, hi⟩)
  have lo := lower_halfTent_support hn ((halfTent_pos_iff hn).mpr (mem_halfSupport.mp hm).1)
  have hi := upper_halfTent_support hn ((halfTent_pos_iff hn).mpr (mem_halfSupport.mp hk).1)
  exact ⟨⟨m, lo.1, lo.2, hp⟩, ⟨k, hi.1, hi.2, hq⟩⟩

/-- The exact integer ceiling used for the square correction in the
quarter-height replay. -/
def dyadicSquareDebit (a Z Q : ℕ) : ℕ :=
  let near := 2 ^ (Z / 4) - 1
  let far := 2 ^ (a / 24)
  (31 * Z * Q * (far + 2 * near)) ⌈/⌉ (50 * near * far)

/-- Convert the Mertens volume inequality to the normalization used by
the half-tent discrepancy bounds. -/
theorem halfTent_normalization {n Z : ℕ} {V : ℝ}
    (hn : 1999 ≤ n) (hV : 0 ≤ V)
    (volume : (14/25:ℝ) ≤ V * Real.log ((2:ℝ)^((Z:ℝ)/4))) :
    Real.sqrt ((n^2+2*n : ℕ):ℝ) ≤ (31:ℝ)/50 * Z * (halfRadius n * V) := by
  have hsq : Real.sqrt ((n^2+2*n:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ) := by
    have h : n^2+2*n ≤ (n+1)^2 := by nlinarith
    have hr : ((n^2+2*n:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ)^2 := by exact_mod_cast h
    rw [← Real.sqrt_sq (Nat.cast_nonneg (n+1))]
    exact Real.sqrt_le_sqrt hr
  have hR : (999:ℝ)*((n+1:ℕ):ℝ) ≤ 2000 * (halfRadius n : ℝ) := by
    exact_mod_cast halfRadius_lower hn
  have hvol : (14/25:ℝ) ≤ V * ((Z:ℝ)/4 * 0.6931471808) := by
    rw [Real.log_rpow (by norm_num : (0:ℝ) < 2)] at volume
    exact volume.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by positivity)) hV)
  have hcoeff : (2000/999:ℝ) ≤ (31:ℝ)/50 * Z * V := by
    linarith only [hvol]
  have combined := mul_le_mul_of_nonneg_right hcoeff
    (Nat.cast_nonneg (α := ℝ) (halfRadius n))
  have hs : Real.sqrt ((n^2+2*n:ℕ):ℝ) ≤ (2000/999:ℝ)*halfRadius n := by
    linarith only [hsq,hR]
  calc
    _ ≤ (2000/999:ℝ)*halfRadius n := hs
    _ ≤ ((31:ℝ)/50 * Z * V) * halfRadius n := combined
    _ = _ := by ring

theorem dyadic_square_debit_sound {n a Z Q : ℕ} {J Y scale : ℝ}
    (hn : 1 ≤ n) (hZ : 4 ≤ Z) (hy : 0 ≤ 3*Y-J) (hy' : 3*Y-J ≤ Y)
    (height : (2 : ℕ)^a ≤ (n^2+2*n)^4)
    (normal : Real.sqrt ((n^2+2*n : ℕ):ℝ) ≤ (31:ℝ)/50 * Z * scale) :
    let z := (2:ℝ)^((Z:ℝ)/4)
    (Q:ℝ)*(3*Y-J)*(((2*halfRadius n:ℕ):ℝ)/(z-1)+
      2*((n^2+2*n:ℕ):ℝ)^(1/3:ℝ)) ≤ (dyadicSquareDebit a Z Q:ℝ)*Y*scale := by
  dsimp only
  let X : ℝ := ((n^2+2*n : ℕ):ℝ)
  let z : ℝ := (2:ℝ)^((Z:ℝ)/4)
  let near : ℕ := 2^(Z/4)-1
  let far : ℕ := 2^(a/24)
  have hX : 0 < X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := hy.trans hy'
  have hscale : 0 ≤ scale := by
    by_contra! h
    have c : 0 ≤ (31:ℝ)/50 * Z := by positivity
    exact (not_le_of_gt (Real.sqrt_pos.2 hX))
      (normal.trans (mul_nonpos_of_nonneg_of_nonpos c h.le))
  have hnearPre : 2 ≤ (2:ℕ)^(Z/4) := by
    calc
      2 = (2:ℕ)^1 := by rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hnearN : 0 < near := by dsimp [near]; omega
  have hnear : 0 < (near:ℝ) := by exact_mod_cast hnearN
  have hfarN : 0 < far := by dsimp [far]; positivity
  have hfar : 0 < (far:ℝ) := by exact_mod_cast hfarN
  have hnearCut : (near:ℝ) ≤ z-1 := by
    dsimp [near,z]
    rw [Nat.cast_sub (by omega : 1 ≤ (2:ℕ)^(Z/4)), Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
      ← Real.rpow_natCast]
    apply sub_le_sub_right
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : ((Z/4 * 4 : ℕ):ℝ) ≤ (Z:ℝ) := by exact_mod_cast Nat.div_mul_le_self Z 4
    push_cast at h
    linarith only [h]
  have hfarCut : (far:ℝ) ≤ X^(1/6:ℝ) := by
    have h : (2:ℝ)^a ≤ X^4 := by
      dsimp [X]
      exact_mod_cast height
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ (2:ℝ)^a) h
      (by norm_num : (0:ℝ) ≤ 1/24)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_natCast X 4, ← Real.rpow_mul hX.le] at hh
    norm_num at hh
    apply le_trans _ hh
    dsimp [far]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : ((a/24 * 24 : ℕ):ℝ) ≤ (a:ℝ) := by exact_mod_cast Nat.div_mul_le_self a 24
    push_cast at h
    linarith only [h]
  have hH : ((2*halfRadius n:ℕ):ℝ) ≤ Real.sqrt X := by
    have h : 2*halfRadius n ≤ n := by unfold halfRadius; omega
    apply (Real.le_sqrt (by positivity) hX.le).2
    have hh : ((((2*halfRadius n:ℕ)^2):ℕ):ℝ) ≤ X := by
      dsimp [X]
      exact_mod_cast (Nat.pow_le_pow_left h 2).trans (Nat.le_add_right _ _)
    simpa only [Nat.cast_pow] using hh
  have cube_eq : X^(1/3:ℝ) = Real.sqrt X / X^(1/6:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hX]
    congr 1
    norm_num
  let correction : ℝ := 1/(near:ℝ)+2/(far:ℝ)
  have correction_nonneg : 0 ≤ correction := by dsimp [correction]; positivity
  have geom : ((2*halfRadius n:ℕ):ℝ)/(z-1) + 2*X^(1/3:ℝ) ≤ Real.sqrt X*correction := by
    rw [cube_eq]
    have nearBound := (div_le_div_of_nonneg_right hH (hnear.trans_le hnearCut).le).trans
      (div_le_div_of_nonneg_left (Real.sqrt_nonneg X) hnear hnearCut)
    have farBound := div_le_div_of_nonneg_left (Real.sqrt_nonneg X) hfar hfarCut
    dsimp [correction]
    ring_nf at nearBound farBound ⊢
    linarith only [nearBound,farBound]
  have realDebit : (Q:ℝ)*((31:ℝ)/50 * Z)*correction ≤ (dyadicSquareDebit a Z Q:ℝ) := by
    let numerator := 31*Z*Q*(far+2*near)
    let denominator := 50*near*far
    have hden : 0 < denominator := by dsimp [denominator]; positivity
    have h := (ceilDiv_le_iff_le_mul hden).mp (le_refl (numerator ⌈/⌉ denominator))
    have hr : (numerator:ℝ) ≤ (denominator:ℝ)*(dyadicSquareDebit a Z Q:ℝ) := by
      exact_mod_cast h
    apply le_of_mul_le_mul_right (a := (denominator:ℝ)) _
      (show (0:ℝ) < (denominator:ℝ) by exact_mod_cast hden)
    calc
      _ = (numerator:ℝ) := by
        dsimp only [denominator,numerator,correction]
        push_cast
        field_simp
      _ ≤ _ := by simpa only [mul_comm] using hr
  change (Q:ℝ)*(3*Y-J)*(((2*halfRadius n:ℕ):ℝ)/(z-1)+2*X^(1/3:ℝ)) ≤ _
  calc
    _ ≤ (Q:ℝ)*(3*Y-J)*(Real.sqrt X*correction) :=
      mul_le_mul_of_nonneg_left geom (by positivity)
    _ ≤ (Q:ℝ)*Y*(((31:ℝ)/50*Z*scale)*correction) := by
      have h := mul_le_mul hy' (mul_le_mul_of_nonneg_right normal correction_nonneg)
        (mul_nonneg (Real.sqrt_nonneg _) correction_nonneg) hY
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg Q)
    _ = ((Q:ℝ)*((31:ℝ)/50*Z)*correction)*(Y*scale) := by ring
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right realDebit (mul_nonneg hY hscale)

end OppermannP2.SievePointwise
