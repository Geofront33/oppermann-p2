module

public import LegendreP2.Reduction
public import LegendreP2.SquareLoss
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The pointwise double-mark inequality used in the weighted sieve.
All weights here are numerators, before dividing by the common positive `Y`. -/

namespace LegendreP2.DoubleMark

noncomputable def score (p : ℕ) : ℝ := 4 * Real.logb 2 (p : ℝ)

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
    simp only [credit, if_true]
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

/-- The concrete pointwise sieve reduces existence to a lower bound for one
weighted sum over rough integers. Its threshold already pays for all repeated
prime factors, and the window can be any function with values in [0,1]. -/
theorem inSquare_of_weight_sum {n : ℕ} (hn : 1 ≤ n) (s : Finset ℕ)
    {z J Y : ℝ} (hz : 1 < z) (hcompat : J - 2*Y ≤ 4 * Real.logb 2 z)
    (hlambda : 0 ≤ 3*Y - J) (hheight : score (n^2+2*n) ≤ J)
    (window : ℕ → ℝ) (cap : ℕ → ℕ → ℝ) (selected : ℕ → ℕ → Bool)
    (hwindow : ∀ m ∈ s, 0 ≤ window m ∧ window m ≤ 1)
    (inside : ∀ m ∈ s, n^2 < m ∧ m < (n+1)^2)
    (hrough : ∀ m ∈ s, ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p)
    (hcap : ∀ p q, selected p q = true → score p + score q ≤ cap p q)
    (hpositive : (3*Y-J) * (2*n / (z-1) + 2 * ((n^2+2*n : ℕ) : ℝ)^(1/3 : ℝ))
      < ∑ m ∈ s, window m * weight J Y cap selected m) : LegendreP2.InSquare n := by
  classical
  let bad := s.filter (fun m => ¬Squarefree m)
  let err := fun m : ℕ => if ¬Squarefree m then 3*Y-J else 0
  have hbound := LegendreP2.SquareLoss.rough_nonsquarefree_card hz bad
    (fun m h => inside m (Finset.mem_filter.mp h).1)
    (fun m h => hrough m (Finset.mem_filter.mp h).1)
    (fun _ h => (Finset.mem_filter.mp h).2)
  have herr : (∑ m ∈ s, err m) = (3*Y-J) * bad.card := by
    dsimp [err, bad]
    rw [← Finset.sum_filter]
    simp [mul_comm, sub_mul]
  apply LegendreP2.inSquare_of_mass s (fun m => window m * weight J Y cap selected m)
    err inside _ _ hn
  · intro m hm hlen
    have hmpos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (inside m hm).1
    have hx : m ≤ n^2+2*n := by nlinarith [(inside m hm).2]
    have hscore : score m ≤ J := by
      apply le_trans _ hheight
      unfold score
      exact mul_le_mul_of_nonneg_left
        (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hmpos) (by exact_mod_cast hx))
        (by norm_num)
    have hrs : ∀ p ∈ m.primeFactorsList, J-2*Y ≤ score p := by
      intro p hp
      have hmem := (Nat.mem_primeFactorsList hmpos.ne').mp hp
      apply hcompat.trans
      exact mul_le_mul_of_nonneg_left
        (Real.logb_le_logb_of_le (by norm_num) (by linarith) (hrough m hm p hmem.1 hmem.2))
        (by norm_num)
    by_cases hsq : Squarefree m
    · simpa [err, hsq] using mul_nonpos_of_nonneg_of_nonpos (hwindow m hm).1
        (squarefree_weight_nonpos hsq hlen hscore hrs hcap)
    · simp only [err, if_pos hsq]
      calc
        _ ≤ window m * (3*Y-J) := mul_le_mul_of_nonneg_left
          (weight_le_initial hrs hcap) (hwindow m hm).1
        _ ≤ 1 * (3*Y-J) := mul_le_mul_of_nonneg_right (hwindow m hm).2 hlambda
        _ = _ := one_mul _
  · rw [herr]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbound hlambda) hpositive

end LegendreP2.DoubleMark
