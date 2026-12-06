import OppermannP2.Analytic.HeadTail.PrefixPhysicalAudit
import OppermannP2.Analytic.ScoreSievePhysicalFootprint
import OppermannP2.Analytic.ScoreSieveShiftedAssembly
import OppermannP2.Analytic.ScoreSieveWordMasksCoefficients
import Batteries.Tactic.OpenPrivate

/-! A nontrivial divisor of a high short row pays for one of its two
prime factors. This removes a separate cutoff on the folding divisor. -/

namespace OppermannP2.PrefixFootprint

open Finset Real
open PrefixPhysical PrefixSplit ScoreSievePhysicalAxes ScoreSievePhysical
open ScoreSieveWordMasks ScoreSieveShiftedAssembly TentTailCount
open EulerScoreLaw (charge delta law)
open ScoreSievePhysicalFootprint (ValidLevel accepted_envelope log2_box)
open ScoreSieveScoreGeometry (scoreSum scoreSum_le_budget)
open ScoreSieveDyadicBudget (gross beta)
open private log_prod_bounds level_geometry from OppermannP2.Analytic.ScoreSievePhysicalFootprint

noncomputable section

private theorem row_prod (d : Finset ℕ) : (primeWord d).prod = product d := by
  have equality : ∏ q ∈ (primeWord d).toFinset, id q = ((primeWord d).map id).prod :=
    List.prod_toFinset id (sort_nodup d (· ≥ ·))
  simpa only [primeWord_toFinset, List.map_id, id_eq, product] using equality.symm

private theorem two_fee_limits {target x y : ℝ} {tail : List ℝ}
    (ordered : (x :: y :: tail).Pairwise (· ≥ ·))
    (selected : takeTo target (x :: y :: tail) = [x,y]) : x < target ∧ y < target := by
  have hx : x < target := by
    by_contra! large
    by_cases stop : target ≤ 0
    · simp [takeTo, stop] at selected
    · simp [takeTo, stop, sub_nonpos.mpr large] at selected
  exact ⟨hx, ((List.pairwise_cons.mp ordered).1 y (by simp)).trans_lt hx⟩

private theorem ordinary_capacity {X : ℝ} (height : 1000 ≤ log X) {q : ℕ}
    (hq : q ∈ ordinarySet X) : cost q ≤ 3 * ((7 / 80 : ℝ) * log X) / 2 := by
  have hqP : (0 : ℝ) < q := by exact_mod_cast (ordinarySet_primes _ _ hq).pos
  have bounds := mem_ordinarySet.mp hq
  have hl : log (q : ℝ) < (31 / 250 : ℝ) * log X := by
    have cmp := log_lt_log hqP bounds.2.2
    simpa only [log_exp] using cmp
  have hc : cost q ≤ log (q : ℝ) + delta := (ScoreSievePhysicalFootprint.charge_rounding bounds.2.1).2
  have cap : (31 / 250 : ℝ) * log X + delta ≤ 3 * ((7 / 80 : ℝ) * log X) / 2 := by
    norm_num only [delta]
    linarith only [height]
  exact hc.trans ((add_le_add_left hl.le delta).trans cap)

/-- The short row either has logarithm at most three halves of the prefix
target or is a product of two primes each of logarithm below the target. -/
theorem short_shape {X target : ℝ} {terminal : ℕ → ℤ} {rowSet colSet : Finset ℕ}
    (tp : 0 < target) (support : rowSet ∪ colSet ⊆ ordinarySet X)
    (ordered : (primeWord rowSet ++ primeWord colSet).Pairwise (fun p q => actualKey terminal q ≤ actualKey terminal p))
    (selected : takeTo target ((primeWord rowSet ++ primeWord colSet).map cost) = (primeWord rowSet).map cost)
    (choices : ∀ q ∈ ordinarySet X, ∃ w > 0, (terminal q,w) ∈ law q)
    (capacity : ∀ q ∈ ordinarySet X, cost q ≤ 3 * target / 2) :
    (product rowSet : ℝ) ≤ exp (3 * target / 2) ∨
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ product rowSet = p * q ∧
        (p : ℝ) ≤ exp target ∧ (q : ℝ) ≤ exp target := by
  let r := primeWord rowSet
  let c := primeWord colSet
  have ordinary {q : ℕ} (hq : q ∈ r ++ c) : q ∈ ordinarySet X :=
    support (by simpa [r, c, primeWord] using hq)
  have row_ord {q : ℕ} (hq : q ∈ r) := ordinary (List.mem_append_left c hq)
  have desc : ((r ++ c).map cost).Pairwise (· ≥ ·) := by
    rw [List.pairwise_map]
    apply ordered.imp_of_mem
    intro p q hp hq pq
    have pd := ordinary hp
    have qd := ordinary hq
    have ch := charge_le_of_key_le (ordinarySet_primes _ _ qd) (ordinarySet_primes _ _ pd)
      (choices _ qd) (choices _ pd) pq
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ch) (by norm_num [delta])
  have chosen : takeTo target ((r ++ c).map cost) = r.map cost := selected
  have rowpos : (0 : ℝ) < product rowSet := by
    exact_mod_cast product_pos (fun p hp => ordinarySet_primes _ _
      (support (mem_union_left _ hp)))
  have from_score (h : (r.map cost).sum ≤ 3 * target / 2) :
      (product rowSet : ℝ) ≤ exp (3 * target / 2) := by
    have logs := (log_prod_bounds fun _ hq => (mem_ordinarySet.mp (row_ord hq)).2.1).1
    change log (r.prod : ℝ) ≤ (r.map cost).sum at logs
    exact (log_le_iff_le_exp rowpos).mp ((by simpa only [r, row_prod] using logs :
      log (product rowSet : ℝ) ≤ (r.map cost).sum).trans h)
  rcases lt_trichotomy r.length 2 with short | two | many
  · left
    apply from_score
    cases hr : r with
    | nil => simp; linarith
    | cons p ps =>
      have single : ps = [] := by
        rw [hr, List.length_cons] at short
        exact List.length_eq_zero_iff.mp (by omega)
      have hp := capacity p (row_ord (by simp [hr]))
      simpa [hr, single] using hp
  · obtain ⟨p, q, pq⟩ := List.length_eq_two.mp two
    have hp := row_ord (show p ∈ r by simp [pq])
    have hq := row_ord (show q ∈ r by simp [pq])
    rw [pq] at desc chosen
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil] at desc chosen
    obtain ⟨pFee, qFee⟩ := two_fee_limits desc chosen
    have price (u : ℕ) (hu : u ∈ ordinarySet X) (fee : cost u < target) :
        (u : ℝ) ≤ exp target := by
      have up : (0 : ℝ) < u := by exact_mod_cast (ordinarySet_primes _ _ hu).pos
      have lower := (ScoreSievePhysicalFootprint.charge_rounding (mem_ordinarySet.mp hu).2.1).1
      exact (log_le_iff_le_exp up).mp (lower.trans fee.le)
    exact Or.inr ⟨p, q, ordinarySet_primes _ _ hp, ordinarySet_primes _ _ hq,
      by rw [← row_prod]; simp [← show r = primeWord rowSet from rfl, pq],
      price p hp pFee, price q hq qFee⟩
  · left
    apply from_score
    have count : 3 ≤ (takeTo target ((r ++ c).map cost)).length := by
      rw [chosen, List.length_map]
      omega
    simpa only [chosen] using sum_le_three_halves_of_three tp _ desc count

/-- One bound for every nontrivial divisor used in the Möbius fold. It
applies before the coprimality restriction on the two axes is imposed. -/
theorem folded_short_bound_of_selected {X : ℝ} {rowSet colSet : Finset ℕ} {terminal : ℕ → ℤ}
    {e : ℕ} (divides : e ∣ product rowSet) (nontrivial : 1 < e)
    (height : 1000 ≤ log X) (support : rowSet ∪ colSet ⊆ ordinarySet X)
    (ordered : (primeWord rowSet ++ primeWord colSet).Pairwise (fun p q => actualKey terminal q ≤ actualKey terminal p))
    (selected : takeTo ((7 / 80 : ℝ) * log X) ((primeWord rowSet ++ primeWord colSet).map cost) = (primeWord rowSet).map cost)
    (choices : ∀ q ∈ ordinarySet X, ∃ w > 0, (terminal q,w) ∈ law q) :
    (product rowSet : ℝ) ≤ max (exp (3 * ((7 / 80 : ℝ) * log X) / 2))
      ((e : ℝ) * exp ((7 / 80 : ℝ) * log X)) := by
  let L := log X
  let T := (7 / 80 : ℝ) * L
  have tp : 0 < T := by dsimp [T, L]; linarith
  rcases short_shape tp support ordered selected choices (fun _ => ordinary_capacity height) with
    small | ⟨p, q, hp, hq, eq, pb, qb⟩
  · exact small.trans (le_max_left _ _)
  · apply LE.le.trans _ (le_max_right _ _)
    obtain ⟨r, hr, re⟩ := Nat.exists_prime_and_dvd nontrivial.ne'
    have inProd : r ∣ p * q := eq ▸ re.trans divides
    have re' : (r : ℝ) ≤ e := by exact_mod_cast Nat.le_of_dvd (by omega : 0 < e) re
    rcases hr.dvd_mul.mp inProd with left | right
    · have eqp := (hp.dvd_iff_eq hr.ne_one).mp left
      rw [eq, Nat.cast_mul, eqp]
      exact mul_le_mul re' qb (by positivity) (by positivity)
    · have eqq := (hq.dvd_iff_eq hr.ne_one).mp right
      rw [eq, Nat.cast_mul, eqq, mul_comm]
      exact mul_le_mul re' pb (by positivity) (by positivity)

/-- The bound on a pair from the original shifted sieve. -/
theorem folded_short_bound {n baseCap : ℕ} {terminal : ℕ → ℤ} {markCap : ℕ → ℕ} {a : MarkedAxes}
    {e : ℕ} (divides : e ∣ product a.2.1) (nontrivial : 1 < e)
    (height : 1000 ≤ log (reference n))
    (loc : LocalPair n terminal baseCap markCap ((7 / 80 : ℝ) * log (reference n)) a)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q) :
    (product a.2.1 : ℝ) ≤ max (exp (3 * ((7 / 80 : ℝ) * log (reference n)) / 2))
      ((e : ℝ) * exp ((7 / 80 : ℝ) * log (reference n))) :=
  folded_short_bound_of_selected divides nontrivial height loc.2.1 loc.2.2.2.1 loc.2.2.2.2.1 choices

/-- The joint modulus and marked level bounds also hold on the enlarged
rectangle before removing common factors. The word may have repetitions. -/
theorem modulus_footprint {X : ℝ} {p shift : ℕ} {terminal : ℕ → ℤ} {xs : List ℕ}
    (height : 1000 ≤ log X) (mark : p ∈ allMarks X)
    (ordinary : ∀ q ∈ xs, q ∈ ordinarySet X)
    (choices : ∀ q ∈ ordinarySet X, ∃ w > 0, (terminal q,w) ∈ law q)
    (order : xs.Pairwise (fun p q => actualKey terminal q ≤ actualKey terminal p))
    (accept : LegendreP2.NestedWeights.accepted (fun l q => l - charge q) (fun l q => terminal q < l)
      ((markCap X p - shift : ℕ) : ℤ) (markChecked p) xs) :
    log ((p : ℝ) * xs.prod) ≤ gross * log X ∧
      log (p : ℝ) + log ((p : ℝ) * xs.prod) ≤ 2 * beta * log X := by
  have cap : ValidLevel X p (markCap X p) := by
    by_cases unit : p = 1
    · exact Or.inl ⟨unit, by simp [markCap, unit]⟩
    · have hp := (mem_insert.mp mark).resolve_left unit
      exact Or.inr ⟨hp, by simp [markCap, unit]⟩
  have charges : xs.Pairwise (fun p q => charge q ≤ charge p) :=
    order.imp_of_mem (fun hp hq pq =>
      charge_le_of_key_le (ordinarySet_primes _ _ (ordinary _ hq))
        (ordinarySet_primes _ _ (ordinary _ hp)) (choices _ (ordinary _ hq)) (choices _ (ordinary _ hp)) pq)
  have scores (q : ℕ) (hq : q ∈ xs) : 0 ≤ charge q ∧ 0 ≤ terminal q := by
    obtain ⟨w, wp, hw⟩ := choices q (ordinary q hq)
    have lower := EulerScoreLaw.terminal_support (mem_ordinarySet.mp (ordinary q hq)).2.1 hw wp
    have charge0 : 0 ≤ charge q := by unfold charge; positivity
    exact ⟨charge0, by omega⟩
  have accepted : LegendreP2.NestedWeights.accepted (fun l q => l - charge q) (fun l q => terminal q < l)
      (markCap X p : ℤ) (markChecked p) xs := by
    rw [accepted_iff_rank scores, Int.toNat_natCast]
    rw [accepted_iff_rank scores, Int.toNat_natCast] at accept
    exact accept.trans (Nat.sub_le _ _)
  have env := accepted_envelope height cap (by simp [markChecked])
    (fun q hq => List.mem_toFinset.mp (ordinary q hq)) (fun q hq => choices q (ordinary q hq)) charges accepted
  have nonneg (q : ℕ) : 0 ≤ cost q := by
    unfold cost charge
    exact mul_nonneg (by norm_num [delta]) (by positivity)
  have total := scoreSum_le_budget (by positivity : 0 ≤ delta * (markCap X p : ℝ))
    (fun q _ => nonneg q) env
  have logs := (log_prod_bounds fun q hq => (mem_ordinarySet.mp (ordinary q hq)).2.1).1
  have xp : (0 : ℝ) < xs.prod := by
    exact_mod_cast LegendreP2.NestedGeometry.prod_pos
      (fun q hq => (ordinarySet_primes _ q (ordinary q hq)).pos)
  obtain ⟨pPos, _, _, first, second⟩ := level_geometry height cap
  have pReal : (0 : ℝ) < p := by exact_mod_cast pPos
  change scoreSum cost xs ≤ delta * (markCap X p : ℝ) at total
  change log (xs.prod : ℝ) ≤ scoreSum cost xs at logs
  rw [log_mul pReal.ne' xp.ne']
  exact ⟨by linarith only [logs, total, first], by linarith only [logs, total, second]⟩

/-- A crossed row has the required physical lower bound. Below the
threshold the long axis contains only its mark. -/
theorem crossed_or_pure {X : ℝ} {r c : List ℕ} {target : ℝ}
    (ordinary : ∀ q ∈ r, q ∈ ordinarySet X)
    (chosen : takeTo target ((r ++ c).map cost) = r.map cost) :
    (r.map cost).sum < target ∧ c = [] ∨
      target ≤ (r.map cost).sum ∧ target / (1 + delta) ≤ log (r.prod : ℝ) := by
  by_cases crossed : target ≤ (r.map cost).sum
  · right
    have upper := (log_prod_bounds fun q hq => (mem_ordinarySet.mp (ordinary q hq)).2.1).2
    have bound : target ≤ (1 + delta) * log (r.prod : ℝ) := crossed.trans upper
    exact ⟨crossed, (div_le_iff₀ (by norm_num [delta] : 0 < 1 + delta)).mpr
      (by simpa only [mul_comm] using bound)⟩
  · left
    have below := lt_of_not_ge crossed
    refine ⟨below, ?_⟩
    rw [List.map_append, takeTo_below_append (fun q hq => by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hq
      unfold cost charge
      exact mul_nonneg (by norm_num [delta]) (by positivity)) below] at chosen
    have empty : takeTo (target - (r.map cost).sum) (c.map cost) = [] :=
      List.append_cancel_left (chosen.trans (List.append_nil _).symm)
    cases c with
    | nil => rfl
    | cons q qs => simp [takeTo, not_le_of_gt (sub_pos.mpr below)] at empty

/-- Occupied physical boxes satisfy the area bound, and are either crossed
with a lower short scale or pure with the sharper marked level bound. -/
theorem occupied_box {n m c shift : ℕ} {terminal : ℕ → ℤ}
    (height : 1000 ≤ log (reference n)) (sqM : Squarefree m) (sqC : Squarefree c)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (loc : LocalPair n terminal (ScoreSieveLevels.base (log (reference n)) - shift)
      (fun p => ScoreSieveLevels.marked (log (reference n)) p - shift)
      ((7 / 80 : ℝ) * log (reference n)) (decode (ordinarySet (reference n)) (m,c))) :
    let L := log (reference n)
    let N := (2 : ℝ)^m.log2
    let M := (2 : ℝ)^c.log2
    let rowScore := ((primeWord (decode (ordinarySet (reference n)) (m,c)).2.1).map cost).sum
    log M + log N ≤ gross * L ∧ log N ≤ 2 * ((7 / 80 : ℝ) * L) ∧
      (((7 / 80 : ℝ) * L ≤ rowScore ∧ (1749 / 20000 : ℝ) * L - log 2 ≤ log N) ∨
        rowScore < (7 / 80 : ℝ) * L ∧ (decode (ordinarySet (reference n)) (m,c)).1 = c ∧
          2 * log M + log N ≤ 2 * beta * L ∧ log N ≤ (7 / 80 : ℝ) * L) := by
  dsimp only
  let X := reference n
  let L := log X
  let a := decode (ordinarySet X) (m,c)
  let r := primeWord a.2.1
  let s := primeWord a.2.2
  let N := (2 : ℝ)^m.log2
  let M := (2 : ℝ)^c.log2
  have support : a.2.1 ∪ a.2.2 ⊆ ordinarySet X := loc.2.1
  have ord (q : ℕ) (hq : q ∈ r ++ s) : q ∈ ordinarySet X :=
    support (by simpa [r, s, primeWord] using hq)
  have exactAxes : encode a = (m,c) := (encode_decode_iff_squarefree _ _).mpr ⟨sqM,sqC⟩
  have rowEq : r.prod = m := by
    dsimp only [r]
    rw [row_prod]
    exact congrArg Prod.fst exactAxes
  have mEq : product a.2.1 = m := congrArg Prod.fst exactAxes
  have colEq : a.1 * s.prod = c := by
    dsimp only [s]
    rw [row_prod]
    exact congrArg Prod.snd exactAxes
  have cutoff : capAt (ScoreSieveLevels.base L - shift) (fun p => ScoreSieveLevels.marked L p - shift) a.1 =
      markCap X a.1 - shift := by
    by_cases hp : a.1 = 1 <;> simp [capAt, markCap, L, hp]
  have pass := loc.2.2.2.2.2
  change LegendreP2.NestedWeights.accepted (fun l q => l - charge q) (fun l q => terminal q < l)
    (capAt (ScoreSieveLevels.base L - shift) (fun p => ScoreSieveLevels.marked L p - shift) a.1 : ℤ)
    (markChecked a.1) (r ++ s) at pass
  rw [cutoff] at pass
  have space := modulus_footprint height loc.1 ord choices loc.2.2.2.1 pass
  have productEq : (a.1 : ℝ) * (r ++ s).prod = (m : ℝ) * c := by
    exact_mod_cast (show a.1 * (r ++ s).prod = m * c by
      rw [List.prod_append, ← rowEq, ← colEq]
      ac_rfl)
  have mp : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero sqM.ne_zero
  have cp : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero sqC.ne_zero
  rw [productEq, log_mul mp.ne' cp.ne'] at space
  have smallN : log N ≤ log (m : ℝ) := by
    apply log_le_log (by dsimp [N]; positivity)
    dsimp only [N]
    exact_mod_cast (log2_box (Nat.pos_of_ne_zero sqM.ne_zero)).1
  have smallM : log M ≤ log (c : ℝ) := by
    apply log_le_log (by dsimp [M]; positivity)
    dsimp only [M]
    exact_mod_cast (log2_box (Nat.pos_of_ne_zero sqC.ne_zero)).1
  have upperN : log (m : ℝ) ≤ log N + log 2 := by
    have upper : (m : ℝ) ≤ 2 * N := by
      dsimp only [N]
      exact_mod_cast (log2_box (Nat.pos_of_ne_zero sqM.ne_zero)).2.le
    have logUpper := log_le_log mp upper
    rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) (by dsimp [N]; positivity)] at logUpper
    linarith
  have tp : 0 < (7 / 80 : ℝ) * L := by dsimp [L,X]; linarith
  have upperShort : log N ≤ 2 * ((7 / 80 : ℝ) * L) := by
    obtain h | ⟨p, q, _, _, eq, pb, qb⟩ := short_shape tp support loc.2.2.2.1 loc.2.2.2.2.1 choices
      (fun _ => ordinary_capacity height)
    · rw [mEq] at h
      have hl := (log_le_iff_le_exp mp).mpr h
      linarith only [smallN, hl, tp]
    · have bound : (m : ℝ) ≤ exp ((7 / 80 : ℝ) * L) * exp ((7 / 80 : ℝ) * L) := by
        rw [← mEq, eq, Nat.cast_mul]
        exact mul_le_mul pb qb (by positivity) (exp_pos _).le
      rw [← exp_add] at bound
      have hl := (log_le_iff_le_exp mp).mpr bound
      linarith only [smallN, hl]
  refine ⟨by linarith only [smallN, smallM, space.1], upperShort, ?_⟩
  have branch := crossed_or_pure (r := r) (c := s)
    (fun q hq => ord q (List.mem_append_left _ hq)) loc.2.2.2.2.1
  rcases branch with ⟨below, noSuffix⟩ | ⟨selected, lower⟩
  · right
    have unit : a.1 = c := by simpa only [noSuffix,List.prod_nil,mul_one] using colEq
    refine ⟨below, unit, ?_, ?_⟩
    · rw [unit] at space
      linarith only [space.2, smallM, smallN]
    · have logToScore := (log_prod_bounds fun q hq =>
        (mem_ordinarySet.mp (ord q (List.mem_append_left _ hq))).2.1).1
      change log (r.prod : ℝ) ≤ (r.map cost).sum at logToScore
      rw [rowEq] at logToScore
      exact smallN.trans (logToScore.trans below.le)
  · left
    refine ⟨selected, ?_⟩
    rw [rowEq] at lower
    have ratio : (1749 / 20000 : ℝ) * L ≤ ((7 / 80 : ℝ) * L) / (1 + delta) := by
      have lp : 0 ≤ L := by dsimp [L]; linarith
      norm_num only [delta]
      linarith only [lp]
    linarith only [ratio, lower, upperN]

#print axioms short_shape
#print axioms folded_short_bound_of_selected
#print axioms folded_short_bound
#print axioms modulus_footprint
#print axioms crossed_or_pure
#print axioms occupied_box

end
end OppermannP2.PrefixFootprint
