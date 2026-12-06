import OppermannP2.Analytic.ScoreSieveMain
import OppermannP2.Analytic.ScoreSieveHardExpansion

/-! The odd sieve gives a lower pointwise bound for the base term and
upper pointwise bounds for the subtracted marked terms. -/

namespace OppermannP2.ScoreSievePhysical

open Finset Real LegendreP2 NestedWeights TentTailCount
open ScoreSieveAverage ScoreSieveFirstLayer ScoreSieveMain ScoreSieveLevels
open ScoreSieveMarked (ordinaryHeight lastHeight richert)
open private clean from LegendreP2.NestedWeights
open private average_add from OppermannP2.Analytic.ScoreSieveAverage
open scoped Classical

noncomputable section

def markedPrimes (L : ℝ) : Finset ℕ :=
  (Nat.primesBelow ⌈exp (lastHeight*L)⌉₊).filter fun p => exp (ordinaryHeight*L) ≤ (p:ℝ)

theorem mem_markedPrimes {L : ℝ} {p : ℕ} :
    p ∈ markedPrimes L ↔ p.Prime ∧ exp (ordinaryHeight*L) ≤ (p:ℝ) ∧
      (p:ℝ) < exp (lastHeight*L) := by
  simp only [markedPrimes, mem_filter, Nat.mem_primesBelow, Nat.lt_ceil]
  tauto

def markWeight (L : ℝ) (p : ℕ) : ℝ := 1-richert*log p/L

private theorem markWeight_pos_iff {L : ℝ} (lp : 0 < L) {p : ℕ} (pp : p.Prime) :
    0 < markWeight L p ↔ (p:ℝ) < exp (lastHeight*L) := by
  rw [← log_lt_iff_lt_exp (Nat.cast_pos.mpr pp.pos)]
  unfold markWeight
  rw [sub_pos, div_lt_iff₀ lp, one_mul]
  norm_num
  constructor <;> intro h <;> linarith only [h]

theorem markWeight_bounds {L : ℝ} (lp : 0 < L) {p : ℕ} (hp : p ∈ markedPrimes L) :
    0 < markWeight L p ∧ markWeight L p ≤ 0.74 := by
  obtain ⟨prime,low,high⟩ := mem_markedPrimes.mp hp
  have below := (log_le_log (exp_pos _) low)
  rw [log_exp] at below
  have ratio : ordinaryHeight ≤ log p / L := (le_div_iff₀ lp).mpr below
  have debit := mul_le_mul_of_nonneg_left ratio (show 0 ≤ richert by norm_num)
  refine ⟨(markWeight_pos_iff lp prime).mpr high,?_⟩
  unfold markWeight
  rw [mul_div_assoc]
  norm_num [richert,ordinaryHeight] at debit ⊢
  linarith only [debit]

theorem ordinary_lt_marked {L : ℝ} {p q : ℕ} (hp : p ∈ markedPrimes L)
    (hq : (q:ℝ) < exp (ordinaryHeight*L)) : q < p := by
  exact_mod_cast hq.trans_le (mem_markedPrimes.mp hp).2.1

private theorem rough_iff {z : ℝ} {ps : List ℕ} (primes : PrimeList z ps)
    {m : ℕ} (odd : Odd m) :
    (∀ p ∈ ps, ¬p ∣ m) ↔ ∀ p : ℕ, p.Prime → p ∣ m → z ≤ (p:ℝ) := by
  constructor
  · intro small p prime dvd
    have notTwo : p ≠ 2 := by
      rintro rfl
      have result := Nat.odd_iff.mp odd
      obtain ⟨j, hj⟩ := dvd
      omega
    have three : 3 ≤ p := by have := prime.two_le; omega
    exact le_of_not_gt fun lt => small p ((primes.complete p).mpr ⟨prime,three,lt⟩) dvd
  · intro full p hp dvd
    obtain ⟨prime,_,lt⟩ := (primes.complete p).mp hp
    exact lt.not_ge (full p prime dvd)

private theorem weight_debits {n m : ℕ} (lp : 0 < logReference n) (mPos : 0 < m)
    (rough : ∀ q : ℕ, q.Prime → q ∣ m → cutoff n ≤ (q:ℝ)) :
    TailModel.hardWeight (reference n) m = 0.896 -
      ∑ p ∈ markedPrimes (logReference n), (divides m p) * markWeight (logReference n) p := by
  let L := logReference n
  let R : Finset ℕ := m.primeFactors.filter (fun (p : ℕ) => (p:ℝ) < exp (lastHeight*L))
  have support : R = (markedPrimes L).filter (· ∣ m) := by
    ext p
    simp only [R, mem_filter, mem_markedPrimes]
    constructor
    · rintro ⟨hp, hi⟩
      have prime := Nat.prime_of_mem_primeFactors hp
      have dvd := Nat.dvd_of_mem_primeFactors hp
      exact ⟨⟨prime,rough p prime dvd,hi⟩,dvd⟩
    · rintro ⟨⟨prime,_,hi⟩,dvd⟩
      exact ⟨prime.mem_primeFactors dvd mPos.ne',hi⟩
  have sum_id : (∑ p ∈ m.primeFactors, max 0 (markWeight L p)) =
      ∑ p ∈ markedPrimes L, (divides m p) * markWeight L p := by
    unfold divides
    simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
    rw [← support, show (∑ p ∈ R, markWeight L p) =
      ∑ p ∈ m.primeFactors, if (p:ℝ) < exp (lastHeight*L) then markWeight L p else 0 from sum_filter ..]
    apply sum_congr rfl
    intro p h
    have pos := markWeight_pos_iff (L:=L) lp (Nat.prime_of_mem_primeFactors h)
    by_cases high : (p:ℝ) < exp (lastHeight*L)
    · simp only [ite_eq_left high, max_eq_right (pos.mpr high).le]
    · simp only [ite_eq_right high, max_eq_left (le_of_not_gt (mt pos.mp high))]
  unfold TailModel.hardWeight
  change 3-(263/125:ℝ) - (∑ p ∈ m.primeFactors, max 0 (markWeight L p)) = _
  rw [sum_id]
  norm_num [L]

def counted (windowSize A q : ℕ) (terminal : ℕ → ℤ) (level : ℕ) (upper : Bool) (ps : List ℕ) : ℝ :=
  ∑ m ∈ (Ioo A (A+2*halfRadius windowSize)).filter Odd, halfTent windowSize A m *
    (divides m q * hard terminal EulerScoreLaw.charge (divides m) level upper ps)

def combinedAt (n A B baseCap : ℕ) (markCap : ℕ → ℕ) (terminal : ℕ → ℤ) : ℝ :=
  let L := logReference n
  let ps := primesBelow (cutoff n)
  0.896 * counted (B-A) A 1 terminal baseCap false ps -
    ∑ p ∈ markedPrimes L, markWeight L p * counted (B-A) A p terminal (markCap p) true ps

def combined (n A B : ℕ) (terminal : ℕ → ℤ) : ℝ :=
  let L := logReference n
  let ps := primesBelow (cutoff n)
  0.896 * counted (B-A) A 1 terminal (base L) false ps -
    ∑ p ∈ markedPrimes L, markWeight L p * counted (B-A) A p terminal (marked L p) true ps

theorem combined_at_le {n A B : ℕ} (lp : 0 < logReference n) (hz : 3 ≤ cutoff n)
    (baseCap : ℕ) (markCap : ℕ → ℕ) (terminal : ℕ → ℤ) : combinedAt n A B baseCap markCap terminal ≤ signedMass n A B := by
  let windowSize := B-A
  let z := cutoff n
  let L := logReference n
  let ps := primesBelow z
  let I := (Ioo A (A+2*halfRadius windowSize)).filter Odd
  let S := SievePointwise.halfSupport windowSize A z
  let P := markedPrimes L
  let rough m := ∀ q : ℕ, q.Prime → q ∣ m → z ≤ (q:ℝ)
  have primes := primesBelow_spec z
  have oddSupport : S = I.filter rough := by
    ext m
    simp only [I,S,mem_filter,SievePointwise.mem_halfSupport, mem_Ioo, rough]
    constructor
    · rintro ⟨inside, h⟩
      have notDvd : ¬2 ∣ m := fun hd => by
        change 3 ≤ z at hz
        have two : z ≤ (2:ℝ) := by simpa only [Nat.cast_ofNat] using h 2 Nat.prime_two hd
        exact (by norm_num : ¬ (3:ℝ) ≤ 2) (hz.trans two)
      exact ⟨⟨inside, (Nat.not_even_iff_odd).mp (mt even_iff_two_dvd.mp notDvd)⟩,h⟩
    · rintro ⟨⟨inside,_⟩,h⟩
      exact ⟨inside,h⟩
  have pointwise (m : ℕ) (hm : m ∈ I) (cap : ℕ) :
      hard terminal EulerScoreLaw.charge (divides m) cap false ps ≤
        (if rough m then (1:ℝ) else 0) ∧
      (if rough m then (1:ℝ) else 0) ≤ hard terminal EulerScoreLaw.charge (divides m) cap true ps := by
    have h := brackets (fun s p => s-EulerScoreLaw.charge p) (fun s p => terminal p < s)
      (divides m) (cap:ℤ) ps (fun q _ => by unfold divides; split <;> norm_num)
    rw [clean ps m] at h
    have rr := rough_iff (ps:=ps) primes (mem_filter.mp hm).2
    change (∀ p ∈ ps, ¬p ∣ m) ↔ rough m at rr
    simpa only [hard, rr] using h
  let countedActual (q : ℕ) := ∑ m ∈ I, halfTent windowSize A m *
    (divides m q * if rough m then 1 else 0)
  have low : counted windowSize A 1 terminal baseCap false ps ≤ countedActual 1 := by
    apply sum_le_sum
    intro m hm
    simp only [divides, one_dvd, ite_true, one_mul]
    exact mul_le_mul_of_nonneg_left (pointwise m hm baseCap).1 (le_max_left ..)
  have high (p : ℕ) : countedActual p ≤ counted windowSize A p terminal (markCap p) true ps := by
    apply sum_le_sum
    intro m hm
    have nonneg : 0 ≤ divides m p := by unfold divides; split <;> norm_num
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pointwise m hm (markCap p)).2 nonneg)
      (le_max_left ..)
  have actual : (0.896:ℝ)*countedActual 1 -
      ∑ p ∈ P, markWeight L p * countedActual p = signedMass n A B := by
    unfold countedActual signedMass
    change _ = ∑ m ∈ S, halfTent windowSize A m * TailModel.hardWeight (reference n) m
    have debit (m : ℕ) (hm : m ∈ S) := weight_debits lp (Nat.zero_lt_of_lt
      (SievePointwise.mem_halfSupport.mp hm).1.1) (SievePointwise.mem_halfSupport.mp hm).2
    rw [sum_congr rfl (fun m hm => congrArg (halfTent windowSize A m * ·) (debit m hm)), oddSupport]
    simp only [sum_filter, mul_sub, mul_sum, sum_sub_distrib]
    rw [sum_comm (s:=P) (t:=I)]
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro m _
    by_cases h : rough m
    · have one : divides m 1 = 1 := by simp [divides]
      simp only [ite_eq_left h, one, mul_one]
      congr 1
      · ring
      · apply sum_congr rfl
        intro p _
        change markWeight L p * (halfTent windowSize A m * divides m p) = _
        dsimp only [L]
        ring
    · simp [h]
  rw [← actual]
  apply sub_le_sub (mul_le_mul_of_nonneg_left low (by norm_num))
  apply sum_le_sum
  intro p hp
  exact mul_le_mul_of_nonneg_left (high p)
    ((markWeight_pos_iff lp (mem_markedPrimes.mp hp).1).mpr (mem_markedPrimes.mp hp).2.2).le

theorem combined_le {n A B : ℕ} (lp : 0 < logReference n) (hz : 3 ≤ cutoff n)
    (terminal : ℕ → ℤ) : combined n A B terminal ≤ signedMass n A B :=
  combined_at_le lp hz (base (logReference n)) (marked (logReference n)) terminal

def remainderAt (n A B baseCap : ℕ) (markCap : ℕ → ℕ) (terminal : ℕ → ℤ) : ℝ :=
  let L := logReference n
  let ps := primesBelow (cutoff n)
  let E := fun q lvl upper => ScoreSieveHardExpansion.remainder (B-A) A q terminal
    EulerScoreLaw.charge lvl upper ps
  0.896 * E 1 baseCap false -
    ∑ p ∈ markedPrimes L, markWeight L p * E p (markCap p) true

def signedRemainder (n A B : ℕ) (terminal : ℕ → ℤ) : ℝ :=
  let L := logReference n
  let ps := primesBelow (cutoff n)
  let E := fun q lvl upper => ScoreSieveHardExpansion.remainder (B-A) A q terminal
    EulerScoreLaw.charge lvl upper ps
  0.896 * E 1 (base L) false -
    ∑ p ∈ markedPrimes L, markWeight L p * E p (marked L p) true

private theorem averaged_counted {z : ℝ} (hz : 3 ≤ z) {ps : List ℕ}
    (primes : PrimeList z ps) (windowSize A q cap : ℕ) (upper : Bool)
    (mark : q=1 ∨ q.Prime ∧ q ∉ ps) :
    average EulerScoreLaw.law ps (fun terminal => counted windowSize A q terminal cap upper ps) =
      (halfRadius windowSize:ℝ)/q * Volume.sieveVolume z *
        (soft EulerScoreLaw.law EulerScoreLaw.charge weight cap upper ps / density weight ps) +
      average EulerScoreLaw.law ps (fun terminal =>
        ScoreSieveHardExpansion.remainder windowSize A q terminal EulerScoreLaw.charge cap upper ps) := by
  have exact_count (terminal : ℕ → ℤ) :
      counted windowSize A q terminal cap upper ps =
      (halfRadius windowSize:ℝ)/(2*q:ℕ) *
          hard terminal EulerScoreLaw.charge weight cap upper ps +
      ScoreSieveHardExpansion.remainder windowSize A q terminal EulerScoreLaw.charge cap upper ps :=
    ScoreSieveHardExpansion.counted_eq windowSize A q terminal EulerScoreLaw.charge cap upper ps primes.nodup
      (fun p hp => ((primes.complete p).mp hp).1) mark
  simp_rw [exact_count]
  rw [average_add, average_mul, average_hard_eq_soft primes.nodup primes.normalized]
  congr 1
  rw [← density_eq_volume hz primes]
  push_cast
  field_simp [(ScoreSieveLayerComparison.density_pos hz primes).ne']

/-- The normalized harmonic term with the same caps as the signed count. -/
def harmonicAt (n baseCap : ℕ) (markCap : ℕ → ℕ) : ℝ :=
  let L := logReference n
  let z := cutoff n
  0.896 * mean z baseCap false - ∑ p ∈ markedPrimes L, markCharge L p * mean z (markCap p) true

theorem combined_average_at {n A B : ℕ} (hz : 3 ≤ cutoff n)
    (baseCap : ℕ) (markCap : ℕ → ℕ) :
    let ps := primesBelow (cutoff n)
    average EulerScoreLaw.law ps (combinedAt n A B baseCap markCap) =
      ((halfRadius (B-A):ℝ)*Volume.sieveVolume (cutoff n)) *
        harmonicAt n baseCap markCap +
      average EulerScoreLaw.law ps (remainderAt n A B baseCap markCap) := by
  dsimp only
  let z := cutoff n
  let L := logReference n
  let ps := primesBelow z
  let P := markedPrimes L
  let r : ℝ := halfRadius (B-A)
  let V := Volume.sieveVolume z
  let C := fun q cap upper => fun terminal => counted (B-A) A q terminal cap upper ps
  let E := fun q cap upper => fun terminal =>
    ScoreSieveHardExpansion.remainder (B-A) A q terminal EulerScoreLaw.charge cap upper ps
  let avg := average EulerScoreLaw.law ps
  have primes := primesBelow_spec z
  have avgForm (q cap : ℕ) (upper : Bool) (mark : q=1 ∨ q.Prime ∧ q ∉ ps) :
      avg (C q cap upper) = r/q*V*mean z cap upper + avg (E q cap upper) :=
    averaged_counted hz primes (B-A) A q cap upper mark
  have marks (q : ℕ) (hq : q ∈ P) : q=1 ∨ q.Prime ∧ q ∉ ps := by
    obtain ⟨prime, lo, _⟩ := mem_markedPrimes.mp hq
    exact .inr ⟨prime,fun inList => ((primes.complete q).mp inList).2.2.not_ge lo⟩
  change avg (fun c => 0.896*C 1 baseCap false c -
      ∑ p ∈ P, markWeight L p * C p (markCap p) true c) =
    (r*V)*harmonicAt n baseCap markCap + avg (fun c => 0.896*E 1 baseCap false c -
      ∑ p ∈ P, markWeight L p * E p (markCap p) true c)
  dsimp only [avg]
  rw [average_sub, average_sub, average_sum primes.normalized, average_sum primes.normalized,
    average_mul, average_mul]
  simp_rw [average_mul]
  change 0.896*avg (C 1 baseCap false) -
      ∑ p ∈ P, markWeight L p * avg (C p (markCap p) true) =
    r*V*harmonicAt n baseCap markCap + (0.896*avg (E 1 baseCap false) -
      ∑ p ∈ P, markWeight L p * avg (E p (markCap p) true))
  rw [avgForm 1 _ false (.inl rfl)]
  have expandMarks :
      (∑ p ∈ P, markWeight L p * avg (C p (markCap p) true)) =
        (r*V)*(∑ p ∈ P, markCharge L p * mean z (markCap p) true) +
        ∑ p ∈ P, markWeight L p * avg (E p (markCap p) true) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    rw [avgForm p _ true (marks p hp)]
    unfold markWeight markCharge
    ring
  rw [expandMarks]
  unfold harmonicAt
  simp only [Nat.cast_one, div_one]
  change _ = r*V*(0.896*mean z baseCap false -
      ∑ p ∈ P, markCharge L p * mean z (markCap p) true) + _
  ring

theorem combined_average {n A B : ℕ} (hz : 3 ≤ cutoff n) :
    let ps := primesBelow (cutoff n)
    average EulerScoreLaw.law ps (combined n A B) =
      ((halfRadius (B-A):ℝ)*Volume.sieveVolume (cutoff n)) *
        normalizedMain n (markedPrimes (logReference n)) +
      average EulerScoreLaw.law ps (signedRemainder n A B) :=
  combined_average_at hz (base (logReference n)) (marked (logReference n))

#print axioms combined_at_le
#print axioms combined_average_at
#print axioms combined_le
#print axioms combined_average

end
end OppermannP2.ScoreSievePhysical
