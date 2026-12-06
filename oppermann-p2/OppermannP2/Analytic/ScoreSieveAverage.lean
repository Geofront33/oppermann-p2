import LegendreP2.NestedWeights
import Mathlib.Tactic.Ring

/-! Independent terminal-score choices give a sieve with one scalar pass
probability per tested prime. The prefix charges are deterministic. -/

namespace OppermannP2.ScoreSieveAverage

open scoped Classical BigOperators
open LegendreP2

noncomputable section

abbrev Law := ℕ → List (ℤ × ℝ)

private def averageAt (choices : List (ℤ × ℝ)) (f : ℤ → ℝ) : ℝ :=
  (choices.map fun entry => entry.2 * f entry.1).sum

private theorem averageAt_const {choices : List (ℤ × ℝ)}
    (mass : (choices.map Prod.snd).sum = 1) (x : ℝ) :
    averageAt choices (fun _ => x) = x := by
  unfold averageAt
  rw [List.sum_map_mul_right, mass, one_mul]

private theorem averageAt_sub (choices : List (ℤ × ℝ)) (f g : ℤ → ℝ) :
    averageAt choices (fun c => f c - g c) =
      averageAt choices f - averageAt choices g := by
  induction choices with
  | nil => simp [averageAt]
  | cons first rest ih =>
    simp only [averageAt, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem averageAt_mul (choices : List (ℤ × ℝ)) (f : ℤ → ℝ) (r : ℝ) :
    averageAt choices (fun c => r * f c) = r * averageAt choices f := by
  induction choices with
  | nil => simp [averageAt]
  | cons first rest ih =>
    simp only [averageAt, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem averageAt_le (choices : List (ℤ × ℝ)) {f g : ℤ → ℝ}
    (nonneg : ∀ entry ∈ choices, 0 ≤ entry.2)
    (le : ∀ entry ∈ choices, 0 < entry.2 → f entry.1 ≤ g entry.1) :
    averageAt choices f ≤ averageAt choices g := by
  induction choices with
  | nil => simp [averageAt]
  | cons first rest ih =>
    have head : first.2 * f first.1 ≤ first.2 * g first.1 := by
      rcases (nonneg first List.mem_cons_self).eq_or_lt with zero | positive
      · simp [← zero]
      · exact mul_le_mul_of_nonneg_left (le first List.mem_cons_self positive) positive.le
    exact add_le_add head (ih (fun c hc => nonneg c (List.mem_cons_of_mem first hc))
      (fun c hc => le c (List.mem_cons_of_mem first hc)))

def NormalizedOn (law : Law) (primes : List ℕ) : Prop :=
  ∀ p ∈ primes, ((law p).map Prod.snd).sum = 1

/-- A finite weighted average over independent choices of terminal scores.
It is used symbolically through the recursion theorem. -/
def average (law : Law) : List ℕ → ((ℕ → ℤ) → ℝ) → ℝ
  | [], f => f (fun _ => 0)
  | p :: ps, f =>
    averageAt (law p) (fun score => average law ps (fun c => f (Function.update c p score)))

theorem average_const {law : Law} {primes : List ℕ}
    (mass : NormalizedOn law primes) (r : ℝ) :
    average law primes (fun _ => r) = r := by
  induction primes with
  | nil => rfl
  | cons p ps ih =>
    have tail : NormalizedOn law ps := fun q hq => mass q (List.mem_cons_of_mem p hq)
    simp only [average, ih tail]
    exact averageAt_const (mass p List.mem_cons_self) r

theorem average_sub (law : Law) (primes : List ℕ) (f g : (ℕ → ℤ) → ℝ) :
    average law primes (fun c => f c - g c) = average law primes f - average law primes g := by
  induction primes generalizing f g with
  | nil => rfl
  | cons p ps ih =>
    simp only [average, ih, averageAt_sub]

theorem average_mul (law : Law) (primes : List ℕ) (f : (ℕ → ℤ) → ℝ) (r : ℝ) :
    average law primes (fun c => r * f c) = r * average law primes f := by
  induction primes generalizing f with
  | nil => rfl
  | cons p ps ih =>
    simp only [average, ih, averageAt_mul]

private theorem average_add (law : Law) (primes : List ℕ) (f g : (ℕ → ℤ) → ℝ) :
    average law primes (fun c => f c + g c) = average law primes f + average law primes g := by
  rw [show (fun c => f c + g c) = (fun c => f c - (-1*g c)) by funext c; ring,
    average_sub, average_mul]
  ring

theorem average_sum {ι : Type*} {law : Law} {primes : List ℕ}
    (mass : NormalizedOn law primes) (indices : Finset ι) (f : ι → (ℕ → ℤ) → ℝ) :
    average law primes (fun c => ∑ i ∈ indices, f i c) =
      ∑ i ∈ indices, average law primes (f i) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp [average_const mass]
  | @insert i rest absent ih =>
    simp only [Finset.sum_insert absent, average_add, ih]

/-- Only positive-mass score choices are needed for an inequality on
the average. Zero-weight outcomes may occur at the ends of the score grid. -/
theorem average_mono {law : Law} {primes : List ℕ} {f g : (ℕ → ℤ) → ℝ}
    (distinct : primes.Nodup)
    (nonneg : ∀ p ∈ primes, ∀ entry ∈ law p, 0 ≤ entry.2)
    (le : ∀ c, (∀ p ∈ primes, ∃ w > 0, (c p, w) ∈ law p) → f c ≤ g c) :
    average law primes f ≤ average law primes g := by
  induction primes generalizing f g with
  | nil => exact le _ (by simp)
  | cons p ps ih =>
    apply averageAt_le (law p) (nonneg p List.mem_cons_self)
    rintro ⟨score, weight⟩ entry positive
    apply ih distinct.of_cons (fun q hq => nonneg q (List.mem_cons_of_mem _ hq))
    intro c supported
    apply le
    intro q hq
    rcases List.mem_cons.mp hq with rfl | tail
    · exact ⟨weight, positive, by simpa only [Function.update_self] using entry⟩
    · have ne : q ≠ p := fun eq => (List.nodup_cons.mp distinct).1 (eq ▸ tail)
      simpa only [Function.update_of_ne ne] using supported q tail

def hard (terminal charge : ℕ → ℤ) (weight : ℕ → ℝ) (budget : ℤ)
    (tested : Bool) (primes : List ℕ) : ℝ :=
  NestedWeights.total (fun s p => s - charge p) (fun s p => terminal p < s)
    weight budget tested primes

private theorem hard_cons (terminal charge : ℕ → ℤ) (weight : ℕ → ℝ)
    (budget : ℤ) (tested : Bool) (p : ℕ) (ps : List ℕ) :
    hard terminal charge weight budget tested (p :: ps) =
      hard terminal charge weight budget tested ps -
        (if tested = true → terminal p < budget then
          weight p * hard terminal charge weight (budget - charge p) (!tested) ps else 0) := by
  unfold hard
  rw [NestedWeights.cons_eq]
  split_ifs <;> rfl

private theorem hard_congr {left right charge : ℕ → ℤ} (weight : ℕ → ℝ)
    (budget : ℤ) (tested : Bool) {primes : List ℕ}
    (same : ∀ p ∈ primes, left p = right p) :
    hard left charge weight budget tested primes = hard right charge weight budget tested primes := by
  induction primes generalizing budget tested with
  | nil => rfl
  | cons p ps ih =>
    have tail : ∀ q ∈ ps, left q = right q := fun q hq => same q (List.mem_cons_of_mem p hq)
    rw [hard_cons, hard_cons, same p List.mem_cons_self, ih _ _ tail, ih _ _ tail]

private theorem hard_update_cons (terminal charge : ℕ → ℤ) (weight : ℕ → ℝ)
    (budget score : ℤ) (tested : Bool) {p : ℕ} {ps : List ℕ} (distinct : p ∉ ps) :
    hard (Function.update terminal p score) charge weight budget tested (p :: ps) =
      hard terminal charge weight budget tested ps -
        (if tested = true → score < budget then
          weight p * hard terminal charge weight (budget - charge p) (!tested) ps else 0) := by
  have agrees (q : ℕ) (hq : q ∈ ps) : Function.update terminal p score q = terminal q :=
    Function.update_of_ne (show q ≠ p from fun eq => distinct (eq ▸ hq)) score terminal
  rw [hard_cons, Function.update_self, hard_congr weight _ _ agrees, hard_congr weight _ _ agrees]

def passProbability (law : Law) (budget : ℤ) (tested : Bool) (p : ℕ) : ℝ :=
  averageAt (law p) (fun score => if tested = true → score < budget then 1 else 0)

theorem passProbability_checked (law : Law) (budget : ℤ) (p : ℕ) :
    passProbability law budget true p =
      ((law p).map fun entry => if entry.1 < budget then entry.2 else 0).sum := by
  simp only [passProbability, averageAt, true_implies, mul_ite, mul_one, mul_zero]

theorem passProbability_unchecked {law : Law} (budget : ℤ) (p : ℕ)
    (mass : ((law p).map Prod.snd).sum = 1) : passProbability law budget false p = 1 := by
  simp only [passProbability, Bool.false_eq_true, false_implies, ite_true]
  exact averageAt_const mass 1

/-- The averaged sieve eliminates the random choices at the point where
each prime is inspected. Its remaining level is shifted by the fixed
prefix charge regardless of the sampled terminal score. -/
def soft (law : Law) (charge : ℕ → ℤ) (weight : ℕ → ℝ) :
    ℤ → Bool → List ℕ → ℝ
  | _, _, [] => 1
  | budget, tested, p :: ps =>
    soft law charge weight budget tested ps -
      weight p * passProbability law budget tested p *
        soft law charge weight (budget - charge p) (!tested) ps

theorem average_hard_eq_soft {law : Law} {primes : List ℕ}
    (distinct : primes.Nodup) (mass : NormalizedOn law primes)
    (charge : ℕ → ℤ) (weight : ℕ → ℝ) (budget : ℤ) (tested : Bool) :
    average law primes (fun terminal => hard terminal charge weight budget tested primes) =
      soft law charge weight budget tested primes := by
  induction primes generalizing budget tested with
  | nil => simp [average, hard, soft, NestedWeights.total, NestedWeights.coefficient, NestedWeights.accepted]
  | cons p ps ih =>
    have tail : NormalizedOn law ps := fun q hq => mass q (List.mem_cons_of_mem p hq)
    have hp := (List.nodup_cons.mp distinct).1
    have nd := distinct.of_cons
    let skipping (c : ℕ → ℤ) := hard c charge weight budget tested ps
    let taking (c : ℕ → ℤ) := hard c charge weight (budget - charge p) (!tested) ps
    have conditional (score : ℤ) :
        average law ps (fun c => if tested = true → score < budget then weight p * taking c else 0) =
          if tested = true → score < budget then weight p * average law ps taking else 0 := by
      split_ifs
      · exact average_mul law ps taking _
      · exact average_const tail 0
    have local_sum :
        averageAt (law p) (fun score =>
          if tested = true → score < budget then weight p * average law ps taking else 0) =
            weight p * passProbability law budget tested p * average law ps taking := by
      rw [show (fun score =>
        if tested = true → score < budget then weight p * average law ps taking else 0) =
        (fun score => (weight p * average law ps taking) *
          (if tested = true → score < budget then 1 else 0)) by
        funext score
        split_ifs <;> simp]
      rw [averageAt_mul, ← passProbability]
      ring
    calc
      _ = averageAt (law p) (fun score => average law ps
            (fun c => skipping c - if tested = true → score < budget then weight p * taking c else 0)) := by
        simp only [average, hard_update_cons _ _ _ _ _ _ hp, skipping, taking]
      _ = average law ps skipping -
          weight p * passProbability law budget tested p * average law ps taking := by
        simp only [average_sub, conditional]
        rw [averageAt_sub, averageAt_const (mass p List.mem_cons_self), local_sum]
      _ = _ := by
        dsimp only [skipping, taking, soft]
        rw [ih nd tail, ih nd tail]

/-- The product obtained from unrestricted inclusion–exclusion. -/
def density (weight : ℕ → ℝ) (primes : List ℕ) : ℝ :=
  (primes.map fun p => 1 - weight p).prod

/-- A prime either starts the first failed test or passes and leaves
the opposite parity with reduced capacity. -/
def correction (law : Law) (charge : ℕ → ℤ) (weight : ℕ → ℝ) :
    ℤ → Bool → List ℕ → ℝ
  | _, _, [] => 0
  | budget, tested, p :: ps =>
    correction law charge weight budget tested ps + weight p *
      ((1 - passProbability law budget tested p) * density weight ps +
        passProbability law budget tested p *
          correction law charge weight (budget - charge p) (!tested) ps)

theorem soft_eq_density {law : Law} (charge : ℕ → ℤ) (weight : ℕ → ℝ)
    (budget : ℤ) (tested : Bool) {primes : List ℕ} (mass : NormalizedOn law primes) :
    soft law charge weight budget tested primes = density weight primes +
      (if tested then 1 else -1) * correction law charge weight budget tested primes := by
  induction primes generalizing budget tested with
  | nil => simp [soft, density, correction]
  | cons p ps ih =>
    have rest : NormalizedOn law ps := fun q hq => mass q (List.mem_cons_of_mem p hq)
    simp only [soft, correction]
    rw [ih budget tested rest, ih (budget - charge p) (!tested) rest]
    cases tested
    · simp only [passProbability_unchecked budget p (mass p List.mem_cons_self),
        Bool.not_false, Bool.false_eq_true, reduceIte, density, List.map_cons, List.prod_cons]
      ring
    · simp only [Bool.not_true, Bool.false_eq_true, reduceIte, ite_true, density, List.map_cons, List.prod_cons]
      ring

#print axioms average_hard_eq_soft
#print axioms average_mono
#print axioms soft_eq_density

end
end OppermannP2.ScoreSieveAverage
