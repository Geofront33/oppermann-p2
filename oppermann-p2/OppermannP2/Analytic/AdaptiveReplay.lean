import OppermannP2.Analytic.AdaptiveCoefficients
import OppermannP2.HalfTable

/-! Replay the actual adaptive sieve using any legal orders. A certificate
may supply only the choices reached from a requested row. Unspecified or
invalid choices default to the order-zero upper or the zero lower sieve. -/

namespace OppermannP2.AdaptiveReplay

open Finset LegendreP2 DyadicRosserSchedule BlockSieve Rosser.Groups
open Rosser (SieveStep)
open AdaptiveBracket AdaptiveSupport AdaptiveWords

open scoped Classical

/-- Choice proposals indexed by prime score, direction and residual level. -/
abbrev Orders := ℕ → Bool → ℕ → Option ℕ

/-- The first choice is kept only if the truncated polynomial fits the
level and has the intended Bonferroni sign. -/
def choose (orders : Orders) (v : ℕ) (up : Bool) (j : ℕ) : Option ℕ :=
  match orders v up j with
  | some order =>
      if order < 18 && order*v ≤ j && up == (order%2 == 0) then some order
      else if up then some 0 else none
  | none => if up then some 0 else none

theorem choose_sound (orders : Orders) (v : ℕ) (up : Bool) (j : ℕ) :
    match choose orders v up j with
    | none => up = false
    | some order => validOrder up order ∧ order*v ≤ j ∧ order < 18 := by
  have fallback : match (if up then some (0:ℕ) else none) with
    | none => up = false
    | some order => validOrder up order ∧ order*v ≤ j ∧ order < 18 := by
    cases up <;> simp [validOrder]
  unfold choose
  cases h : orders v up j with
  | none => exact fallback
  | some order =>
      by_cases valid : order < 18 && order*v ≤ j && up == (order%2 == 0)
      · simp only [ite_eq_left valid]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at valid
        exact ⟨valid.2,valid.1.2,valid.1.1⟩
      · simpa only [ite_eq_right valid] using fallback

noncomputable def primePrefix (v : ℕ) : Finset ℕ :=
  ((schedule (fun _ _ => false) v).map SieveStep.prime).toFinset

private theorem mem_prefix {p v : ℕ} :
    p ∈ primePrefix v ↔ p.Prime ∧ CompletePrimes.score p ≤ v := by
  rw [primePrefix, List.mem_toFinset]
  exact member

private theorem prefix_zero : primePrefix 0 = ∅ := by simp [primePrefix, schedule]

private theorem prefix_succ (v : ℕ) : primePrefix (v+1) = primePrefix v ∪ bucket (v+1) := by
  ext p
  simp only [mem_prefix, mem_union, in_bucket (Nat.succ_pos v)]
  constructor
  · rintro ⟨prime, score⟩
    rcases Nat.eq_or_lt_of_le score with eq | lt
    · exact Or.inr ⟨prime, eq⟩
    · exact Or.inl ⟨prime, Nat.lt_succ_iff.mp lt⟩
  · rintro (⟨prime, score⟩ | ⟨prime, score⟩) <;> exact ⟨prime, by omega⟩

theorem prefix_disjoint (v : ℕ) : Disjoint (primePrefix v) (bucket (v+1)) := by
  apply disjoint_left.mpr
  intro p hp hb
  have h := (mem_prefix.mp hp).2
  have diff := (in_bucket (Nat.succ_pos v)).mp hb
  omega

/-- Score cutoffs above the exceptional prime endpoint at score four
are exactly the open prime sets used in the actual half-window. -/
theorem prefix_eq_primesBelow {v : ℕ} (hv : 4 < v) :
    primePrefix v = Nat.primesBelow ⌈DyadicPrimeMass.boundary v⌉₊ := by
  ext p
  rw [mem_prefix, Nat.mem_primesBelow, Nat.lt_ceil]
  conv_rhs => rw [and_comm]
  apply and_congr_right
  intro prime
  rw [score_iff prime.pos]
  have boundary_power : (DyadicPrimeMass.boundary v)^4 = ((2:ℕ)^v : ℕ) := by
    unfold DyadicPrimeMass.boundary
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    push_cast
    rw [show (v:ℝ)/4*4=v by ring, Real.rpow_natCast]
  have positive : 0 < DyadicPrimeMass.boundary v := Real.rpow_pos_of_pos (by norm_num) _
  constructor
  · intro bound
    have dle : ((p:ℝ)^4) ≤ (DyadicPrimeMass.boundary v)^4 := by
      rw [boundary_power]
      exact_mod_cast bound
    have lt : ((p:ℝ)^4) < (DyadicPrimeMass.boundary v)^4 := lt_of_le_of_ne dle (fun eq => by
      rw [boundary_power] at eq
      have pe := (prime_endpoint prime (by exact_mod_cast eq)).2
      omega)
    exact (pow_lt_pow_iff_left₀ (Nat.cast_nonneg _) positive.le (by decide : (4:ℕ) ≠ 0)).mp lt
  · intro lt
    have h := pow_lt_pow_left₀ lt (Nat.cast_nonneg p) (by decide : (4:ℕ) ≠ 0)
    rw [boundary_power] at h
    exact_mod_cast h.le

private theorem empty_of_zero (root : ExplicitPrimeEstimates.ThetaRoot) {v : ℕ} (hv : 0 < v)
    (cap : v ≤ 248) (zero : (packet v).ell 1 = 0) : bucket v = ∅ := by
  have bound := (AdaptiveCoefficients.packet_sound root cap).coeff 1 (by decide)
  rw [zero] at bound
  have coeff_nonneg : 0 ≤ coeff (bucket v) 1 := sum_nonneg (fun _ _ => by positivity)
  change coeff (bucket v) 1 ≤ value 0 at bound
  have closed : coeff (bucket v) 1 = 0 := le_antisymm (by simpa [value] using bound) coeff_nonneg
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have member : {p} ∈ (bucket v).powersetCard 1 := by simp [mem_powersetCard, hp]
  have lower : ((divisor ({p} : Finset ℕ) : ℕ):ℝ)⁻¹ ≤ coeff (bucket v) 1 :=
    single_le_sum (f := fun S : Finset ℕ => ((divisor S : ℕ):ℝ)⁻¹) (fun _ _ => by positivity) member
  have pos : 0 < ((divisor ({p} : Finset ℕ) : ℕ):ℝ)⁻¹ := by
    have pp := ((in_bucket hv).mp hp).1.pos
    simp only [divisor, prod_singleton]
    exact inv_pos.mpr (Nat.cast_pos.mpr pp)
  linarith only [closed, pos, lower]

/-- The conceptual signed support of each chosen row. This finite set is
used for correctness, while the certificate evaluates only integer words. -/
noncomputable def rows (orders : Orders) : ℕ → Bool → ℕ → Finset (Finset ℕ)
  | 0 => fun _ _ => {∅}
  | v+1 =>
      if (packet (v+1)).ell 1 = 0 then rows orders v
      else chosenUpdate (bucket (v+1)) (v+1) (rows orders v) (choose orders (v+1))

/-- Integer relative-error step. The lower sentinel has error one. -/
def stepError (orders : Orders) (v : ℕ) (prev : Bool → ℕ → ℕ) (up : Bool) (j : ℕ) : ℕ :=
  let c := packet v
  if c.ell 1 = 0 then prev up j else
    match choose orders v up j with
    | none => unit
    | some order => errorWord c.ell prev c.rho (c.fail (order+1)) v up j order

def error (orders : Orders) : ℕ → Bool → ℕ → ℕ
  | 0 => fun _ _ => 0
  | v+1 => stepError orders (v+1) (error orders v)

theorem brackets (root : ExplicitPrimeEstimates.ThetaRoot) (orders : Orders) {v : ℕ} (cap : v ≤ 248) :
    Brackets (primePrefix v) (rows orders v) := by
  induction v with
  | zero =>
      rw [prefix_zero]
      exact initial_brackets
  | succ v ih =>
      have prev := ih (by omega)
      rw [rows, prefix_succ v]
      split_ifs with zero
      · simpa only [empty_of_zero root (Nat.succ_pos _) cap zero, union_empty] using prev
      · apply chosenUpdate_sound (prefix_disjoint v)
          (fun _ h => (mem_prefix.mp h).1) (fun _ h => ((in_bucket (Nat.succ_pos v)).mp h).1)
          (fun _ h => ((in_bucket (Nat.succ_pos v)).mp h).2) prev
        intro b j
        have spec := choose_sound orders (v+1) b j
        cases h : choose orders (v+1) b j with
        | none => simpa only [h] using spec
        | some order =>
            rw [h] at spec
            exact ⟨spec.1,spec.2.1⟩

/-- The directed integer replay bounds the actual harmonic error in
every score row. This theorem leaves the chosen orders free. -/
theorem error_sound (root : ExplicitPrimeEstimates.ThetaRoot) (orders : Orders) {v : ℕ} (cap : v ≤ 248)
    (up : Bool) (j : ℕ) :
    direction up * (AdaptiveSupport.harmonic (rows orders v up j) - V (primePrefix v)) ≤
      V (primePrefix v) * value (error orders v up j) := by
  induction v generalizing up j with
  | zero => simp [prefix_zero, rows, error, value, AdaptiveSupport.harmonic, divisor, V]
  | succ v ih =>
      have old := brackets root orders (show v ≤ 248 by omega)
      rw [rows, error, stepError, prefix_succ v]
      by_cases zero : (packet (v+1)).ell 1 = 0
      · simp only [ite_eq_left zero, empty_of_zero root (Nat.succ_pos _) cap zero, union_empty]
        exact ih (by omega) up j
      · simp only [ite_eq_right zero]
        have spec := choose_sound orders (v+1) up j
        cases selected : choose orders (v+1) up j with
        | none =>
            have down : up = false := by simpa only [selected] using spec
            subst up
            simp [chosenUpdate, selected, AdaptiveSupport.harmonic, value, direction]
        | some order =>
            have valid : validOrder up order ∧ order*(v+1) ≤ j ∧ order < 18 := by
              simpa only [selected] using spec
            obtain ⟨mass, rho, failure⟩ := AdaptiveCoefficients.step_coefficients root cap valid.2.2
            simpa only [chosenUpdate, selected] using
              errorWord_sound (v := v+1) (level := j) (prefix_disjoint v)
                (fun _ h => (mem_prefix.mp h).1) (fun _ h => ((in_bucket (Nat.succ_pos v)).mp h).1)
                valid.1 old (packet (v+1)).ell (error orders v) (packet (v+1)).rho
                ((packet (v+1)).fail (order+1)) mass rho failure (ih (by omega))

private theorem stepError_congr {orders : Orders} {v j : ℕ} {up : Bool}
    {previous other : Bool → ℕ → ℕ} (agrees : ∀ b i, i ≤ j → previous b i = other b i) :
    stepError orders v previous up j = stepError orders v other up j := by
  simp only [stepError]
  split_ifs
  · exact agrees up j le_rfl
  · cases choose orders v up j with
    | none => rfl
    | some order =>
        have row : rowWord (packet v).ell previous v up j order =
            rowWord (packet v).ell other v up j order := by
          unfold rowWord
          apply sum_congr rfl
          intro i _
          rw [agrees (childDirection up i) (j-i*v) (Nat.sub_le _ _)]
        change errorWord (packet v).ell previous _ _ _ _ _ _ = errorWord (packet v).ell other _ _ _ _ _ _
        unfold errorWord
        rw [row]

/-- The array version materializes one score at a time, so a checkpoint can
be replayed without expanding the tree of dependencies of each output. -/
def advance (orders : Orders) (width start : ℕ) : ℕ → (Array ℕ × Array ℕ) → (Array ℕ × Array ℕ)
  | 0, input => input
  | steps+1, input => HalfTable.materialize width
      (stepError orders (start+steps+1) (HalfTable.read (advance orders width start steps input)))

theorem advance_sound (orders : Orders) (width start steps : ℕ) (input : Array ℕ × Array ℕ)
    (at_start : ∀ b j, j < width → HalfTable.read input b j = error orders start b j)
    (b : Bool) {j : ℕ} (in_width : j < width) :
    HalfTable.read (advance orders width start steps input) b j = error orders (start+steps) b j := by
  induction steps generalizing b j with
  | zero => simpa only [advance, Nat.add_zero] using at_start b j in_width
  | succ steps ih =>
      rw [advance, HalfTable.read_materialize _ _ _ in_width,
        show start+(steps+1) = start+steps+1 by omega, error]
      exact stepError_congr (fun up i hi => ih up (hi.trans_lt in_width))

theorem advance_zero (orders : Orders) (width steps : ℕ) (b : Bool) {j : ℕ} (in_width : j < width) :
    HalfTable.read (advance orders width 0 steps (HalfTable.materialize width (fun _ _ => 0))) b j =
      error orders steps b j := by
  have start : ∀ b i, i < width →
      HalfTable.read (HalfTable.materialize width (fun _ _ => 0)) b i = error orders 0 b i := by
    intro up i hi
    simpa only [error] using HalfTable.read_materialize width (fun _ _ => 0) up hi
  simpa only [Nat.zero_add] using advance_sound orders width 0 steps _ start b in_width

/-- Check a slice against a literal predecessor at one score. This avoids
recomputing the predecessor when the next checkpoint is read across slices. -/
def checkErrorSlice (orders : Orders) (v : ℕ) (previous output : Array ℕ × Array ℕ)
    (start length : ℕ) : Bool :=
  (List.range length).all fun i =>
    let j := start+i
    let update := stepError orders v (HalfTable.read previous)
    (HalfTable.read output false j == update false j) &&
      (HalfTable.read output true j == update true j)

theorem checkErrorSlice_sound {orders : Orders} {v start length : ℕ}
    {previous output : Array ℕ × Array ℕ} (verified : checkErrorSlice orders v previous output start length)
    (b : Bool) {j : ℕ} (lo : start ≤ j) (hi : j < start+length) :
    HalfTable.read output b j = stepError orders v (HalfTable.read previous) b j := by
  have mem : j-start ∈ List.range length := List.mem_range.mpr (by omega)
  have check := List.all_eq_true.mp verified (j-start) mem
  simp only [Bool.and_eq_true, beq_iff_eq] at check
  rw [show start+(j-start)=j by omega] at check
  cases b <;> first | exact check.1 | exact check.2

theorem error_of_checked_step {orders : Orders} {v j : ℕ}
    {previous : Array ℕ × Array ℕ} {b : Bool} {word : ℕ}
    (checked : word = stepError orders (v+1) (HalfTable.read previous) b j)
    (agrees : ∀ up i, i ≤ j → HalfTable.read previous up i = error orders v up i) :
    word = error orders (v+1) b j := by
  rw [checked, error]
  exact stepError_congr agrees

end OppermannP2.AdaptiveReplay
