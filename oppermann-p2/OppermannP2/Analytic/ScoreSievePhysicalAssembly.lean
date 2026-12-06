import OppermannP2.Analytic.ScoreSievePhysicalAxes

/-! The signed remainder has one physical support for the base sieve and
all marked sieves. Partition that support before estimating any rectangle. -/

namespace OppermannP2.ScoreSievePhysicalAxes

open Real Finset TentTailCount ScoreSievePhysical ScoreSievePhysicalFootprint
open ScoreSieveDyadicBudget ScoreSieveLevels ScoreSieveScoreGeometry
open ScoreSieveFirstLayer (primesBelow)
open ScoreSieveWordMasks (bin fiberWeight mem_axes)
open LegendreP2.FullScore (Cell)
open scoped Classical

noncomputable section

def allMarks (X : ℝ) : Finset ℕ := insert 1 (markedPrimes (log X))

def markCap (X : ℝ) (p : ℕ) : ℕ := if p = 1 then base (log X) else marked (log X) p

def markChecked (p : ℕ) : Bool := decide (p ≠ 1)

def markCoefficient (X : ℝ) (p : ℕ) : ℝ := if p = 1 then 0.896 else -markWeight (log X) p

theorem unit_not_marked (X : ℝ) : 1 ∉ markedPrimes (log X) := fun h =>
  Nat.not_prime_one (mem_markedPrimes.mp h).1

structure SieveData (X : ℝ) (terminal : ℕ → ℤ) : Prop where
  log_lower : 1000 ≤ log X
  choices : ∀ q ∈ ordinarySet X, ∃ w > 0, (terminal q, w) ∈ EulerScoreLaw.law q

theorem levelAt {X : ℝ} {terminal : ℕ → ℤ} (data : SieveData X terminal) {p : ℕ}
    (hp : p ∈ allMarks X) : AxisLevel X terminal p (markCap X p) (markChecked p) where
  log_lower := data.log_lower
  valid := by
    rcases mem_insert.mp hp with h | h
    · exact Or.inl ⟨h, by simp [markCap, h]⟩
    · have different : p ≠ 1 := (mem_markedPrimes.mp h).1.ne_one
      exact Or.inr ⟨h, by simp [markCap, different]⟩
  base_mode := by simp [markChecked]
  choices := data.choices

def acceptedFamily {X : ℝ} {terminal : ℕ → ℤ} (data : SieveData X terminal)
    (key : ℕ → ℕ) (p : ℕ) : Finset PrimeAxes :=
  if hp : p ∈ allMarks X then acceptedAxes (levelAt data hp) key else ∅

def actualSource {X : ℝ} {terminal : ℕ → ℤ} (data : SieveData X terminal)
    (key : ℕ → ℕ) : Finset MarkedAxes := markedSupport (allMarks X) (acceptedFamily data key)

def actualSupport {X : ℝ} {terminal : ℕ → ℤ} (data : SieveData X terminal)
    (key : ℕ → ℕ) : Finset Cell := physicalSupport (actualSource data key)

theorem mem_actualSource {X : ℝ} {terminal : ℕ → ℤ} {data : SieveData X terminal}
    {key : ℕ → ℕ} {a : MarkedAxes} : a ∈ actualSource data key ↔
    ∃ hp : a.1 ∈ allMarks X, a.2 ∈ acceptedAxes (levelAt data hp) key := by
  rw [actualSource, mem_markedSupport]
  constructor
  · rintro ⟨hp, ha⟩
    exact ⟨hp, by simpa only [acceptedFamily, dite_eq_left hp] using ha⟩
  · rintro ⟨hp, ha⟩
    exact ⟨hp, by simpa only [acceptedFamily, dite_eq_left hp] using ha⟩

theorem actualSource_admissible {X : ℝ} {terminal : ℕ → ℤ} {data : SieveData X terminal}
    {key : ℕ → ℕ} {a : MarkedAxes} (ha : a ∈ actualSource data key) :
    Admissible (ordinarySet X) a := by
  obtain ⟨hp, h⟩ := mem_actualSource.mp ha
  exact acceptedAxes_admissible h

def axisWeight {X : ℝ} {terminal : ℕ → ℤ} (data : SieveData X terminal)
    (key : ℕ → ℕ) (a : MarkedAxes) : ℝ :=
  if hp : a.1 ∈ allMarks X then
    markCoefficient X a.1 * fiberWeight (a.2.1 ∪ a.2.2) key
      (rowCount (levelAt data hp) key (a.2.1 ∪ a.2.2)) * ((-1 : ℝ) ^ (a.2.1.card + a.2.2.card))
  else 0

def physicalWeight {X : ℝ} {terminal : ℕ → ℤ} (data : SieveData X terminal)
    (key : ℕ → ℕ) (p : Cell) : ℝ := axisWeight data key (decode (ordinarySet X) p)

theorem signed_remainder_eq_physical (n A B : ℕ) {terminal : ℕ → ℤ}
    (data : SieveData (reference n) terminal) (key : ℕ → ℕ) :
    signedRemainder n A B terminal =
    ∑ p ∈ actualSupport data key, physicalWeight data key p *
      ScoreSieveOddTent.discrepancy (B - A) A (p.1 * p.2) := by
  let X := reference n
  let E (p : ℕ) := ScoreSieveHardExpansion.remainder (B - A) A p terminal EulerScoreLaw.charge
    (markCap X p : ℤ) (markChecked p) (primesBelow (cutoff n))
  have expandMark (p : ℕ) (hp : p ∈ allMarks X) :
      markCoefficient X p * E p = ∑ a ∈ acceptedFamily data key p,
        axisWeight data key (p, a) *
          ScoreSieveOddTent.discrepancy (B - A) A ((encode (p, a)).1 * (encode (p, a)).2) := by
    rw [show E p = _ from remainder_eq_accepted_axes (B - A) A (levelAt data hp) key,
      acceptedFamily, dite_eq_left hp, mul_sum]
    have hp' : p ∈ allMarks (reference n) := hp
    exact sum_congr rfl fun a _ => by simp only [axisWeight, dite_eq_left hp', mul_assoc, X]
  calc
    _ = ∑ p ∈ allMarks X, markCoefficient X p * E p := by
      simp only [allMarks, sum_insert (unit_not_marked X)]
      unfold signedRemainder
      have atUnit : markCoefficient X 1 * E 1 = 0.896 *
          ScoreSieveHardExpansion.remainder (B - A) A 1 terminal EulerScoreLaw.charge
            (base (log X) : ℤ) false (primesBelow (cutoff n)) := by
        simp [E, markCap, markChecked, markCoefficient]
      have negTerm : (∑ p ∈ markedPrimes (log X), markCoefficient X p * E p) =
          -(∑ p ∈ markedPrimes (log X), markWeight (log X) p *
            ScoreSieveHardExpansion.remainder (B - A) A p terminal EulerScoreLaw.charge
              (marked (log X) p : ℤ) true (primesBelow (cutoff n))) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro p hp
        have different : p ≠ 1 := (mem_markedPrimes.mp hp).1.ne_one
        simp [E, markCap, markChecked, markCoefficient, different]
      rw [negTerm, atUnit, sub_eq_add_neg]
    _ = ∑ a ∈ actualSource data key, axisWeight data key a *
        ScoreSieveOddTent.discrepancy (B - A) A ((encode a).1 * (encode a).2) := by
      unfold actualSource
      rw [sum_markedSupport]
      exact sum_congr rfl expandMark
    _ = _ := by
      unfold actualSupport physicalWeight
      rw [← sum_physicalSupport _ (fun _ => actualSource_admissible) (fun _ h => (mem_ordinarySet.mp h).1)
        (fun a => axisWeight data key a *
          ScoreSieveOddTent.discrepancy (B - A) A ((encode a).1 * (encode a).2))]
      apply sum_congr rfl
      intro p hp
      rw [((mem_physicalSupport (fun _ => actualSource_admissible)
        (fun _ h => (mem_ordinarySet.mp h).1)).mp hp).2]

theorem actualSupport_odd {X : ℝ} {terminal : ℕ → ℤ} (data : SieveData X terminal)
    (key : ℕ → ℕ) : ∀ p ∈ actualSupport data key, Odd p.1 ∧ Odd p.2 := by
  apply physicalSupport_odd (fun _ => actualSource_admissible)
  intro q hq
  obtain ⟨prime, h3, _⟩ := mem_ordinarySet.mp hq
  exact prime.odd_iff.mpr h3

theorem actualSupport_coprime {X : ℝ} {terminal : ℕ → ℤ} {data : SieveData X terminal}
    {key : ℕ → ℕ} {p : Cell} (hp : p ∈ actualSupport data key) : p.1.Coprime p.2 := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
  obtain ⟨_, h⟩ := mem_actualSource.mp ha
  exact (encoded_coprime_iff (actualSource_admissible ha) (fun q hh => (mem_ordinarySet.mp hh).1)).mpr
    (mem_axes.mp (mem_acceptedAxes.mp h).2).2.1

theorem physicalWeight_abs_le {X : ℝ} {terminal : ℕ → ℤ} (data : SieveData X terminal)
    (key : ℕ → ℕ) (p : Cell) : |physicalWeight data key p| ≤ 1 := by
  let a := decode (ordinarySet X) p
  change |axisWeight data key a| ≤ 1
  unfold axisWeight
  split_ifs with ha
  · have markBound : |markCoefficient X a.1| ≤ 1 := by
      rcases mem_insert.mp ha with h | h
      · simp [markCoefficient, h]
        norm_num
      · have different := (mem_markedPrimes.mp h).1.ne_one
        have limits := markWeight_bounds (by linarith [data.log_lower]) h
        rw [markCoefficient, ite_eq_right different, abs_neg, abs_of_pos limits.1]
        linarith [limits.2]
    have fiberBound : 0 ≤ fiberWeight (a.2.1 ∪ a.2.2) key
        (rowCount (levelAt data ha) key (a.2.1 ∪ a.2.2)) ∧
        fiberWeight (a.2.1 ∪ a.2.2) key (rowCount (levelAt data ha) key (a.2.1 ∪ a.2.2)) ≤ 1 := by
      unfold fiberWeight
      constructor
      · exact prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
      · refine prod_le_one₀ (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) fun i _ => ?_
        have one := Nat.choose_pos (rowCount_fits (levelAt data ha) key (a.2.1 ∪ a.2.2) i)
        exact inv_le_one_of_one_le₀ (by exact_mod_cast one)
    rw [abs_mul, abs_mul, abs_of_nonneg fiberBound.1, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    exact (mul_le_mul markBound fiberBound.2 fiberBound.1 zero_le_one).trans_eq (one_mul 1)
  · simp

def ordinaryScore (a : MarkedAxes) : ℝ := ∑ q ∈ a.2.1 ∪ a.2.2, eulerCharge q

def crossedPair (X : ℝ) (p : Cell) : Prop := alpha * log X ≤ ordinaryScore (decode (ordinarySet X) p)

def tinyPair (X : ℝ) (p : Cell) : Prop :=
  min (LegendreP2.FullScore.row (dyadicIndex p)) (LegendreP2.FullScore.col (dyadicIndex p)) < X ^ (0.02 : ℝ)

def crossedSupport {X : ℝ} {terminal : ℕ → ℤ} (data : SieveData X terminal) (key : ℕ → ℕ) :
    Finset Cell := (actualSupport data key).filter fun p => crossedPair X p ∧ ¬tinyPair X p

def belowSupport {X : ℝ} {terminal : ℕ → ℤ} (data : SieveData X terminal) (key : ℕ → ℕ) :
    Finset Cell := (actualSupport data key).filter fun p => ¬crossedPair X p

def tinySupport {X : ℝ} {terminal : ℕ → ℤ} (data : SieveData X terminal) (key : ℕ → ℕ) :
    Finset Cell := (actualSupport data key).filter fun p => crossedPair X p ∧ tinyPair X p

theorem ordinaryScore_eq_word (a : MarkedAxes) : ordinaryScore a =
    scoreSum eulerCharge (primeWord (a.2.1 ∪ a.2.2)) := by
  have h := List.sum_toFinset eulerCharge (sort_nodup (a.2.1 ∪ a.2.2) (· ≥ ·))
  change (∑ q ∈ (primeWord (a.2.1 ∪ a.2.2)).toFinset, eulerCharge q) =
    scoreSum eulerCharge (primeWord (a.2.1 ∪ a.2.2)) at h
  rwa [primeWord_toFinset] at h

/-- All three classes are fixed by the actual score threshold and the
dyadic index. Their odd rectangle sums reassemble the original support. -/
theorem sum_partition {X : ℝ} {terminal : ℕ → ℤ} (data : SieveData X terminal)
    (key : ℕ → ℕ) (f : ℕ → ℕ → ℝ) :
    let crossed := crossedSupport data key
    let below := belowSupport data key
    let tiny := tinySupport data key
    let piece := fun (pairs : Finset Cell) (k : Cell) => ∑ m ∈ oddAxis k.1, ∑ c ∈ oddAxis k.2,
      if (m,c) ∈ pairs then f m c else 0
    (∑ p ∈ actualSupport data key, f p.1 p.2) =
      (∑ k ∈ occupied crossed, piece crossed k) +
      (∑ k ∈ occupied below, piece below k) + (∑ k ∈ occupied tiny, piece tiny k) := by
  dsimp only
  have odd := actualSupport_odd data key
  rw [← odd_fibres (crossedSupport data key) (fun p h => odd p (mem_filter.mp h).1) f,
    ← odd_fibres (belowSupport data key) (fun p h => odd p (mem_filter.mp h).1) f,
    ← odd_fibres (tinySupport data key) (fun p h => odd p (mem_filter.mp h).1) f]
  simp only [crossedSupport, belowSupport, tinySupport, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases h1 : crossedPair X p <;> by_cases h2 : tinyPair X p <;> simp [h1,h2]

/-- A physical fiber may replace equal keys by different primes. It must
carry the same routing shape on those actual prime factors. -/
def RoutedAxes (X : ℝ) (cap : ℕ) (a : MarkedAxes) : Prop :=
  ∃ (xs : List ℕ) (v : Pieces xs), xs.Nodup ∧
    Envelope eulerCharge (EulerScoreLaw.delta * (cap : ℝ)) xs ∧
    Route eulerCharge (alpha * log X) (EulerScoreLaw.delta * (cap : ℝ)) v ∧
    ofPieces v a.1 = a

theorem routedAxes_box {X : ℝ} (xp : 0 < X) (hL : 1000 ≤ log X) {a : MarkedAxes} {cap : ℕ}
    (adm : Admissible (ordinarySet X) a) (level : ValidLevel X a.1 cap)
    (route : RoutedAxes X cap a) :
    Footprint X {dyadicIndex (encode a)} ∧
      (alpha * log X ≤ ordinaryScore a →
        X ^ physicalAlpha / 2 ≤ LegendreP2.FullScore.row (dyadicIndex (encode a))) := by
  obtain ⟨xs, v, nd, env, hv, heq⟩ := route
  have adm' : Admissible (ordinarySet X) (ofPieces v a.1) := heq ▸ adm
  have hO (q : ℕ) (hq : q ∈ xs) : q ∈ ordinarySet X := by
    have hm := List.mem_toFinset.mpr hq
    rw [← ofPieces_union v a.1] at hm
    exact (mem_union.mp hm).elim (fun h => adm'.1 h) (fun h => adm'.2.1 h)
  have hscore : ordinaryScore (ofPieces v a.1) = scoreSum eulerCharge xs := by
    rw [ordinaryScore, ofPieces_union, scoreSum, List.sum_toFinset eulerCharge nd]
  obtain ⟨g, h⟩ := routed_pair_footprint xp hL v nd level hO env hv
  rw [← heq, hscore]
  exact ⟨g, h⟩

theorem actualPair_box {X : ℝ} (xp : 0 < X) {terminal : ℕ → ℤ}
    (data : SieveData X terminal) (key : ℕ → ℕ)
    (route : ∀ a ∈ actualSource data key, RoutedAxes X (markCap X a.1) a)
    {p : Cell} (hp : p ∈ actualSupport data key) :
    Footprint X {dyadicIndex p} ∧
      (crossedPair X p → X ^ physicalAlpha / 2 ≤ LegendreP2.FullScore.row (dyadicIndex p)) := by
  obtain ⟨source, enc⟩ := (mem_physicalSupport (fun _ => actualSource_admissible)
    (fun _ h => (mem_ordinarySet.mp h).1)).mp hp
  have hmark := (mem_actualSource.mp source).choose
  obtain ⟨g, h⟩ := routedAxes_box xp data.log_lower (actualSource_admissible source)
    (levelAt data hmark).valid (route _ source)
  rw [enc] at g h
  exact ⟨g, h⟩

/-- The actual occupied boxes satisfy the same footprint uniformly across
the base and marked levels. Both crossed classes inherit the row floor. -/
theorem occupied_classes {X : ℝ} (xp : 0 < X) {terminal : ℕ → ℤ}
    (data : SieveData X terminal) (key : ℕ → ℕ)
    (route : ∀ a ∈ actualSource data key, RoutedAxes X (markCap X a.1) a) :
    let C := occupied (crossedSupport data key)
    let B := occupied (belowSupport data key)
    let T := occupied (tinySupport data key)
    Footprint X C ∧ Footprint X B ∧ Footprint X T ∧
    (∀ k ∈ C, X ^ physicalAlpha / 2 ≤ LegendreP2.FullScore.row k) ∧
    (∀ k ∈ T, X ^ physicalAlpha / 2 ≤ LegendreP2.FullScore.row k) ∧
    (∀ k ∈ T, min (LegendreP2.FullScore.row k) (LegendreP2.FullScore.col k) < X ^ (0.02 : ℝ)) := by
  dsimp only
  have g {p : Cell} (hp : p ∈ actualSupport data key) := actualPair_box xp data key route hp
  refine ⟨occupied_footprint (fun p hp => (g (mem_filter.mp hp).1).1),
    occupied_footprint (fun p hp => (g (mem_filter.mp hp).1).1),
    occupied_footprint (fun p hp => (g (mem_filter.mp hp).1).1), ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
    obtain ⟨ha, hc, _⟩ := mem_filter.mp hp
    exact (g ha).2 hc
  · intro k hk
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
    obtain ⟨ha, hc, _⟩ := mem_filter.mp hp
    exact (g ha).2 hc
  · intro k hk
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
    exact (mem_filter.mp hp).2.2

theorem tinySupport_bound {span origin : ℕ} (wide : 2 ≤ span)
    {X : ℝ} (xp : 0 < X) (lo : X / 2 ≤ origin) {terminal : ℕ → ℤ}
    (height : 1430 ≤ log X) (data : SieveData X terminal) (key : ℕ → ℕ)
    (footprint : Footprint X (occupied (tinySupport data key))) {k : Cell}
    (hk : k ∈ occupied (tinySupport data key)) :
    |∑ m ∈ oddAxis k.1, ∑ c ∈ oddAxis k.2, if (m,c) ∈ tinySupport data key then
      physicalWeight data key (m,c) * ScoreSieveOddTent.discrepancy span origin (m*c) else 0| ≤
    LegendreP2.FullScore.area k := by
  let w (m c : ℕ) := if (m,c) ∈ tinySupport data key then physicalWeight data key (m,c) else 0
  have h (m c : ℕ) : |w m c| ≤ 1 := by
    unfold w
    split_ifs
    · exact physicalWeight_abs_le data key (m,c)
    · simp
  have eq (m c : ℕ) : (if m.Coprime c then w m c *
      ScoreSieveOddTent.discrepancy span origin (m*c) else 0) =
      if (m,c) ∈ tinySupport data key then physicalWeight data key (m,c) *
        ScoreSieveOddTent.discrepancy span origin (m*c) else 0 := by
    by_cases hs : (m,c) ∈ tinySupport data key
    · simp [w, hs, actualSupport_coprime (mem_filter.mp hs).1]
    · simp [w, hs]
  have bound := tiny_box wide xp height lo footprint hk
    (fun _ hm => (mem_filter.mp hm).1) (fun _ hm => (mem_filter.mp hm).1)
    (fun _ hm => (mem_oddAxis.mp hm).2) (fun _ hm => (mem_oddAxis.mp hm).2)
    w (fun m _ c _ => h m c)
  simpa only [eq, oddAxis] using bound

end

end OppermannP2.ScoreSievePhysicalAxes
