import OppermannP2.Analytic.AdaptiveD9VariableOrders

/-! D8 order choices restrict every occupied score block of a
supported modulus. Check one bound per order run without replaying
any support row. -/

namespace OppermannP2.D8OrderSupportShape

open Finset LegendreP2 DyadicRosserSchedule
open AdaptiveReplay AdaptiveSupport AdaptivePackedMasks
open private proposalFrom from OppermannP2.Analytic.AdaptivePackedMasks
open private layer from OppermannP2.Analytic.AdaptiveSupport

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- A nonzero order admits one extra prime score after an allowance. -/
def allowance (penalty16 : Bool) : ℕ := if penalty16 then 16 else 22

private def slackFrom (v H : ℕ) : List Run → ℕ → Bool
  | [], _ => true
  | r :: rest, first =>
      (match r.proposal with
        | none => true
        | some o => o == 0 || (o + 1) * v ≤ first + H) &&
      slackFrom v H rest (first + r.length)

private theorem proposal_slack {v H : ℕ} {runs : List Run} {first j o : ℕ}
    (checked : slackFrom v H runs first = true) (inside : first ≤ j)
    (selected : proposalFrom runs first j = some o) (opos : 0 < o) :
    (o + 1) * v ≤ j + H := by
  induction runs generalizing first with
  | nil => simp [proposalFrom] at selected
  | cons r rest ih =>
    simp only [slackFrom, Bool.and_eq_true] at checked
    by_cases h : j < first + r.length
    · simp only [proposalFrom, ite_eq_left h] at selected
      rw [selected] at checked
      have bound := checked.1
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at bound
      exact (bound.resolve_left (Nat.ne_of_gt opos)).trans (Nat.add_le_add_right inside H)
    · simp only [proposalFrom, ite_eq_right h] at selected
      exact ih checked.2 (Nat.le_of_not_gt h) selected

private theorem checked_pair_runs : ∀ b : Bool, ∀ v : Fin 280, ∀ up : Bool,
    slackFrom (v.val + 1) (allowance b)
      (AdaptiveD9VariableOrders.Pair.plan b (v.val + 1) up) 0 = true := by
  decide +kernel

/-- Both archived order banks fit their uniform extra-factor allowance. -/
theorem pair_order_slack (b : Bool) {v : ℕ} (lo : 0 < v) (hi : v ≤ 280)
    {up : Bool} {j o : ℕ} (selected : choose (AdaptiveD9VariableOrders.Pair.orders b) v up j = some o)
    (opos : 0 < o) : (o + 1) * v ≤ j + allowance b := by
  have check := checked_pair_runs b ⟨v-1, by omega⟩ up
  rw [Nat.sub_add_cancel (by omega : 1 ≤ v)] at check
  change choose (ordersFromRuns (AdaptiveD9VariableOrders.Pair.plan b)) v up j = some o at selected
  let proposed := proposalFrom (AdaptiveD9VariableOrders.Pair.plan b v up) 0 j
  change choose (fun _ _ _ => proposed) v up j = some o at selected
  have proposal : proposed = some o := by
    cases h : proposed with
    | none => cases up <;> simp [AdaptiveReplay.choose, h] at selected; omega
    | some order =>
      by_cases valid : order < 18 && order*v ≤ j && up == (order%2 == 0)
      · simpa [AdaptiveReplay.choose, h, valid] using selected
      · simp only [AdaptiveReplay.choose, h, ite_eq_right valid] at selected
        cases up <;> simp at selected; omega
  exact proposal_slack check (Nat.zero_le _) proposal opos

/-- At each occupied score, one extra copy fits after all factors
of that score or larger have been paid. -/
def Shape (H j : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, CompletePrimes.score p +
    ∑ q ∈ S.filter (fun q => CompletePrimes.score p ≤ CompletePrimes.score q),
      CompletePrimes.score q ≤ j + H

private theorem supported_shape (orders : Orders) (H cap : ℕ)
    (choice : ∀ {v j o : ℕ} {up : Bool}, 0 < v → v ≤ cap →
      choose orders v up j = some o → 0 < o → (o+1)*v ≤ j+H)
    {v : ℕ} (reach : v ≤ cap) {up : Bool} {j : ℕ} {S : Finset ℕ}
    (mem : S ∈ rows orders v up j) :
    (∀ p ∈ S, CompletePrimes.score p ≤ v) ∧
    (∑ p ∈ S, CompletePrimes.score p) ≤ j ∧ Shape H j S := by
  induction v generalizing up j S with
  | zero =>
    have eq : S = ∅ := by simpa [rows] using mem
    subst S
    simp [Shape]
  | succ v ih =>
    rw [rows] at mem
    split_ifs at mem
    · obtain ⟨bound, level, shape⟩ := ih (by omega) mem
      exact ⟨fun p hp => (bound p hp).trans (Nat.le_succ _), level, shape⟩
    · unfold chosenUpdate at mem
      cases h : choose orders (v+1) up j with
      | none => simp [h] at mem
      | some order =>
        simp only [h, updateSupport] at mem
        obtain ⟨i, hi, hiS⟩ := mem_biUnion.mp mem
        obtain ⟨new, hn, hnS⟩ := mem_biUnion.mp hiS
        obtain ⟨old, ho, rfl⟩ := mem_image.mp hnS
        obtain ⟨oldBound, oldLevel, oldShape⟩ := ih (by omega) ho
        have hb (p : ℕ) (hp : p ∈ new) : CompletePrimes.score p = v+1 :=
          ((in_bucket (Nat.succ_pos v)).mp ((mem_powersetCard.mp hn).1 hp)).2
        have dis : Disjoint new old := disjoint_left.mpr fun p hn' ho' => by
          have a := hb p hn'
          have b := oldBound p ho'
          omega
        have hi' : i ≤ order := by simpa using mem_range.mp hi
        have spec := choose_sound orders (v+1) up j
        rw [h] at spec
        have fits : i*(v+1) ≤ j := (Nat.mul_le_mul_right _ hi').trans spec.2.1
        have newSum : ∑ p ∈ new, CompletePrimes.score p = i*(v+1) := by
          rw [sum_congr rfl hb, sum_const, nsmul_eq_mul, (mem_powersetCard.mp hn).2]
          rfl
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          rcases mem_union.mp hp with hn' | ho'
          · exact (hb p hn').le
          · exact (oldBound p ho').trans (Nat.le_succ _)
        · rw [sum_union dis, newSum]
          omega
        · intro p hp
          rcases mem_union.mp hp with hn' | ho'
          · rw [hb p hn']
            have filtered : (new ∪ old).filter (fun q => v+1 ≤ CompletePrimes.score q) = new := by
              ext q
              simp only [mem_filter, mem_union]
              constructor
              · rintro ⟨hq | hq, bound⟩
                · exact hq
                · have := oldBound q hq
                  omega
              · intro hq
                exact ⟨Or.inl hq, (hb q hq).ge⟩
            rw [filtered, newSum]
            have ipos : 0 < i := (mem_powersetCard.mp hn).2 ▸ card_pos.mpr ⟨p, hn'⟩
            have oslack := choice (Nat.succ_pos v) reach h (ipos.trans_le hi')
            calc
              v+1 + i*(v+1) = (i+1)*(v+1) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
              _ ≤ (order+1)*(v+1) := Nat.mul_le_mul_right _ (Nat.succ_le_succ hi')
              _ ≤ j+H := oslack
          · let test := fun q => CompletePrimes.score p ≤ CompletePrimes.score q
            change CompletePrimes.score p + ∑ q ∈ (new ∪ old).filter test,
              CompletePrimes.score q ≤ j + H
            have filtered : (new ∪ old).filter test = new ∪ old.filter test := by
              ext q
              simp only [mem_filter, mem_union]
              constructor
              · rintro ⟨hq | hq, htest⟩
                · exact Or.inl hq
                · exact Or.inr ⟨hq, htest⟩
              · rintro (hq | ⟨hq, htest⟩)
                · exact ⟨Or.inl hq, by dsimp [test]; rw [hb q hq]; exact (oldBound p ho').trans (Nat.le_succ _)⟩
                · exact ⟨Or.inr hq, htest⟩
            rw [filtered, sum_union (dis.mono_right (filter_subset _ _)), newSum]
            have bound := oldShape p ho'
            change CompletePrimes.score p + ∑ q ∈ old.filter test, CompletePrimes.score q ≤ j-i*(v+1)+H at bound
            omega

/-- The geometric restriction holds throughout both archived D8 supports. -/
theorem pair_shape (b : Bool) {v : ℕ} (cap : v ≤ 280) {up : Bool} {j : ℕ} {S : Finset ℕ}
    (member : S ∈ rows (AdaptiveD9VariableOrders.Pair.orders b) v up j) : Shape (allowance b) j S :=
  (supported_shape (AdaptiveD9VariableOrders.Pair.orders b) (allowance b) 280
    (fun hv hc hs hp => pair_order_slack b hv hc hs hp) cap member).2.2

/-- The extra score is paid by the total deficit and strictly
smaller score blocks. Tied scores do not contribute to this allowance. -/
theorem Shape.deficit {H j : ℕ} {S : Finset ℕ} (shape : Shape H j S)
    {p : ℕ} (mem : p ∈ S) :
    CompletePrimes.score p ≤
      (j - ∑ q ∈ S, CompletePrimes.score q) + H +
        ∑ q ∈ S.filter (fun q => CompletePrimes.score q < CompletePrimes.score p),
          CompletePrimes.score q := by
  have split := sum_filter_add_sum_filter_not S
    (fun q => CompletePrimes.score p ≤ CompletePrimes.score q) CompletePrimes.score
  simp only [not_le] at split
  have bound := shape p mem
  omega

/-- A binary modulus shell bounds the total score deficit.
This estimate uses no computed support profile. -/
theorem deficit_le_of_pow_le_divisor {S : Finset ℕ} {j r : ℕ}
    (positive : ∀ p ∈ S, 0 < p) (box : 2^r ≤ BlockSieve.divisor S) :
    j - ∑ q ∈ S, CompletePrimes.score q ≤ j - 4*r := by
  have powers : (BlockSieve.divisor S)^4 ≤ 2^(∑ q ∈ S, CompletePrimes.score q) := by
    unfold BlockSieve.divisor
    rw [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun p hp => (score_iff (positive p hp)).mp le_rfl)
  have lower : 2^(4*r) ≤ 2^(∑ q ∈ S, CompletePrimes.score q) := by
    rw [Nat.mul_comm, Nat.pow_mul]
    exact (Nat.pow_le_pow_left box 4).trans powers
  have low := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp lower
  omega

/-- In the kth tail shell, a supported modulus has a prime score at
most 4k plus the order allowance, provided it is nonempty. -/
theorem small_factor_in_tail (b : Bool) {v j B k : ℕ} (cap : v ≤ 280)
    (hk : k ≤ B) (level : j ≤ 4*B) {up : Bool} {S : Finset ℕ}
    (member : S ∈ rows (AdaptiveD9VariableOrders.Pair.orders b) v up j)
    (positive : ∀ p ∈ S, 0 < p) (nonempty : S.Nonempty)
    (box : 2^(B-k) ≤ BlockSieve.divisor S) :
    ∃ p ∈ S, CompletePrimes.score p ≤ 4*k + allowance b := by
  obtain ⟨p, hp, least⟩ := exists_min_image S CompletePrimes.score nonempty
  have empty : S.filter (fun q => CompletePrimes.score q < CompletePrimes.score p) = ∅ :=
    filter_eq_empty_iff.mpr (fun _ hq => not_lt_of_ge (least _ hq))
  have shaped := (pair_shape b cap member).deficit hp
  rw [empty, sum_empty, Nat.add_zero] at shaped
  have deficit := deficit_le_of_pow_le_divisor (j := j) positive box
  refine ⟨p, hp, ?_⟩
  omega

/-! A common support envelope needs only the exact small-prime prefix. -/

private def allowed (H v : ℕ) (up : Bool) (j : ℕ) : Finset ℕ :=
  (range 18).filter fun o => o*v ≤ j ∧ up = (o % 2 == 0) ∧
    (o = 0 ∨ (o+1)*v ≤ j+H)

/-- Largest possible order under the extra-score restriction. An empty
lower support remains the sentinel. -/
def maximalOrder (H v : ℕ) (up : Bool) (j : ℕ) : Option ℕ :=
  if h : (allowed H v up j).Nonempty then some ((allowed H v up j).max' h) else none

/-- The bound before adjusting the order's parity. -/
def orderCapacity (H v j : ℕ) : ℕ :=
  min 17 (min (j/v) ((j+H)/v-1))

private theorem allowed_iff {H v j o : ℕ} {up : Bool} (hv : 0 < v) :
    o ∈ allowed H v up j ↔ o ≤ orderCapacity H v j ∧ up = (o%2 == 0) := by
  simp only [allowed, mem_filter, mem_range, orderCapacity, le_min_iff]
  constructor
  · rintro ⟨hi, fit, parity, hz | reserve⟩
    · subst o
      simp only [Nat.zero_le, true_and]
      exact parity
    · have h := (Nat.le_div_iff_mul_le hv).mpr reserve
      exact ⟨⟨by omega, (Nat.le_div_iff_mul_le hv).mpr fit, by omega⟩, parity⟩
  · rintro ⟨⟨hi, fit, room⟩, parity⟩
    refine ⟨by omega, (Nat.le_div_iff_mul_le hv).mp fit, parity, ?_⟩
    by_cases hz : o = 0
    · exact Or.inl hz
    · exact Or.inr ((Nat.le_div_iff_mul_le hv).mp (by omega : o+1 ≤ (j+H)/v))

/-- Compute the universal order by division and one parity adjustment. -/
def fastOrder (H v : ℕ) (up : Bool) (j : ℕ) : Option ℕ :=
  let cap := orderCapacity H v j
  if up then some (cap-cap%2)
  else if cap = 0 then none else some (cap-(1-cap%2))

/-- The closed formula computes precisely the largest admissible order. -/
theorem maximalOrder_eq_fastOrder {H v j : ℕ} (hv : 0 < v) (up : Bool) :
    maximalOrder H v up j = fastOrder H v up j := by
  let cap := orderCapacity H v j
  have parity : cap%2 < 2 := Nat.mod_lt _ (by decide)
  have best (m : ℕ) (member : m ∈ allowed H v up j)
      (top : ∀ o ∈ allowed H v up j, o ≤ m) :
      maximalOrder H v up j = some m := by
    have live : (allowed H v up j).Nonempty := ⟨m, member⟩
    rw [maximalOrder, dite_eq_left live]
    exact congrArg some (le_antisymm
      (top _ (max'_mem _ live)) (le_max' _ _ member))
  cases up with
  | false =>
    change maximalOrder H v false j = if cap = 0 then none else some (cap-(1-cap%2))
    by_cases zero : cap = 0
    · rw [ite_eq_left zero, maximalOrder, dite_eq_right]
      intro live
      obtain ⟨n, member⟩ := live
      have a := (allowed_iff hv).mp member
      change n ≤ cap ∧ false = (n%2 == 0) at a
      have e : n = 0 := by omega
      simp [e] at a
    · rw [ite_eq_right zero]
      apply best
      · apply (allowed_iff hv).mpr
        change cap - (1-cap%2) ≤ cap ∧ false = ((cap - (1-cap%2))%2 == 0)
        refine ⟨by omega, ?_⟩
        apply (Bool.false_eq _).mpr
        apply Bool.eq_false_iff.mpr
        intro he
        have even : (cap-(1-cap%2))%2 = 0 := beq_iff_eq.mp he
        omega
      · intro o ho
        obtain ⟨h, eo⟩ := (allowed_iff hv).mp ho
        change o ≤ cap at h
        have odd : o%2 ≠ 0 := by
          intro he
          simp [he] at eo
        omega
  | true =>
    change maximalOrder H v true j = some (cap-cap%2)
    apply best
    · apply (allowed_iff hv).mpr
      change cap-cap%2 ≤ cap ∧ true = ((cap-cap%2)%2 == 0)
      simp only [Bool.true_eq, beq_iff_eq]
      omega
    · intro o ho
      obtain ⟨h, eo⟩ := (allowed_iff hv).mp ho
      change o ≤ cap at h
      simp only [Bool.true_eq, beq_iff_eq] at eo
      omega

/-- Preserve the specified small-prime exactThrough. Above it the support
majorant depends only on the allowance, not the order archive. -/
def envelopeOrders (b : Bool) (exactThrough : ℕ) : Orders :=
  fun v up j =>
    if v ≤ exactThrough then AdaptiveD9VariableOrders.Pair.orders b v up j
    else fastOrder (allowance b) v up j

private theorem dominates_order (b : Bool) (exactThrough : ℕ) {v : ℕ}
    (lo : 0 < v) (hi : v ≤ 280) {up : Bool} {j o : ℕ}
    (selected : choose (AdaptiveD9VariableOrders.Pair.orders b) v up j = some o) :
    ∃ m, choose (envelopeOrders b exactThrough) v up j = some m ∧ o ≤ m := by
  by_cases early : v ≤ exactThrough
  · exact ⟨o, by simpa [envelopeOrders, AdaptiveReplay.choose, early] using selected, le_rfl⟩
  have spec := choose_sound (AdaptiveD9VariableOrders.Pair.orders b) v up j
  rw [selected] at spec
  have old : o ∈ allowed (allowance b) v up j := by
    exact mem_filter.mpr ⟨mem_range.mpr spec.2.2, spec.2.1, spec.1,
      (Nat.eq_zero_or_pos o).imp id (pair_order_slack b lo hi selected)⟩
  have live : (allowed (allowance b) v up j).Nonempty := ⟨o, old⟩
  let m := (allowed (allowance b) v up j).max' live
  have legal := mem_filter.mp (max'_mem (allowed (allowance b) v up j) live)
  have fits : m < 18 && m*v ≤ j && up == (m%2 == 0) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨mem_range.mp legal.1, legal.2.1⟩, legal.2.2.1⟩
  refine ⟨m, ?_, le_max' _ _ old⟩
  unfold AdaptiveReplay.choose
  rw [show envelopeOrders b exactThrough v up j = some m by
    simp [envelopeOrders, early, ← maximalOrder_eq_fastOrder lo up, maximalOrder, live, m]]
  simp only [ite_eq_left fits]

/-- Support inclusion is enough here. Increasing a row order is not
asserted to preserve its signed harmonic value. -/
theorem pair_support_subset (b : Bool) (exactThrough : ℕ) {v : ℕ} (cap : v ≤ 280)
    (up : Bool) (j : ℕ) :
    rows (AdaptiveD9VariableOrders.Pair.orders b) v up j ⊆
      rows (envelopeOrders b exactThrough) v up j := by
  induction v generalizing up j with
  | zero => exact subset_rfl
  | succ v ih =>
    rw [rows, rows]
    split_ifs
    · exact ih (by omega) up j
    · intro S mem
      unfold chosenUpdate at mem ⊢
      cases h : choose (AdaptiveD9VariableOrders.Pair.orders b) (v+1) up j with
      | none => simp [h] at mem
      | some o =>
        obtain ⟨m, hm, large⟩ := dominates_order b exactThrough (Nat.succ_pos _) cap h
        simp only [h, updateSupport] at mem
        simp only [hm, updateSupport]
        obtain ⟨i, hi, inn⟩ := mem_biUnion.mp mem
        obtain ⟨new, hn, together⟩ := mem_biUnion.mp inn
        obtain ⟨old, ho, rfl⟩ := mem_image.mp together
        refine mem_biUnion.mpr ⟨i, mem_range.mpr ?_, mem_biUnion.mpr
          ⟨new, hn, mem_image.mpr ⟨old, ih (by omega) _ _ ho, rfl⟩⟩⟩
        have lt := mem_range.mp hi
        omega

/-- Any nonnegative profile can be paid by the common envelope. -/
theorem profile_le_envelope (b : Bool) (exactThrough : ℕ) {v : ℕ} (cap : v ≤ 280)
    (up : Bool) (j : ℕ) {weight base : ℕ → ℝ}
    (weightNN : ∀ p, 0 ≤ weight p) (baseNN : ∀ r, 0 ≤ base r) :
    profileWeight weight base j (rows (AdaptiveD9VariableOrders.Pair.orders b) v up j) ≤
      profileWeight weight base j (rows (envelopeOrders b exactThrough) v up j) := by
  unfold profileWeight
  exact sum_le_sum_of_subset_of_nonneg (pair_support_subset b exactThrough cap up j)
    (fun _ _ _ => mul_nonneg (prod_nonneg fun p _ => weightNN p) (baseNN _))

#print axioms pair_order_slack
#print axioms pair_shape
#print axioms small_factor_in_tail
#print axioms maximalOrder_eq_fastOrder
#print axioms profile_le_envelope

end OppermannP2.D8OrderSupportShape
