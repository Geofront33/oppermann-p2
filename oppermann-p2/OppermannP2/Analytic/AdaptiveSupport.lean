import OppermannP2.Analytic.AdaptiveBracket
import OppermannP2.Analytic.DeficitSupport

/-! Unsigned supports of the same polynomial used for the pointwise bracket,
and their weighted block recurrence. The empty lower polynomial has empty
support. -/

namespace OppermannP2.AdaptiveSupport

open Finset AdaptiveBracket
open LegendreP2 LegendreP2.BlockSieve

private def layer (B : Finset ℕ) (previous : Finset (Finset ℕ)) (i : ℕ) :
    Finset (Finset ℕ) :=
  (B.powersetCard i).biUnion (fun S => previous.image (S ∪ ·))

/-- The support formed from disjoint new and previous primes. -/
def updateSupport (B : Finset ℕ) (v : ℕ) (previous : Bool → ℕ → Finset (Finset ℕ))
    (up : Bool) (level order : ℕ) : Finset (Finset ℕ) :=
  (range (order+1)).biUnion fun i =>
    layer B (previous (childDirection up i) (level-i*v)) i

/-- The total unsigned weight of a family of subsets. -/
noncomputable def totalWeight (weight : ℕ → ℝ) (support : Finset (Finset ℕ)) : ℝ :=
  ∑ S ∈ support, ∏ p ∈ S, weight p

/-- The profile prices each modulus at its residual score. -/
noncomputable def profileWeight (weight : ℕ → ℝ) (base : ℕ → ℝ) (level : ℕ)
    (support : Finset (Finset ℕ)) : ℝ :=
  ∑ S ∈ support, (∏ p ∈ S, weight p) * base (level - ∑ p ∈ S, CompletePrimes.score p)

private theorem subset_score {B S : Finset ℕ} {v i : ℕ}
    (scoreB : ∀ p ∈ B, CompletePrimes.score p = v) (member : S ∈ B.powersetCard i) :
    (∑ p ∈ S, CompletePrimes.score p) = i*v := by
  obtain ⟨sub, card⟩ := mem_powersetCard.mp member
  rw [sum_congr rfl (fun p hp => scoreB p (sub hp)), sum_const, nsmul_eq_mul, card]
  rfl

private theorem recover_new {P B S T : Finset ℕ} (h : Disjoint P B)
    (s : S ⊆ B) (t : T ⊆ P) : (S ∪ T) ∩ B = S := by
  ext p
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨hp | hp, hb⟩
    · exact hp
    · exact False.elim (disjoint_left.mp h (t hp) hb)
  · exact fun hp => ⟨Or.inl hp, s hp⟩

private theorem recover_previous {P B S T : Finset ℕ} (h : Disjoint P B)
    (s : S ⊆ B) (t : T ⊆ P) : (S ∪ T) ∩ P = T := by
  rw [union_comm]
  exact recover_new h.symm t s

private theorem sum_layer {P B : Finset ℕ} {previous : Finset (Finset ℕ)}
    (h : Disjoint P B) (old : ∀ T ∈ previous, T ⊆ P) (f : Finset ℕ → ℝ) (i : ℕ) :
    (∑ V ∈ layer B previous i, f V) = ∑ S ∈ B.powersetCard i, ∑ T ∈ previous, f (S ∪ T) := by
  have disjointLayer : (B.powersetCard i : Set (Finset ℕ)).PairwiseDisjoint
      (fun S => previous.image (S ∪ ·)) := by
    intro S hs U hu ne
    apply disjoint_left.mpr
    intro V hS hU
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hS
    obtain ⟨W, hw, eq⟩ := mem_image.mp hU
    have h₁ := recover_new h (mem_powersetCard.mp hs).1 (old T ht)
    have h₂ := recover_new h (mem_powersetCard.mp hu).1 (old W hw)
    exact ne (h₁.symm.trans (eq.symm ▸ h₂))
  unfold layer
  rw [sum_biUnion disjointLayer]
  apply sum_congr rfl
  intro S hs
  have sb := (mem_powersetCard.mp hs).1
  apply sum_image
  intro T ht U hu eq
  have h₁ := recover_previous h sb (old T ht)
  have h₂ := recover_previous h sb (old U hu)
  change S ∪ T = S ∪ U at eq
  exact h₁.symm.trans ((congrArg (· ∩ P) eq).trans h₂)

private theorem sum_updateSupport {P B : Finset ℕ} {v level order : ℕ} {up : Bool}
    {previous : Bool → ℕ → Finset (Finset ℕ)}
    (h : Disjoint P B) (old : ∀ b j T, T ∈ previous b j → T ⊆ P) (f : Finset ℕ → ℝ) :
    (∑ V ∈ updateSupport B v previous up level order, f V) =
      ∑ i ∈ range (order+1), ∑ S ∈ B.powersetCard i,
        ∑ T ∈ previous (childDirection up i) (level-i*v), f (S ∪ T) := by
  have layers : (range (order+1) : Set ℕ).PairwiseDisjoint
      (fun i => layer B (previous (childDirection up i) (level-i*v)) i) := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro V vi vj
    obtain ⟨S, hs, hmem⟩ := mem_biUnion.mp vi
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hmem
    obtain ⟨U, hu, hmem'⟩ := mem_biUnion.mp vj
    obtain ⟨W, hw, eq⟩ := mem_image.mp hmem'
    have hb := mem_powersetCard.mp hs
    have hc := mem_powersetCard.mp hu
    have h₁ := recover_new h hb.1 (old _ _ _ ht)
    have h₂ := recover_new h hc.1 (old _ _ _ hw)
    have same : S = U := h₁.symm.trans (eq.symm ▸ h₂)
    exact ne (hb.2.symm.trans (same ▸ hc.2))
  calc
    _ = ∑ i ∈ range (order+1),
        ∑ V ∈ layer B (previous (childDirection up i) (level-i*v)) i, f V := by
      unfold updateSupport
      exact sum_biUnion layers
    _ = _ := sum_congr rfl fun i _ => sum_layer h (old _ _) f i

/-- Exact finite update before the directed rounding of each coefficient.
The old rows have support in the previous prime blocks. -/
theorem weight_update {P B : Finset ℕ} {v level order : ℕ} {up : Bool}
    {previous : Bool → ℕ → Finset (Finset ℕ)}
    (h : Disjoint P B) (old : ∀ b j T, T ∈ previous b j → T ⊆ P) (weight : ℕ → ℝ) :
    totalWeight weight (updateSupport B v previous up level order) =
      ∑ i ∈ range (order+1), totalWeight weight (B.powersetCard i) *
        totalWeight weight (previous (childDirection up i) (level-i*v)) := by
  unfold totalWeight
  rw [sum_updateSupport h old]
  apply sum_congr rfl
  intro i hi
  rw [sum_mul]
  apply sum_congr rfl
  intro S hs
  rw [mul_sum]
  exact sum_congr rfl fun T ht => prod_union (h.symm.mono (mem_powersetCard.mp hs).1 (old _ _ _ ht))

/-- The directed row update can replace each exact weight by a
nonnegative upper bound, including the exponential deficit weights. -/
theorem weight_update_le {P B : Finset ℕ} {v level order : ℕ} {up : Bool}
    {previous : Bool → ℕ → Finset (Finset ℕ)}
    (h : Disjoint P B) (old : ∀ b j T, T ∈ previous b j → T ⊆ P)
    {weight : ℕ → ℝ} (nonnegative : ∀ p, 0 ≤ weight p)
    (coefficient : ℕ → ℝ) (row : Bool → ℕ → ℝ)
    (coeff_bound : ∀ i ∈ range (order+1), totalWeight weight (B.powersetCard i) ≤ coefficient i)
    (row_bound : ∀ b j, totalWeight weight (previous b j) ≤ row b j) :
    totalWeight weight (updateSupport B v previous up level order) ≤
      ∑ i ∈ range (order+1), coefficient i * row (childDirection up i) (level-i*v) := by
  have nn (support : Finset (Finset ℕ)) : 0 ≤ totalWeight weight support := by
    exact sum_nonneg fun S _ => prod_nonneg fun p _ => nonnegative p
  rw [weight_update h old weight]
  apply sum_le_sum
  intro i hi
  exact mul_le_mul (coeff_bound i hi) (row_bound _ _) (nn _)
    ((nn _).trans (coeff_bound i hi))

theorem profile_update {P B : Finset ℕ} {v level order : ℕ} {up : Bool}
    {previous : Bool → ℕ → Finset (Finset ℕ)}
    (h : Disjoint P B) (scoreB : ∀ p ∈ B, CompletePrimes.score p = v)
    (old : ∀ b j T, T ∈ previous b j → T ⊆ P) (weight base : ℕ → ℝ) :
    profileWeight weight base level (updateSupport B v previous up level order) =
      ∑ i ∈ range (order+1), totalWeight weight (B.powersetCard i) *
        profileWeight weight base (level-i*v) (previous (childDirection up i) (level-i*v)) := by
  unfold profileWeight totalWeight
  rw [sum_updateSupport h old]
  apply sum_congr rfl
  intro i _
  rw [sum_mul]
  apply sum_congr rfl
  intro S hs
  rw [mul_sum]
  apply sum_congr rfl
  intro T ht
  have disj := h.symm.mono (mem_powersetCard.mp hs).1 (old _ _ _ ht)
  rw [prod_union disj, sum_union disj, subset_score scoreB hs, ← Nat.sub_sub, mul_assoc]

/-- Replace the exact coefficient and each child profile by an upper bound. -/
theorem profile_update_le {P B : Finset ℕ} {v level order : ℕ} {up : Bool}
    {previous : Bool → ℕ → Finset (Finset ℕ)}
    (h : Disjoint P B) (scoreB : ∀ p ∈ B, CompletePrimes.score p = v)
    (old : ∀ b j T, T ∈ previous b j → T ⊆ P)
    {weight base : ℕ → ℝ} (weight_nonneg : ∀ p, 0 ≤ weight p) (base_nonneg : ∀ j, 0 ≤ base j)
    (coefficient : ℕ → ℝ) (row : Bool → ℕ → ℝ)
    (coeff_bound : ∀ i ∈ range (order+1), totalWeight weight (B.powersetCard i) ≤ coefficient i)
    (row_bound : ∀ b j, profileWeight weight base j (previous b j) ≤ row b j) :
    profileWeight weight base level (updateSupport B v previous up level order) ≤
      ∑ i ∈ range (order+1), coefficient i * row (childDirection up i) (level-i*v) := by
  rw [profile_update h scoreB old]
  apply sum_le_sum
  intro i hi
  apply mul_le_mul (coeff_bound i hi) (row_bound _ _)
  · exact sum_nonneg fun S _ => mul_nonneg (prod_nonneg fun p _ => weight_nonneg p) (base_nonneg _)
  · exact (sum_nonneg fun S _ => prod_nonneg fun p _ => weight_nonneg p).trans (coeff_bound i hi)

/-- Evaluate the signed divisor polynomial attached to a row. -/
noncomputable def evaluate (support : Finset (Finset ℕ)) (m : ℕ) : ℝ :=
  ∑ S ∈ support, if divisor S ∣ m then (-1 : ℝ)^S.card else 0

theorem evaluate_update {P B : Finset ℕ} {v level order m : ℕ} {up : Bool}
    {previous : Bool → ℕ → Finset (Finset ℕ)}
    (h : Disjoint P B) (old : ∀ b j T, T ∈ previous b j → T ⊆ P) :
    evaluate (updateSupport B v previous up level order) m =
      update B v (fun b j => evaluate (previous b j)) up level order m := by
  conv_lhs => unfold evaluate
  rw [sum_updateSupport h old, update]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro S hs
  have sb := (mem_powersetCard.mp hs).1
  have disj T (ht : T ∈ previous (childDirection up i) (level-i*v)) : Disjoint S T :=
    h.symm.mono sb (old _ _ _ ht)
  have prod T (ht : T ∈ previous (childDirection up i) (level-i*v)) :
      divisor (S ∪ T) = divisor S * divisor T := prod_union (disj T ht)
  by_cases sd : divisor S ∣ m
  · rw [ite_eq_left sd, evaluate, mul_sum]
    apply sum_congr rfl
    intro T ht
    rw [prod T ht, card_union_of_disjoint (disj T ht), (mem_powersetCard.mp hs).2]
    by_cases td : divisor T ∣ m/divisor S
    · rw [ite_eq_left td, ite_eq_left ((Nat.dvd_div_iff_mul_dvd sd).mp td), pow_add]
    · rw [ite_eq_right td, ite_eq_right (mt (Nat.dvd_div_iff_mul_dvd sd).mpr td), mul_zero]
  · rw [ite_eq_right sd, mul_zero]
    apply sum_eq_zero
    intro T ht
    rw [prod T ht, ite_eq_right (fun dt => sd ((dvd_mul_right _ _).trans dt))]

/-- The actual polynomial and its unsigned support use the same directions
and residual levels at every step. -/
theorem evaluate_update_sound {P B : Finset ℕ} {v level order m : ℕ} {up : Bool}
    {previous : Bool → ℕ → Finset (Finset ℕ)}
    (h : Disjoint P B) (primeP : ∀ p ∈ P, Nat.Prime p) (primeB : ∀ p ∈ B, Nat.Prime p)
    (legal : validOrder up order) (old : ∀ b j T, T ∈ previous b j → T ⊆ P)
    (previous_sound : ∀ b j t,
      0 ≤ direction b * (evaluate (previous b j) t - roughIndicator P t)) :
    0 ≤ direction up * (evaluate (updateSupport B v previous up level order) m -
      roughIndicator (P ∪ B) m) := by
  rw [evaluate_update h old]
  exact update_sound h primeP primeB legal (fun _ _ _ _ _ => previous_sound _ _ _)

/-- Every output row satisfies the score cutoff if its children do and the
selected truncation fits the parent's integer score. -/
theorem support_score {P B : Finset ℕ} {v level order : ℕ} {up : Bool}
    {previous : Bool → ℕ → Finset (Finset ℕ)}
    (h : Disjoint P B) (scoreB : ∀ p ∈ B, CompletePrimes.score p = v)
    (fits : order*v ≤ level)
    (old : ∀ b j T, T ∈ previous b j → T ⊆ P ∧ ∑ p ∈ T, CompletePrimes.score p ≤ j)
    {U : Finset ℕ} (member : U ∈ updateSupport B v previous up level order) :
    U ⊆ P ∪ B ∧ ∑ p ∈ U, CompletePrimes.score p ≤ level := by
  obtain ⟨i, hi, hiU⟩ := mem_biUnion.mp member
  obtain ⟨S, hs, hsU⟩ := mem_biUnion.mp hiU
  obtain ⟨T, ht, rfl⟩ := mem_image.mp hsU
  have sb := (mem_powersetCard.mp hs).1
  obtain ⟨tp, cost⟩ := old _ _ T ht
  have iv := Nat.mul_le_mul_right v (show i ≤ order from Nat.lt_succ_iff.mp (mem_range.mp hi))
  constructor
  · intro p hp
    exact mem_union.mpr ((mem_union.mp hp).elim (fun hb => Or.inr (sb hb)) (fun ha => Or.inl (tp ha)))
  · rw [sum_union (h.symm.mono sb tp), subset_score scoreB hs]
    omega

private theorem squarefree_divisor {S : Finset ℕ} (prime : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (divisor S) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq dist
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (prime p hp) (prime q hq)).mpr dist)
  · exact fun p hp => (prime p hp).squarefree

theorem divisorScore_eq {S : Finset ℕ} (prime : ∀ p ∈ S, Nat.Prime p) :
    DeficitSupport.divisorScore (divisor S) = ∑ p ∈ S, CompletePrimes.score p := by
  rw [DeficitSupport.divisorScore, divisor, Nat.primeFactors_prod prime]

/-- The multiplicative profile weight is a sum over the distinct actual
squarefree moduli in the polynomial. -/
theorem profileWeight_eq {support : Finset (Finset ℕ)}
    (prime : ∀ S ∈ support, ∀ p ∈ S, Nat.Prime p) (μ : ℝ) (base : ℕ → ℝ) (level : ℕ) :
    (∑ d ∈ support.image divisor, DeficitSupport.divisorWeight μ d *
      base (level-DeficitSupport.divisorScore d)) =
      profileWeight (fun p => (p : ℝ)⁻¹ * (2 : ℝ)^(-μ*DeficitSupport.primeDeficit p)) base level support := by
  have injective : Set.InjOn divisor ↑support := by
    intro S hs T ht eq
    have h₁ := Nat.primeFactors_prod (prime S hs)
    have h₂ := Nat.primeFactors_prod (prime T ht)
    change divisor S = divisor T at eq
    exact h₁.symm.trans ((congrArg Nat.primeFactors eq).trans h₂)
  rw [sum_image injective, profileWeight]
  apply sum_congr rfl
  intro S hs
  rw [divisorScore_eq (prime S hs), DeficitSupport.divisorWeight_eq_prod (squarefree_divisor (prime S hs)),
    divisor, Nat.primeFactors_prod (prime S hs)]

theorem deficitWeight_eq {support : Finset (Finset ℕ)}
    (prime : ∀ S ∈ support, ∀ p ∈ S, Nat.Prime p) (μ : ℝ) :
    (∑ d ∈ support.image divisor, DeficitSupport.divisorWeight μ d) =
      totalWeight (fun p => (p : ℝ)⁻¹ * (2 : ℝ)^(-μ*DeficitSupport.primeDeficit p)) support := by
  simpa only [profileWeight, totalWeight, mul_one] using profileWeight_eq prime μ (fun _ => 1) 0

/-- The certified support profile bounds the density of its divisors in
an actual dyadic modulus interval. -/
theorem density_le_row {support : Finset (Finset ℕ)} {j B k : ℕ} {μ : ℝ}
    (hk : k ≤ B) (level : j ≤ 4*B) (hμ : 0 ≤ μ)
    (prime : ∀ S ∈ support, ∀ p ∈ S, Nat.Prime p)
    (score : ∀ S ∈ support, ∑ p ∈ S, CompletePrimes.score p ≤ j)
    (D : Finset ℕ) (sub : D ⊆ support.image divisor)
    (box : ∀ d ∈ D, 2^(B-k) ≤ d ∧ d < 2^(B-k+1)) :
    (D.card : ℝ)/(2:ℝ)^(B-k : ℕ) ≤ (2:ℝ)^(4*μ*k) *
      profileWeight (fun p => (p : ℝ)⁻¹ * (2 : ℝ)^(-μ*DeficitSupport.primeDeficit p))
        (DeficitSupport.slackPrice μ k) j support := by
  rw [← profileWeight_eq prime]
  have output := DeficitSupport.density_le_priced_sum hk level hμ D (fun d hd => by
    obtain ⟨S, hs, rfl⟩ := mem_image.mp (sub hd)
    exact ⟨squarefree_divisor (prime S hs), (divisorScore_eq (prime S hs)).trans_le (score S hs), box _ hd⟩)
  refine output.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub ?_) (by positivity))
  intro d _ _
  exact mul_nonneg (by unfold DeficitSupport.divisorWeight; positivity) (DeficitSupport.slackPrice_nonneg ..)

/-- Each row has the advertised integer cutoff and the indicated pointwise
direction. -/
structure Brackets (P : Finset ℕ) (rows : Bool → ℕ → Finset (Finset ℕ)) : Prop where
  supported : ∀ b j S, S ∈ rows b j → S ⊆ P ∧ ∑ p ∈ S, CompletePrimes.score p ≤ j
  pointwise : ∀ b j m, 0 ≤ direction b * (evaluate (rows b j) m - roughIndicator P m)

theorem initial_brackets : Brackets ∅ (fun _ _ => {∅}) := by
  constructor
  · intro b j S hs
    simp only [mem_singleton] at hs
    subst S
    simp
  · intro b j m
    simp [evaluate, divisor, roughIndicator, Rough]

/-- Use the same per-row order for the polynomial and its support. The
empty optional order represents the lower zero polynomial. -/
def chosenUpdate (B : Finset ℕ) (v : ℕ) (previous : Bool → ℕ → Finset (Finset ℕ))
    (orders : Bool → ℕ → Option ℕ) (b : Bool) (level : ℕ) : Finset (Finset ℕ) :=
  match orders b level with
  | none => ∅
  | some j => updateSupport B v previous b level j

theorem chosenUpdate_sound {P B : Finset ℕ} {v : ℕ}
    {previous : Bool → ℕ → Finset (Finset ℕ)} {orders : Bool → ℕ → Option ℕ}
    (h : Disjoint P B) (primeP : ∀ p ∈ P, Nat.Prime p) (primeB : ∀ p ∈ B, Nat.Prime p)
    (scoreB : ∀ p ∈ B, CompletePrimes.score p = v) (old : Brackets P previous)
    (chosen : ∀ b level, match orders b level with
      | none => b = false
      | some order => validOrder b order ∧ order*v ≤ level) :
    Brackets (P ∪ B) (chosenUpdate B v previous orders) := by
  constructor
  · intro b level S hs
    have hc := chosen b level
    cases ho : orders b level with
    | none => simp [chosenUpdate, ho] at hs
    | some order =>
        rw [ho] at hc
        exact support_score h scoreB hc.2 old.supported (by simpa only [chosenUpdate, ho] using hs)
  · intro b level m
    have hc := chosen b level
    cases ho : orders b level with
    | none =>
        rw [ho] at hc
        change b = false at hc
        subst b
        simpa only [chosenUpdate, ho, evaluate, sum_empty] using zero_sound (P ∪ B) m
    | some order =>
        rw [ho] at hc
        simpa only [chosenUpdate, ho] using evaluate_update_sound h primeP primeB hc.1
          (fun b j T ht => (old.supported b j T ht).1) old.pointwise (m := m)

/-- Independent-model value of the signed divisor polynomial. -/
noncomputable def harmonic (support : Finset (Finset ℕ)) : ℝ :=
  ∑ S ∈ support, (-1 : ℝ)^S.card * (divisor S : ℝ)⁻¹

theorem harmonic_update {P B : Finset ℕ} {v level order : ℕ} {up : Bool}
    {previous : Bool → ℕ → Finset (Finset ℕ)}
    (h : Disjoint P B) (old : ∀ b j T, T ∈ previous b j → T ⊆ P) :
    harmonic (updateSupport B v previous up level order) =
      ∑ i ∈ range (order+1), (-1 : ℝ)^i * coeff B i *
        harmonic (previous (childDirection up i) (level-i*v)) := by
  unfold harmonic coeff
  rw [sum_updateSupport h old]
  apply sum_congr rfl
  intro i _
  rw [mul_sum (s := B.powersetCard i), sum_mul]
  apply sum_congr rfl
  intro S hs
  rw [mul_sum]
  apply sum_congr rfl
  intro T ht
  have disj := h.symm.mono (mem_powersetCard.mp hs).1 (old _ _ _ ht)
  have dp : divisor (S ∪ T) = divisor S * divisor T := prod_union disj
  rw [card_union_of_disjoint disj, (mem_powersetCard.mp hs).2, dp, Nat.cast_mul, pow_add, mul_inv]
  ring

/-- The alternate three-term upper bound used in the archive's `fail` words. -/
theorem model_failure_le {B : Finset ℕ} (primeB : ∀ p ∈ B, Nat.Prime p) (order : ℕ) :
    (-1 : ℝ)^order * (partialSum B order - V B) ≤
      min (coeff B (order+1)) (coeff B (order+1)-coeff B (order+2)+coeff B (order+3)) := by
  let r (j : ℕ) := (-1 : ℝ)^j * (partialSum B j - V B)
  have consecutive (j : ℕ) : r j + r (j+1) = coeff B (j+1) := by
    have step : partialSum B (j+1) = partialSum B j + (-1 : ℝ)^(j+1)*coeff B (j+1) := by
      unfold partialSum
      rw [sum_range_succ]
    have square : (-1 : ℝ)^j * (-1 : ℝ)^j = 1 := by rw [← mul_pow]; norm_num
    dsimp only [r]
    rw [step, pow_succ]
    linear_combination coeff B (j+1) * square
  have last : 0 ≤ r (order+3) := (model_truncation primeB (order+3)).1
  have tight : r order ≤ coeff B (order+1)-coeff B (order+2)+coeff B (order+3) := by
    linarith only [consecutive order, consecutive (order+1), consecutive (order+2), last]
  exact le_min (model_truncation primeB order).2 tight

/-- Relative harmonic error of a legal order given an upper bound for that
order's model truncation loss. The division supplies the factor `rho`. -/
theorem harmonic_error_of_failure {P B : Finset ℕ} {v level order : ℕ} {up : Bool}
    {previous : Bool → ℕ → Finset (Finset ℕ)}
    (h : Disjoint P B) (primeP : ∀ p ∈ P, Nat.Prime p) (primeB : ∀ p ∈ B, Nat.Prime p)
    (legal : validOrder up order) (old : ∀ b j T, T ∈ previous b j → T ⊆ P)
    (e : Bool → ℕ → ℝ) {failure : ℝ}
    (hf : (-1 : ℝ)^order * (partialSum B order - V B) ≤ failure)
    (prior : ∀ b j, direction b * (harmonic (previous b j) - V P) ≤ V P * e b j) :
    direction up * (harmonic (updateSupport B v previous up level order) - V (P ∪ B)) ≤
      V (P ∪ B) * (((∑ i ∈ range (order+1), coeff B i * e (childDirection up i) (level-i*v)) +
        failure) / V B) := by
  have each (i : ℕ) :
      direction up * (((-1 : ℝ)^i * coeff B i *
        harmonic (previous (childDirection up i) (level-i*v))) - V P*((-1 : ℝ)^i*coeff B i)) ≤
      V P * (coeff B i * e (childDirection up i) (level-i*v)) := by
    have nn : 0 ≤ coeff B i := sum_nonneg (fun _ _ => by positivity)
    calc
      _ = coeff B i * (direction (childDirection up i) *
          (harmonic (previous (childDirection up i) (level-i*v)) - V P)) := by
        rw [direction_child]
        ring
      _ ≤ coeff B i * (V P * e (childDirection up i) (level-i*v)) :=
        mul_le_mul_of_nonneg_left (prior _ _) nn
      _ = _ := by ring
  have model := mul_le_mul_of_nonneg_left hf (V_pos primeP).le
  rw [← direction_of_validOrder legal] at model
  have total : direction up * (harmonic (updateSupport B v previous up level order) -
      V P * partialSum B order) ≤ V P *
        ∑ i ∈ range (order+1), coeff B i * e (childDirection up i) (level-i*v) := by
    rw [harmonic_update h old, partialSum]
    simpa only [mul_sub, mul_sum, sum_sub_distrib] using
      sum_le_sum (s := range (order+1)) (fun i _ => each i)
  have volume : V (P ∪ B) = V P * V B := prod_union h
  rw [volume, mul_assoc, mul_div_cancel₀ _ (V_pos primeB).ne']
  linarith only [model, total]

/-- Relative harmonic error using the archive's tighter alternating bound. -/
theorem harmonic_error {P B : Finset ℕ} {v level order : ℕ} {up : Bool}
    {previous : Bool → ℕ → Finset (Finset ℕ)}
    (h : Disjoint P B) (primeP : ∀ p ∈ P, Nat.Prime p) (primeB : ∀ p ∈ B, Nat.Prime p)
    (legal : validOrder up order) (old : ∀ b j T, T ∈ previous b j → T ⊆ P)
    (e : Bool → ℕ → ℝ)
    (prior : ∀ b j, direction b * (harmonic (previous b j) - V P) ≤ V P * e b j) :
    direction up * (harmonic (updateSupport B v previous up level order) - V (P ∪ B)) ≤
      V (P ∪ B) * (((∑ i ∈ range (order+1), coeff B i * e (childDirection up i) (level-i*v)) +
        min (coeff B (order+1)) (coeff B (order+1)-coeff B (order+2)+coeff B (order+3))) / V B) :=
  harmonic_error_of_failure h primeP primeB legal old e (model_failure_le primeB order) prior

end OppermannP2.AdaptiveSupport
