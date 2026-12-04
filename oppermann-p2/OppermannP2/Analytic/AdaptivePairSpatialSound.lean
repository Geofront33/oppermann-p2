import OppermannP2.Analytic.AdaptivePairD6Round

/-! The archived optional D6 prices are outward bounds on the
actual pair rectangle and its normalized spatial cost. -/

namespace OppermannP2.AdaptivePairSpatialSound

open Finset Real BrunBudget
open AdaptivePairD6Rectangle (density)
open AdaptivePairD6Words (primeWord leftWord rightWord)
open AdaptivePairD6Prices (leftPrice rightPrice separatePrice jointLeftPrice jointRightPrice selectedPrice)
open AdaptivePairSpatialWord (height rectangleAt smaller twoBitsAt tailCostAt spatialAt)
open AdaptiveSupport (Brackets)
open AdaptiveLaneDensity (bin)
open AdaptiveWindow (moduli)
open HalfTable (quarterPrefix halfTableVolume)
open LegendreP2.DyadicPrimeMass (Theta4)

set_option Elab.async false
set_option maxHeartbeats 140000

noncomputable section

private theorem nn (w : ℕ) : 0 ≤ value w := by unfold value; positivity

private theorem plus (w v : ℕ) : value (w+v) = value w+value v := by
  simp [value,add_div]

private theorem minValue (w v : ℕ) : value (min w v) = min (value w) (value v) := by
  unfold value
  rw [Nat.cast_min, min_div_div_right (by positivity)]

private def Bound (x : ℝ) (u : Option ℕ) : Prop :=
  ∀ {w}, u = some w → x ≤ value w

private theorem boundSmaller {x : ℝ} {u v : Option ℕ} (hu : Bound x u) (hv : Bound x v) :
    Bound x (smaller u v) := by
  intro w hw
  rcases u with _|u <;> rcases v with _|v
  · simp [smaller] at hw
  · exact hv (by simpa [smaller] using hw)
  · exact hu (by simpa [smaller] using hw)
  · have hm : min u v = w := by simpa [smaller] using hw
    rw [← hm,minValue]
    exact le_min (hu rfl) (hv rfl)

private theorem boundMonotone {x y : ℝ} {u : Option ℕ} (h : x ≤ y) (hu : Bound y u) :
    Bound x u := fun hu' => h.trans (hu hu')

private theorem half_word_le (u : ℕ) : value u/2 ≤ value (ceilDiv u 2) := by
  simpa only [scaleWord,Nat.mul_one,Nat.cast_one,Nat.cast_ofNat,one_div,one_mul,mul_comm,div_eq_mul_inv] using
    scaleWord_sound u 1 2 (by decide)

variable {a : ℕ}

private theorem rectangle_word {b : Bool} {p t rho tau w : ℕ}
    (h : rectangleAt a b p t rho tau = some w) :
    (if b then leftWord p t a rho tau else rightWord p t a rho tau) = w := by
  have e : rectangleAt a b p t rho tau =
      if 4*diagonalNumerator p t p a ≤ 128 ∧ positiveNumerator p t p a ≤ 128 ∧
        negativeNumerator p t p a ≤ 128 then
        some (if b then leftWord p t a rho tau else rightWord p t a rho tau)
      else none := rfl
  rw [e] at h
  by_cases ok : 4*diagonalNumerator p t p a ≤ 128 ∧
      positiveNumerator p t p a ≤ 128 ∧ negativeNumerator p t p a ≤ 128
  · exact Option.some.inj ((ite_eq_left ok).symm.trans h)
  · rw [ite_eq_right ok] at h
    cases h

private theorem left_rectangle {p t : ℕ} (hp : 0 < p) {u : ℝ} (hu : 0 ≤ u)
    {v : ℕ} (upper : u ≤ value v) :
    Bound (leftPrice a p t u) (rectangleAt a true p t (primeWord p) v) := by
  intro w hw
  have e := rectangle_word (b := true) (p := p) (t := t) (rho := primeWord p) (tau := v) hw
  simp only [ite_true] at e
  exact (AdaptivePairD6Round.left_price_at (a:=a) (p := p) (t := t) hp hu upper).trans_eq (congrArg value e)

private theorem right_rectangle {p t : ℕ} (hp : 0 < p) {u : ℝ} (hu : 0 ≤ u)
    {v : ℕ} (upper : u ≤ value v) :
    Bound (rightPrice a p t u) (rectangleAt a false t p v (primeWord p)) := by
  intro w hw
  have e := rectangle_word (b := false) (p := t) (t := p) (rho := v) (tau := primeWord p) hw
  simp only [Bool.false_eq_true,ite_false] at e
  exact (AdaptivePairD6Round.right_price_at (a:=a) (p := p) (t := t) hp hu upper).trans_eq (congrArg value e)

private theorem scaled_optional {x : ℝ} {u : Option ℕ} {c d : ℕ} (hd : 0 < d) (h : Bound x u) :
    Bound ((c:ℝ)/d*x) (u.map fun w => scaleWord w c d) := by
  intro w hw
  cases u with
  | none => simp at hw
  | some z =>
    have e : scaleWord z c d = w := Option.some.inj hw
    rw [← e]
    exact (mul_le_mul_of_nonneg_left (h rfl) (by positivity)).trans (scaleWord_sound z c d hd)

private theorem scaled_both {x y : ℝ} {u v : Option ℕ} {c d : ℕ} (hd : 0 < d)
    (hu : Bound x u) (hv : Bound y v) :
    Bound ((c:ℝ)/d*(x+y)) (do
      let w ← u
      let z ← v
      some (scaleWord (w+z) c d)) := by
  intro r hr
  rcases u with _|w <;> rcases v with _|z <;> try simp at hr
  rw [← hr]
  have both : x+y ≤ value (w+z) := by rw [plus]; exact add_le_add (hu rfl) (hv rfl)
  exact (mul_le_mul_of_nonneg_left both (by positivity)).trans (scaleWord_sound (w+z) c d hd)

/-- A present prefix word bounds the smaller real price of the two
available fixed directions. -/
theorem prefix_sound_at {p t : ℕ} (hp : 0 < p) {u : ℝ} (hu : 0 ≤ u)
    {v w : ℕ} (upper : u ≤ value v)
    (word : AdaptivePairSpatialWord.prefixPriceAt a p t (primeWord p) v = some w) :
    AdaptivePairD6AggregatePrice.prefixPrice a p t u ≤ value w := by
  apply boundSmaller (x := AdaptivePairD6AggregatePrice.prefixPrice a p t u) _ _ word
  · apply boundMonotone (min_le_left _ _)
    have h : Bound (((867:ℕ):ℝ)/((1000:ℕ):ℝ)*leftPrice a p t u)
        ((rectangleAt a true p t (primeWord p) v).map fun x => scaleWord x 867 1000) :=
      scaled_optional (by decide) (left_rectangle (t := t) hp hu upper)
    change Bound (0.867*leftPrice a p t u) _
    rw [← show ((867:ℕ):ℝ)/((1000:ℕ):ℝ) = 0.867 by norm_num]
    exact h
  · exact boundMonotone (min_le_right _ _) (right_rectangle hp hu upper)

/-- A present two-bit word bounds the minimum of the independent and
the two common-direction prices, including paths with missing prices. -/
theorem twoBits_sound_at {p t : ℕ} (hp : 0 < p) {u : ℝ} (hu : 0 ≤ u)
    {v w : ℕ} (upper : u ≤ value v) (word : twoBitsAt a p t (primeWord p) v = some w) :
    selectedPrice a p t u ≤ value w := by
  let h := ceilDiv v 2
  let l₀ := rectangleAt a true p t (primeWord p) v
  let l₁ := rectangleAt a true p (t+1) (primeWord p) h
  let r₀ := rectangleAt a false t p v (primeWord p)
  let r₁ := rectangleAt a false (t+1) p h (primeWord p)
  have hp' : 0 ≤ u/2 := by positivity
  have up' : u/2 ≤ value h := (div_le_div_of_nonneg_right upper (by norm_num)).trans (half_word_le v)
  have bl₀ : Bound (leftPrice a p t u) l₀ := left_rectangle hp hu upper
  have bl₁ : Bound (leftPrice a p (t+1) (u/2)) l₁ := left_rectangle hp hp' up'
  have br₀ : Bound (rightPrice a p t u) r₀ := right_rectangle hp hu upper
  have br₁ : Bound (rightPrice a p (t+1) (u/2)) r₁ := right_rectangle hp hp' up'
  let bothL := do
    let lo ← l₀
    let hi ← l₁
    some (scaleWord (lo+hi) (72*867) 100000)
  let bothR := do
    let lo ← r₀
    let hi ← r₁
    some (scaleWord (lo+hi) 72 100)
  have jointL : Bound (jointLeftPrice a p t u) bothL := by
    have h : Bound (((72*867:ℕ):ℝ)/((100000:ℕ):ℝ)*
        (leftPrice a p t u + leftPrice a p (t+1) (u/2))) bothL :=
      scaled_both (by decide) bl₀ bl₁
    rw [jointLeftPrice, ← show ((72*867:ℕ):ℝ)/((100000:ℕ):ℝ) = (18/25:ℝ)*0.867 by norm_num]
    intro z hz
    exact h hz
  have jointR : Bound (jointRightPrice a p t u) bothR := by
    have h : Bound (((72:ℕ):ℝ)/((100:ℕ):ℝ)*
        (rightPrice a p t u + rightPrice a p (t+1) (u/2))) bothR :=
      scaled_both (by decide) br₀ br₁
    rw [jointRightPrice, ← show ((72:ℕ):ℝ)/((100:ℕ):ℝ) = (18/25:ℝ) by norm_num]
    intro z hz
    exact h hz
  have lo : Bound (min (leftPrice a p t u) (rightPrice a p t u)) (smaller l₀ r₀) :=
    boundSmaller (boundMonotone (min_le_left _ _) bl₀) (boundMonotone (min_le_right _ _) br₀)
  have hi : Bound (min (leftPrice a p (t+1) (u/2)) (rightPrice a p (t+1) (u/2)))
      (smaller l₁ r₁) :=
    boundSmaller (boundMonotone (min_le_left _ _) bl₁) (boundMonotone (min_le_right _ _) br₁)
  change (do
    let low ← smaller l₀ r₀
    let high ← smaller l₁ r₁
    smaller (some (low+high)) (smaller bothL bothR)) = some w at word
  cases l : smaller l₀ r₀ with
  | none => simp [l] at word
  | some lw =>
    cases h' : smaller l₁ r₁ with
    | none => simp [l,h'] at word
    | some hw =>
      simp only [l,h'] at word
      have separate : Bound (separatePrice a p t u) (some (lw+hw)) := by
        intro z hz
        rw [← Option.some.inj hz,plus,separatePrice]
        exact add_le_add (lo l) (hi h')
      refine boundSmaller (boundMonotone (min_le_left _ _) separate) ?_ word
      exact boundMonotone (min_le_right _ _) (boundSmaller
        (boundMonotone (min_le_left _ _) jointL) (boundMonotone (min_le_right _ _) jointR))

private theorem densityNonneg (p : ℕ) : 0 ≤ density p := by
  unfold density
  positivity

private theorem valueZero : value 0 = 0 := by simp [value]

private theorem selectedZero (p t : ℕ) : selectedPrice a p t 0 = 0 := by
  simp only [selectedPrice,separatePrice,jointLeftPrice,jointRightPrice,leftPrice,rightPrice,
    zero_div,sqrt_zero,mul_zero,add_zero,min_self,Real.zero_rpow (by norm_num : (3/4:ℝ) ≠ 0)]

private theorem levelBound {level : ℕ} (h : level % 8 = 0) : level ≤ 4*(level/4) := by omega

private theorem tail_bound {p q level : ℕ} (hp : 0 < p) (hq : 0 < q)
    (support : ℕ → ℕ) (ks : List ℕ) {w : ℕ} (word : tailCostAt a p q level support ks = some w) :
    ((ks.map fun k => selectedPrice a p (q+level/4-k) (density q*value (support k))).sum)
      ≤ value w := by
  induction ks generalizing w with
  | nil =>
    change some 0 = some w at word
    rw [← Option.some.inj word]
    simp [value]
  | cons k ks ih =>
    let rest := tailCostAt a p q level support ks
    cases hr : rest with
    | none =>
      change (rest.bind _) = some w at word
      rw [hr] at word
      contradiction
    | some d =>
      have htail := ih (w := d) hr
      change (rest.bind fun t => if support k = 0 then some t else
        (twoBitsAt a p (q+level/4-k) (primeWord p) (productWord (primeWord q) (support k))).bind
          (fun priced => some (priced+t))) = some w at word
      rw [hr] at word
      change (if support k = 0 then some d else
        (twoBitsAt a p (q+level/4-k) (primeWord p) (productWord (primeWord q) (support k))).bind
          (fun priced => some (priced+d))) = some w at word
      rw [List.map_cons,List.sum_cons]
      by_cases hzero : support k = 0
      · rw [ite_eq_left hzero] at word
        rw [← Option.some.inj word,hzero,valueZero,mul_zero,selectedZero,zero_add]
        exact htail
      · rw [ite_eq_right hzero] at word
        let priced := twoBitsAt a p (q+level/4-k) (primeWord p) (productWord (primeWord q) (support k))
        change priced.bind (fun z => some (z+d)) = some w at word
        cases hs : priced with
        | none => rw [hs] at word; contradiction
        | some s =>
          rw [hs] at word
          have eq : s+d = w := Option.some.inj word
          rw [← eq,plus]
          have vupper : density q * value (support k) ≤ value (productWord (primeWord q) (support k)) :=
            (mul_le_mul_of_nonneg_right (AdaptivePairD6Round.density_le hq) (nn _)).trans
              (productWord_sound _ _)
          have here := twoBits_sound_at hp (mul_nonneg (densityNonneg _) (nn _)) vupper hs
          exact add_le_add here htail

/-- The archived prefix and terminal sum together, before the final
renormalization by the half-sieve volume. -/
theorem spatial_sum_bound_at {p q level w : ℕ} (hp : 0 < p) (hq : 0 < q)
    (big : 15 ≤ level/4) (support : ℕ → ℕ) (word : spatialAt a p q level support = some w) :
    let K := ((62*190:ℕ):ℝ)/100
    K*((7/2:ℝ)*AdaptivePairD6AggregatePrice.prefixPrice a p (q+(level/4-15)) (density q) +
        ∑ k ∈ Icc 1 15, selectedPrice a p (q+(level/4-k)) (density q*value (support k)))
      ≤ value w := by
  dsimp only
  let pref := AdaptivePairSpatialWord.prefixPriceAt a p (q+level/4-15) (primeWord p) (primeWord q)
  let tail := tailCostAt a p q level support (List.Ico 1 16)
  change (do
     let pre ← pref
     let endPrice ← tail
     some (productWord (fractionWord (62*190) 100) (scaleWord pre 7 2+endPrice))) = some w at word
  cases hpref : pref with
  | none => rw [hpref] at word; contradiction
  | some wp =>
    rw [hpref] at word
    change (tail.bind fun ending =>
      some (productWord (fractionWord (62*190) 100) (scaleWord wp 7 2+ending))) = some w at word
    cases htail : tail with
    | none => rw [htail] at word; contradiction
    | some wt =>
      rw [htail] at word
      have eq : productWord (fractionWord (62*190) 100) (scaleWord wp 7 2+wt) = w :=
        Option.some.inj word
      rw [← eq]
      have hpre := prefix_sound_at hp (densityNonneg q) (AdaptivePairD6Round.density_le hq) hpref
      have heq : q+level/4-15 = q+(level/4-15) := by omega
      rw [heq] at hpre
      have prefixUpper :
          (7/2:ℝ)*AdaptivePairD6AggregatePrice.prefixPrice a p (q+(level/4-15)) (density q)
            ≤ value (scaleWord wp 7 2) :=
        (mul_le_mul_of_nonneg_left hpre (by norm_num)).trans
          (by simpa only [Nat.cast_ofNat] using scaleWord_sound wp 7 2 (by decide))
      have ht := tail_bound hp hq support (List.Ico 1 16) htail
      have list_eq : (List.Ico 1 16).toFinset = Icc 1 15 := by
        ext k
        simp only [List.mem_toFinset,List.Ico.mem,mem_Icc]
        omega
      rw [← List.sum_toFinset _ (List.Ico.nodup 1 16),list_eq] at ht
      have tailUpper :
          (∑ k ∈ Icc 1 15, selectedPrice a p (q+(level/4-k)) (density q*value (support k)))
            ≤ value wt := by
        refine le_trans (le_of_eq (sum_congr rfl ?_)) ht
        intro k hk
        rw [show q+(level/4-k) = q+level/4-k by have := (mem_Icc.mp hk).2; omega]
      have rounded : 0 ≤ value (scaleWord wp 7 2)+value wt := add_nonneg (nn _) (nn _)
      calc
        _ ≤ (((62*190:ℕ):ℝ)/100)*(value (scaleWord wp 7 2)+value wt) :=
          mul_le_mul_of_nonneg_left (add_le_add prefixUpper tailUpper) (by positivity)
        _ ≤ value (fractionWord (62*190) 100)*(value (scaleWord wp 7 2)+value wt) :=
          mul_le_mul_of_nonneg_right (fractionWord_sound (62*190) 100 (by decide)) rounded
        _ ≤ _ := by rw [← plus]; exact productWord_sound _ _

/-- All fixed-point spatial prices are valid in the actual clipped
pair rectangle when supplied its terminal support bin counts. -/
theorem spatial_bound_of_counts_at (theta : Theta4) {n A p q level w : ℕ}
    (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (score : (2:ℕ)^a ≤ (n^2+2*n)^4) (pmin : 47 ≤ p) (pqlt : p < q)
    (big : 15 ≤ level/4) (lev : level % 8 = 0)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : Brackets (quarterPrefix (AdaptivePairHarmonic.cut p)) rows)
    (support : ℕ → ℕ)
    (counts : ∀ k ∈ Icc 1 15, ((bin (rows false level) (level/4-k)).card:ℝ) ≤
      value (support k)*(2:ℝ)^(level/4-k:ℕ))
    (word : spatialAt a p q level support = some w) :
    |halfTentRectangle n A ((AdaptivePairHarmonic.box p q).image (fun r => (r.1*r.2:ℕ)))
      (moduli (rows false level)) (fun _ => 1) AdaptiveWindow.sign|
      ≤ AdaptiveWords.profileValue w*halfTableVolume n 190 := by
  let X := sqrt ((n:ℝ)^2+2*n)
  let V := halfTableVolume n 190
  let K := ((62*190:ℕ):ℝ)/100
  let price := (7/2:ℝ)*AdaptivePairD6AggregatePrice.prefixPrice a p (q+(level/4-15)) (density q) +
    ∑ k ∈ Icc 1 15, selectedPrice a p (q+(level/4-k)) (density q*value (support k))
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have xp : 0 < X := by dsimp [X]; positivity
  have vp : 0 ≤ V := by
    unfold V halfTableVolume
    exact mul_nonneg (Nat.cast_nonneg _) (LegendreP2.BlockSieve.V_pos
      (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)).le
  have norm : X ≤ K*V := by
    have base := ExplicitPrimeEstimates.half_normalization (n := n) (Z := 190) theta hn (by decide)
    change sqrt (((n^2+2*n:ℕ):ℝ)) ≤ (31:ℝ)/50*190*halfTableVolume n 190 at base
    simpa only [X,K,V,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      show (31:ℝ)/50*190 = (62*190:ℝ)/100 by norm_num] using base
  have estimate := AdaptivePairD6AggregatePrice.clipped_box_bound theta hn hA score pmin pqlt big
    (levelBound lev) brackets (fun k => value (support k)) counts
  change _ / X ≤ price at estimate
  have pn := (div_nonneg (abs_nonneg _) xp.le).trans estimate
  have cost : K*price ≤ value w := spatial_sum_bound_at
    (by omega : 0 < p) (by omega : 0 < q) big support word
  have eq : AdaptiveWords.profileValue w = value w := by simp only [AdaptiveWords.profileValue,value,unit,Nat.cast_pow,Nat.cast_ofNat]
  rw [eq]
  calc
    _ ≤ price*X := (div_le_iff₀ xp).mp estimate
    _ ≤ price*(K*V) := mul_le_mul_of_nonneg_left norm pn
    _ = (K*price)*V := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right cost vp

theorem prefix_sound {p t : ℕ} (hp : 0 < p) {u : ℝ} (hu : 0 ≤ u)
    {v w : ℕ} (upper : u ≤ value v)
    (word : AdaptivePairSpatialWord.prefixPrice p t (primeWord p) v = some w) :
    AdaptivePairD6AggregatePrice.prefixPrice height p t u ≤ value w :=
  prefix_sound_at hp hu upper word

theorem twoBits_sound {p t : ℕ} (hp : 0 < p) {u : ℝ} (hu : 0 ≤ u)
    {v w : ℕ} (upper : u ≤ value v) (word : AdaptivePairSpatialWord.twoBits p t (primeWord p) v = some w) :
    selectedPrice height p t u ≤ value w :=
  twoBits_sound_at hp hu upper word

theorem spatial_sum_bound {p q level w : ℕ} (hp : 0 < p) (hq : 0 < q)
    (big : 15 ≤ level/4) (support : ℕ → ℕ) (word : AdaptivePairSpatialWord.spatial p q level support = some w) :
    let K := ((62*190:ℕ):ℝ)/100
    K*((7/2:ℝ)*AdaptivePairD6AggregatePrice.prefixPrice height p (q+(level/4-15)) (density q) +
        ∑ k ∈ Icc 1 15, selectedPrice height p (q+(level/4-k)) (density q*value (support k)))
      ≤ value w :=
  spatial_sum_bound_at hp hq big support word

theorem spatial_bound_of_counts (theta : Theta4) {n A p q level w : ℕ}
    (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (score : (2:ℕ)^height ≤ (n^2+2*n)^4) (pmin : 47 ≤ p) (pqlt : p < q)
    (big : 15 ≤ level/4) (lev : level % 8 = 0)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : Brackets (quarterPrefix (AdaptivePairHarmonic.cut p)) rows)
    (support : ℕ → ℕ)
    (counts : ∀ k ∈ Icc 1 15, ((bin (rows false level) (level/4-k)).card:ℝ) ≤
      value (support k)*(2:ℝ)^(level/4-k:ℕ))
    (word : AdaptivePairSpatialWord.spatial p q level support = some w) :
    |halfTentRectangle n A ((AdaptivePairHarmonic.box p q).image (fun r => (r.1*r.2:ℕ)))
      (moduli (rows false level)) (fun _ => 1) AdaptiveWindow.sign|
      ≤ AdaptiveWords.profileValue w*halfTableVolume n 190 :=
  spatial_bound_of_counts_at theta hn hA score pmin pqlt big lev brackets support counts word

end

end OppermannP2.AdaptivePairSpatialSound
