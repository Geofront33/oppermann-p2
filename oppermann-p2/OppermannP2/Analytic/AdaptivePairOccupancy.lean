import OppermannP2.Analytic.AdaptivePairLocation
import OppermannP2.Analytic.AdaptivePairAxis

/-! Upper bound for the weighted occupancy of the two possible product bits. -/

namespace OppermannP2.AdaptivePairOccupancy

open Real Finset intervalIntegral AdaptivePairLocation
open LegendreP2.DyadicPrimeMass (Theta4)

noncomputable section

private theorem sum_Icc_le_integral_add_one {a b : ℕ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (a:ℝ) (b:ℝ), f x ≤ 1)
    (mono : MonotoneOn f (Set.Icc (a:ℝ) (b:ℝ)) ∨
      AntitoneOn f (Set.Icc (a:ℝ) (b:ℝ))) :
    (∑ k ∈ Icc a b, f k) ≤ (∫ x in (a:ℝ)..(b:ℝ), f x) + 1 := by
  have ico : Icc a b = Ico a (b+1) := by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega
  rw [ico]
  rcases mono with up | dn
  · rw [sum_Ico_succ_top hab]
    exact add_le_add (up.sum_le_integral_Ico hab) (hf b ⟨Nat.cast_le.mpr hab,le_rfl⟩)
  · rw [sum_eq_sum_Ico_succ_bot (by omega : a < b+1), ← Finset.sum_Ico_add]
    rw [add_comm (f a)]
    simpa only [Nat.add_comm 1] using
      add_le_add (dn.sum_le_integral_Ico hab) (hf a ⟨le_rfl,Nat.cast_le.mpr hab⟩)

private def slice (B : Finset ℕ) (a b : ℝ) : Finset ℕ :=
  B.filter (fun n => (n:ℝ) ∈ Set.Icc a b)

private theorem slice_count_le {U : ℕ} {B : Finset ℕ}
    (box : B ⊆ Ico U (2*U)) {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β)
    (count : ∀ {l r : ℕ}, U ≤ l → l ≤ r → r ≤ 2*U-1 →
      ((B ∩ Icc l r).card:ℝ) ≤ α*(Icc l r).card+β)
    {l r : ℝ} (lp : 0 ≤ l) (lr : l ≤ r) {f : ℝ → ℝ}
    (integ : IntervalIntegrable f MeasureTheory.volume l r)
    (value : ∀ x ∈ Set.Icc l r, 0 ≤ f x ∧ f x ≤ 1)
    (mono : MonotoneOn f (Set.Icc l r) ∨ AntitoneOn f (Set.Icc l r)) :
    (∑ k ∈ slice B l r, f k) ≤ α*((∫ x in l..r, f x)+1)+β := by
  classical
  let a := max U ⌈l⌉₊
  let b := min (2*U-1) ⌊r⌋₊
  have lr' : 0 ≤ r := lp.trans lr
  have equal : slice B l r = B ∩ Icc a b := by
    ext k
    simp only [slice,mem_filter,Set.mem_Icc,mem_inter,mem_Icc]
    constructor
    · intro ⟨hk,lx,xr⟩
      obtain ⟨uk,ku⟩ := mem_Ico.mp (box hk)
      exact ⟨hk,max_le uk (Nat.ceil_le.mpr lx),le_min (by omega) ((Nat.le_floor_iff lr').mpr xr)⟩
    · intro ⟨hk,ak,kb⟩
      exact ⟨hk,Nat.ceil_le.mp ((le_max_right U _).trans ak),
        (Nat.le_floor_iff lr').mp (kb.trans (min_le_right _ _))⟩
  by_cases ab : a ≤ b
  · have left : l ≤ (a:ℝ) := Nat.ceil_le.mp (le_max_right _ _)
    have right : (b:ℝ) ≤ r := (Nat.le_floor_iff lr').mp (min_le_right _ _)
    have sub : Set.Icc (a:ℝ) (b:ℝ) ⊆ Set.Icc l r := Set.Icc_subset_Icc left right
    have inner : B ∩ Icc a b ⊆ Icc a b := fun _ hx => (mem_inter.mp hx).2
    have ss := BrunLag.weighted_count_interval_le (B ∩ Icc a b) (fun k => f k)
      inner hb (by norm_num : (0:ℝ) ≤ 1)
      (fun k hk => value k (sub ⟨Nat.cast_le.mpr (mem_Icc.mp hk).1,
        Nat.cast_le.mpr (mem_Icc.mp hk).2⟩))
      (by
        intro i j k ai kb ij jk
        have ii : (i:ℝ) ∈ Set.Icc l r := sub ⟨Nat.cast_le.mpr ai,Nat.cast_le.mpr (by omega)⟩
        have jj : (j:ℝ) ∈ Set.Icc l r := sub ⟨Nat.cast_le.mpr (by omega),Nat.cast_le.mpr (by omega)⟩
        have kk : (k:ℝ) ∈ Set.Icc l r := sub ⟨Nat.cast_le.mpr (by omega),Nat.cast_le.mpr kb⟩
        rcases mono with up | dn
        · exact (min_le_left _ _).trans (up ii jj (Nat.cast_le.mpr ij))
        · exact (min_le_right _ _).trans (dn jj kk (Nat.cast_le.mpr jk)))
      (by
        intro i j ai ij jb
        have ss : Icc i j ⊆ Icc a b := fun k hk =>
          mem_Icc.mpr ⟨ai.trans (mem_Icc.mp hk).1,(mem_Icc.mp hk).2.trans jb⟩
        rw [inter_assoc,inter_eq_right.mpr ss]
        exact count ((le_max_left _ _).trans ai) ij (jb.trans (min_le_left _ _)))
    have ii := sum_Icc_le_integral_add_one ab (fun x hx => (value x (sub hx)).2)
      (mono.imp (fun h => h.mono sub) (fun h => h.mono sub))
    have jj : (∫ x in (a:ℝ)..(b:ℝ), f x) ≤ ∫ x in l..r, f x :=
      integral_mono_interval left (Nat.cast_le.mpr ab) right
        ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono
          (fun x hx => (value x ⟨hx.1.le,hx.2⟩).1)) integ
    rw [equal]
    exact ss.trans (by
      rw [mul_one]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (ii.trans (add_le_add_left jj _)) ha) _)
  · have empty : Icc a b = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr (fun k hk => ab ?_)
      exact (mem_Icc.mp hk).1.trans (mem_Icc.mp hk).2
    rw [equal,empty,inter_empty,sum_empty]
    exact add_nonneg (mul_nonneg ha (add_nonneg
      (integral_nonneg lr (fun x hx => (value x hx).1)) zero_le_one)) hb

private theorem scaled_integrable {c a b : ℝ} (cp : 0 < c) (ap : 0 < a) (bp : 0 < b) :
    IntervalIntegrable (fun x => weight (c*x)) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply weight_continuousOn.comp (by fun_prop)
  intro x hx
  exact mul_pos cp (lt_of_lt_of_le (lt_min ap bp) hx.1)

private theorem scaled_antitone {c a b : ℝ} (cp : 0 < c) (ap : 0 < a) (hi : c*b ≤ √2) :
    AntitoneOn (fun x => weight (c*x)) (Set.Icc a b) := by
  intro x hx y hy xy
  have xp := mul_pos cp (ap.trans_le hx.1)
  have yp := mul_pos cp (ap.trans_le hy.1)
  change weight (c*y) ≤ weight (c*x)
  rw [weight_low xp ((mul_le_mul_of_nonneg_left hx.2 cp.le).trans hi),
    weight_low yp ((mul_le_mul_of_nonneg_left hy.2 cp.le).trans hi)]
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left zero_le_one xp (mul_le_mul_of_nonneg_left xy cp.le)) _

private theorem scaled_monotone {c a b : ℝ} (cp : 0 < c) (lo : √2 ≤ c*a) :
    MonotoneOn (fun x => weight (c*x)) (Set.Icc a b) := by
  intro x hx y hy xy
  have xx := lo.trans (mul_le_mul_of_nonneg_left hx.1 cp.le)
  change weight (c*x) ≤ weight (c*y)
  rw [weight_high xx,weight_high (lo.trans (mul_le_mul_of_nonneg_left hy.1 cp.le))]
  exact pow_le_pow_left₀ (div_nonneg ((sqrt_nonneg _).trans xx) (by norm_num))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left xy cp.le) (by norm_num)) _

private theorem slice_split_le (B : Finset ℕ) {a b t : ℝ}
    {f : ℝ → ℝ} (nn : ∀ x, 0 ≤ f x) :
    (∑ k ∈ slice B a b, f k) ≤
      (∑ k ∈ slice B a t, f k) + (∑ k ∈ slice B t b, f k) := by
  classical
  have sub : slice B a b ⊆ slice B a t ∪ slice B t b := by
    intro k hk
    obtain ⟨hk,ak,kb⟩ := mem_filter.mp hk
    rcases le_total (k:ℝ) t with kt | tk
    · exact mem_union_left _ (mem_filter.mpr ⟨hk,ak,kt⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hk,tk,kb⟩)
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => nn _)).trans ?_
  have eq := sum_union_inter (s₁ := slice B a t) (s₂ := slice B t b) (f := fun k => f k)
  linarith only [eq, sum_nonneg (s := slice B a t ∩ slice B t b) (fun k _ => nn (k:ℝ))]

/-- A product-bit slice is bounded by a continuous main term, the error
of at most two integer samples and two additive local count errors. -/
theorem weighted_slice_bound {U : ℕ} {B : Finset ℕ}
    (box : B ⊆ Ico U (2*U)) {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β)
    (count : ∀ {l r : ℕ}, U ≤ l → l ≤ r → r ≤ 2*U-1 →
      ((B ∩ Icc l r).card:ℝ) ≤ α*(Icc l r).card+β)
    {c a b : ℝ} (cp : 0 < c) (ab : a ≤ b) (lo : 1 ≤ c*a) (hi : c*b ≤ 2) :
    (∑ k ∈ slice B a b, weight (c*k)) ≤ α*((∫ x in a..b, weight (c*x))+2)+2*β := by
  have ap : 0 < a := pos_of_mul_pos_right (zero_lt_one.trans_le lo) cp.le
  have bp := ap.trans_le ab
  have piece {l r : ℝ} (al : a ≤ l) (lr : l ≤ r) (rb : r ≤ b)
      (mono : MonotoneOn (fun x => weight (c*x)) (Set.Icc l r) ∨
        AntitoneOn (fun x => weight (c*x)) (Set.Icc l r)) :
      (∑ k ∈ slice B l r, weight (c*k)) ≤
        α*((∫ x in l..r, weight (c*x))+1)+β := by
    have lp := ap.trans_le al
    have rp := lp.trans_le lr
    refine slice_count_le box ha hb count lp.le lr (scaled_integrable cp lp rp) ?_ mono
    exact fun x hx => ⟨weight_nonneg _,weight_le_one
      ⟨lo.trans (mul_le_mul_of_nonneg_left (al.trans hx.1) cp.le),
        (mul_le_mul_of_nonneg_left (hx.2.trans rb) cp.le).trans hi⟩⟩
  by_cases low : c*b ≤ √2
  · have m := piece le_rfl ab le_rfl (Or.inr (scaled_antitone cp ap low))
    linarith only [m,ha,hb]
  by_cases high : √2 ≤ c*a
  · have m := piece le_rfl ab le_rfl (Or.inl (scaled_monotone cp high))
    linarith only [m,ha,hb]
  let t := √(2:ℝ)/c
  have ct : c*t = √2 := by
    dsimp [t]
    field_simp [cp.ne']
  have at' : a ≤ t := by
    apply (mul_le_mul_iff_of_pos_left cp).mp
    rw [ct]
    exact le_of_not_ge high
  have tb : t ≤ b := by
    apply (mul_le_mul_iff_of_pos_left cp).mp
    rw [ct]
    exact le_of_not_ge low
  have tp := ap.trans_le at'
  have left := piece le_rfl at' tb (Or.inr (scaled_antitone cp ap ct.le))
  have right := piece at' tb le_rfl (Or.inl (scaled_monotone cp ct.ge))
  have split := slice_split_le B (a := a) (b := b) (t := t) (f := fun x => weight (c*x))
    (fun _ => weight_nonneg _)
  have joined := integral_add_adjacent_intervals (scaled_integrable cp ap tp) (scaled_integrable cp tp bp)
  have h := add_le_add left right
  have hcalc : α*((∫ x in a..t, weight (c*x))+1)+β +
      (α*((∫ x in t..b, weight (c*x))+1)+β) =
      α*((∫ x in a..b, weight (c*x))+2)+2*β := by rw [← joined]; ring
  exact split.trans (h.trans_eq hcalc)

/-- The larger of the two squared Fourier coefficients at the location
of a product integer within its bit. -/
def productWeight (r k : ℕ) : ℝ :=
  if k < 2^(r+1) then weight ((k:ℝ)/(2:ℝ)^r) else weight ((k:ℝ)/(2:ℝ)^(r+1))

theorem productWeight_nonneg (r k : ℕ) : 0 ≤ productWeight r k := by
  unfold productWeight
  split <;> exact weight_nonneg _

private abbrev epsilon31 : ℝ := 151.3/(31:ℝ)^4

/-- The two physical product-bit weights cost jointly at most .75 of
one prime density length, uniformly for each fixed admissible modulus. -/
theorem fixed_modulus_bound (theta : Theta4) {q j : ℕ} (hq : 47 ≤ q) {B : Finset ℕ}
    (box : B ⊆ Ico (2^q) (2*2^q)) (prime : ∀ p ∈ B, p.Prime)
    {d : ℕ} (hd : d ∈ Ico (2^j) (2*2^j)) :
    (∑ p ∈ B, productWeight (q+j) (p*d)) ≤ (0.75/(0.69*(q:ℝ)))*(2:ℝ)^q := by
  let U := (2:ℕ)^q
  let S := (2:ℕ)^j
  let s := (d:ℝ)/(S:ℝ)
  let c := s/(U:ℝ)
  let t := 2/c
  let density := 0.69*(q:ℝ)
  let α := 1/density
  let β := 4*(U:ℝ)*epsilon31/density
  have up : 0 < (U:ℝ) := by dsimp [U]; positivity
  have sp : 0 < (S:ℝ) := by dsimp [S]; positivity
  have dl : (S:ℝ) ≤ d := by exact_mod_cast (mem_Ico.mp hd).1
  have dr : (d:ℝ) ≤ 2*(S:ℝ) := by exact_mod_cast (mem_Ico.mp hd).2.le
  have slo : 1 ≤ s := (le_div_iff₀ sp).mpr (by simpa using dl)
  have shi : s ≤ 2 := (div_le_iff₀ sp).mpr dr
  have sr := zero_lt_one.trans_le slo
  have cp : 0 < c := div_pos sr up
  have cu : c*(U:ℝ) = s := by dsimp [c]; field_simp [up.ne']
  have ct : c*t = 2 := by dsimp [t]; field_simp [cp.ne']
  have ul : (U:ℝ) ≤ t := (mul_le_mul_iff_of_pos_left cp).mp (cu ▸ ct ▸ shi)
  have ur : t ≤ 2*(U:ℝ) := (mul_le_mul_iff_of_pos_left cp).mp (by rw [ct]; rw [show c*(2*(U:ℝ)) = 2*(c*(U:ℝ)) by ring,cu]; linarith only [slo])
  have qpos : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  have denspos : 0 < density := by dsimp [density]; positivity
  have ha : 0 ≤ α := by dsimp [α]; positivity
  have hb : 0 ≤ β := by dsimp [β,epsilon31]; positivity
  have count {a b : ℕ} (ua : U ≤ a) (ab : a ≤ b) (bu : b ≤ 2*U-1) :
      ((B ∩ Icc a b).card:ℝ) ≤ α*(Icc a b).card+β :=
    WeightedAxisNorms.prime_local_count theta hq prime ua ab bu
  have lo := weighted_slice_bound box ha hb count cp ul
    (cu.symm ▸ slo) (ct.le)
  have hi := weighted_slice_bound box ha hb count (half_pos cp) ur
    (show 1 ≤ (c/2)*t by rw [show c/2*t = (c*t)/2 by ring,ct]; norm_num)
    (show c/2*(2*(U:ℝ)) ≤ 2 by ring_nf; exact cu.symm ▸ shi)
  let K := (2:ℕ)^(q+j)
  have kr : (K:ℝ) = (U:ℝ)*(S:ℝ) := by dsimp [K,U,S]; rw [pow_add,Nat.cast_mul]
  have kp : 0 < (K:ℝ) := kr ▸ mul_pos up sp
  have dK : c*(K:ℝ) = d := by rw [kr]; dsimp [c,s]; field_simp [sp.ne',up.ne']
  have scaled (p : ℕ) :
      c*(p:ℝ) = ((p*d:ℕ):ℝ)/(2:ℝ)^(q+j) := by
    have cast : (K:ℝ) = (2:ℝ)^(q+j) := by simp [K]
    rw [← cast]
    rw [Nat.cast_mul, ← dK]
    field_simp [kp.ne']
  have scaled_high (p : ℕ) :
      (c/2)*(p:ℝ) = ((p*d:ℕ):ℝ)/(2:ℝ)^(q+j+1) := by
    rw [show c/2*(p:ℝ) = (c*(p:ℝ))/2 by ring, scaled, pow_succ, div_div]
  have bit_lt (p : ℕ) :
      p*d < 2^(q+j+1) ↔ (p:ℝ) < t := by
    rw [← mul_lt_mul_iff_of_pos_left cp,ct, scaled,div_lt_iff₀ (by positivity), ← pow_succ']
    exact_mod_cast (Iff.rfl : p*d < 2^(q+j+1) ↔ p*d < 2^(q+j+1))
  have sum_le := add_le_add lo hi
  have boxes :
      (∑ p ∈ B, productWeight (q+j) (p*d)) ≤
        (∑ p ∈ slice B (U:ℝ) t, weight (c*p)) +
        (∑ p ∈ slice B t (2*(U:ℝ)), weight (c/2*p)) := by
    simp only [slice, sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have pp := mem_Ico.mp (box hp)
    have pl : (U:ℝ) ≤ p := by exact_mod_cast pp.1
    have pr : (p:ℝ) ≤ 2*(U:ℝ) := by exact_mod_cast pp.2.le
    unfold productWeight
    by_cases bit : p*d < 2^(q+j+1)
    · rw [ite_eq_left bit, ite_eq_left (show (p:ℝ) ∈ Set.Icc (U:ℝ) t from ⟨pl,((bit_lt p).mp bit).le⟩), ← scaled]
      exact le_add_of_nonneg_right (by split <;> first | exact weight_nonneg _ | exact le_rfl)
    · rw [ite_eq_right bit, ite_eq_left (show (p:ℝ) ∈ Set.Icc t (2*(U:ℝ)) from ⟨le_of_not_gt (fun h => bit ((bit_lt p).mpr h)),pr⟩), ← scaled_high]
      exact le_add_of_nonneg_left (by split <;> first | exact weight_nonneg _ | exact le_rfl)
  have i₀ : (∫ x in (U:ℝ)..t, weight (c*x)) = c⁻¹ * ∫ x in s..2, weight x := by
    rw [integral_comp_mul_left weight cp.ne',cu,ct,smul_eq_mul]
  have i₁ : (∫ x in t..2*(U:ℝ), weight (c/2*x)) =
      2*c⁻¹ * ∫ x in 1..s, weight x := by
    rw [integral_comp_mul_left weight (half_pos cp).ne',smul_eq_mul,
      show c/2*t = 1 by rw [show c/2*t = c*t/2 by ring,ct]; norm_num,
      show c/2*(2*(U:ℝ)) = s by ring_nf; exact cu]
    rw [show (c/2)⁻¹ = 2*c⁻¹ by field_simp [cp.ne']]
  have integral_join :
      (∫ x in (U:ℝ)..t, weight (c*x)) + (∫ x in t..2*(U:ℝ), weight (c/2*x)) =
        (U:ℝ)*occupancyIntegral s := by
    have joined := integral_add_adjacent_intervals (a := 1) (b := s) (c := 2)
      (weight_integrable (by norm_num) sr) (weight_integrable sr (by norm_num))
    rw [i₀,i₁,occupancyIntegral,← integral_full, ← joined]
    dsimp [c]
    field_simp [sr.ne',up.ne']
    ring
  have integrals_le := mul_le_mul_of_nonneg_left (occupancyIntegral_bound slo shi) up.le
  have us : (1024:ℝ) ≤ U := by
    exact_mod_cast (show 1024 ≤ U from (by decide : 1024 ≤ (2:ℕ)^47).trans
      (Nat.pow_le_pow_right (by decide) hq))
  have finish :
      α*((U:ℝ)*occupancyIntegral s+4)+4*β ≤ (0.75/density)*(U:ℝ) := by
    apply (mul_le_mul_iff_of_pos_right denspos).mp
    dsimp [α,β]
    field_simp [denspos.ne']
    norm_num [epsilon31] at integrals_le ⊢
    linarith only [integrals_le,us]
  refine boxes.trans (sum_le.trans ?_)
  have cast : (U:ℝ) = (2:ℝ)^q := by simp [U]
  rw [← cast]
  refine le_trans (le_of_eq ?_) finish
  rw [← integral_join]
  ring

/-- Joint occupancy of the physical low and high product bits. The
high-bit length is twice the low-bit length, so its density enters
with coefficient two. -/
theorem joint_occupancy (theta : Theta4) {q j : ℕ} (hq : 47 ≤ q) {B D : Finset ℕ}
    (Bbox : B ⊆ Ico (2^q) (2*2^q)) (Dbox : D ⊆ Ico (2^j) (2*2^j))
    (prime : ∀ p ∈ B, p.Prime) {tau : ℝ} (tau_count : (D.card:ℝ) ≤ tau*(2:ℝ)^j) :
    (∑ k ∈ AdaptivePairAxis.lowBit B D (q+j), weight ((k:ℝ)/(2:ℝ)^(q+j)))/(2:ℝ)^(q+j) +
      2*(∑ k ∈ AdaptivePairAxis.highBit B D (q+j), weight ((k:ℝ)/(2:ℝ)^(q+j+1)))/(2:ℝ)^(q+j+1)
      ≤ (0.75/(0.69*(q:ℝ)))*tau := by
  classical
  let b := 0.75/(0.69*(q:ℝ))
  have bnonneg : 0 ≤ b := by dsimp [b]; positivity
  let K := (2:ℝ)^(q+j)
  have kp : 0 < K := by dsimp [K]; positivity
  let u := ∑ k ∈ AdaptivePairAxis.lowBit B D (q+j), weight ((k:ℝ)/(2:ℝ)^(q+j))
  let v := ∑ k ∈ AdaptivePairAxis.highBit B D (q+j), weight ((k:ℝ)/(2:ℝ)^(q+j+1))
  have eq : u/K+2*v/(2:ℝ)^(q+j+1) = (u+v)/K := by
    rw [pow_succ]
    change u/K+2*v/(K*2) = (u+v)/K
    field_simp [kp.ne']
  have sums : u+v = ∑ k ∈ AdaptivePairAxis.product B D, productWeight (q+j) k := by
    rw [show u = ∑ k ∈ AdaptivePairAxis.lowBit B D (q+j), weight ((k:ℝ)/(2:ℝ)^(q+j)) from rfl,
      show v = ∑ k ∈ AdaptivePairAxis.highBit B D (q+j), weight ((k:ℝ)/(2:ℝ)^(q+j+1)) from rfl]
    simp only [AdaptivePairAxis.lowBit,AdaptivePairAxis.highBit,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    unfold productWeight
    by_cases h : k < 2^(q+j+1)
    · simp [h,not_le_of_gt h]
    · simp [h,le_of_not_gt h]
  change u/K+2*v/(2:ℝ)^(q+j+1) ≤ b*tau
  rw [eq,sums]
  apply (div_le_iff₀ kp).mpr
  calc
    _ ≤ ∑ r ∈ B ×ˢ D, productWeight (q+j) (r.1*r.2) :=
      sum_image_le_of_nonneg (fun _ _ => productWeight_nonneg _ _)
    _ ≤ (D.card:ℝ)*(b*(2:ℝ)^q) := by
      rw [sum_product_right, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum (fun _ hd => fixed_modulus_bound theta hq Bbox prime (Dbox hd))
    _ ≤ (tau*(2:ℝ)^j)*(b*(2:ℝ)^q) := by
      exact mul_le_mul_of_nonneg_right tau_count (mul_nonneg bnonneg (by positivity))
    _ = b*tau*K := by dsimp [K]; rw [pow_add]; ring

/-- The same joint bound applies to any pair of squared coefficient
functions majorized by the frequency-independent envelope. -/
theorem joint_occupancy_of_weights (theta : Theta4) {q j : ℕ} (hq : 47 ≤ q) {B D : Finset ℕ}
    (Bbox : B ⊆ Ico (2^q) (2*2^q)) (Dbox : D ⊆ Ico (2^j) (2*2^j))
    (prime : ∀ p ∈ B, p.Prime) {tau : ℝ} (tau_count : (D.card:ℝ) ≤ tau*(2:ℝ)^j)
    {w₀ w₁ : ℕ → ℝ}
    (hw₀ : ∀ k ∈ AdaptivePairAxis.lowBit B D (q+j),
      w₀ k ≤ weight ((k:ℝ)/(2:ℝ)^(q+j)))
    (hw₁ : ∀ k ∈ AdaptivePairAxis.highBit B D (q+j),
      w₁ k ≤ weight ((k:ℝ)/(2:ℝ)^(q+j+1))) :
    (∑ k ∈ AdaptivePairAxis.lowBit B D (q+j), w₀ k)/(2:ℝ)^(q+j) +
      2*(∑ k ∈ AdaptivePairAxis.highBit B D (q+j), w₁ k)/(2:ℝ)^(q+j+1)
      ≤ 0.75*(1.001/(0.69*(q:ℝ)))*tau := by
  have base := joint_occupancy theta hq Bbox Dbox prime tau_count
  have upper := add_le_add
    (div_le_div_of_nonneg_right (sum_le_sum hw₀) (by positivity : (0:ℝ) ≤ 2^(q+j)))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_le_sum hw₁) (by norm_num : (0:ℝ) ≤ 2))
      (by positivity : (0:ℝ) ≤ 2^(q+j+1)))
  refine (upper.trans base).trans ?_
  have tau_nonneg : 0 ≤ tau :=
    nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans tau_count) (by positivity)
  have q_pos : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  have den_pos : 0 < 0.69*(q:ℝ) := by positivity
  apply mul_le_mul_of_nonneg_right _ tau_nonneg
  apply (mul_le_mul_iff_of_pos_right den_pos).mp
  field_simp [den_pos.ne']
  norm_num

theorem sq_coeff_le_weight {u : ℝ} (b : Bool) :
    (if b then (1/u)^2 else (u/2)^2) ≤ weight u := by
  cases b <;> simp [weight]

end

end OppermannP2.AdaptivePairOccupancy
