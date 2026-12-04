import OppermannP2.Analytic.TailA8Upstream
import OppermannP2.Analytic.TailA10Certificates

/-!
The numerical slab arguments are read from the proof terms of the compiled
Legendre certificates. The analytic comparison uses the Oppermann height
and the corrected physical sieve bound.

After building the optional A8 bridge, build this file with the same
Legendre build prefix on `LEAN_PATH`. The first numeric certificate is
checked separately in `TailA10First.lean`.
-/

namespace OppermannP2.TailA10Upstream

open LegendreP2 ScoredSieve ScoredSieve.Model ScoredSieve.Design
open Finset Real Rosser Rosser.Groups Rosser.Groups.VectorWords
open scoped Nat

noncomputable section

private def ordinary (L : ℝ) (cap : ℕ) :=
  atThreshold cap (exp ((31/250:ℝ)*L))

private def mainAt (L : ℝ) (P : Finset ℕ) (ss : List SieveStep) : ℝ :=
  let B := model ss
  let v := density mass ss
  let base := ⌊(11/20:ℝ)*L/delta⌋₊
  let rank (p : ℕ) := ⌊height (log (p:ℝ)/L)*L/delta⌋₊
  (112/125)*(B.lower base/v) - ∑ p ∈ P, TailA8Upstream.markCharge L p*(B.upper (rank p)/v)

/-- The normalized ordinary-minus-marked model at any physical height. -/
def actualMain (L : ℝ) (cap : ℕ) : ℝ :=
  mainAt L (TailA8Upstream.markedPrimes L) (ordinary L cap)

private def Enclosing (L : ℝ) (lo hi : ℕ) : Prop :=
  ((lo-1:ℕ):ℝ) ≤ (62/125:ℝ)*L/log 2 ∧ (62/125:ℝ)*L/log 2 ≤ hi

private theorem encloses {L : ℝ} (hL : 0 ≤ L) {lo hi : ℕ}
    (hl : lo ≤ TailEarlyRows.cutoffScore L) (hr : TailEarlyRows.cutoffScore L ≤ hi) :
    Enclosing L lo hi := by
  let s := (62/125:ℝ)*L/log 2
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have up : s ≤ (hi:ℝ) := Nat.ceil_le.mp hr
  refine ⟨?_, up⟩
  by_cases h : 1 ≤ lo
  · have a : (lo:ℝ) ≤ (⌈s⌉₊:ℝ) := Nat.cast_le.mpr hl
    have b := Nat.ceil_lt_add_one hs
    rw [Nat.cast_sub h, Nat.cast_one]
    linarith only [a,b]
  · have h0 : lo-1 = 0 := by omega
    rwa [h0, Nat.cast_zero]

private theorem cutoff_fits {L : ℝ} {lo hi : ℕ} (enc : Enclosing L lo hi) :
    (exp ((31/250:ℝ)*L))^4 ≤ (2:ℝ)^hi := by
  have logp : 0 < log 2 := log_pos (by norm_num)
  have gain := (div_le_iff₀ logp).mp enc.2
  have en : exp ((hi:ℕ)*log 2) = (2:ℝ)^hi := by
    rw [exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2)]
  rw [← exp_nat_mul, ← en, exp_le_exp]
  norm_num
  linarith only [gain]

private theorem level_window {L : ℝ} {lo hi a b : ℕ} {h : ℝ}
    (hL : 0 ≤ L) (enc : Enclosing L lo hi) (lower : scale a ≤ h) (upper : h ≤ scale b) :
    (lo-1)*a/U ≤ ⌊h*L/delta⌋₊ ∧ ⌊h*L/delta⌋₊ ≤ hi*b/U := by
  let s := (62/125:ℝ)*L/log 2
  have logp : 0 < log 2 := log_pos (by norm_num)
  have rescale (k : ℕ) : scale k*L/delta = s*((k:ℝ)/U) := by
    norm_num [scale, delta, s, den, U]
    field_simp [logp.ne']
    ring
  have low : ((((lo-1)*a:ℕ):ℝ)/U) ≤ h*L/delta := calc
    _ = ((lo-1:ℕ):ℝ)*((a:ℝ)/U) := by rw [Nat.cast_mul]; ring
    _ ≤ s*((a:ℝ)/U) := mul_le_mul_of_nonneg_right enc.1 (by positivity)
    _ = scale a*L/delta := (rescale a).symm
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right lower hL) delta_pos.le
  have high : h*L/delta ≤ (((hi*b:ℕ):ℝ)/U) := calc
    _ ≤ scale b*L/delta := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right upper hL) delta_pos.le
    _ = s*((b:ℝ)/U) := rescale b
    _ ≤ (hi:ℝ)*((b:ℝ)/U) := mul_le_mul_of_nonneg_right enc.2 (by positivity)
    _ = _ := by rw [Nat.cast_mul]; ring
  exact ⟨by simpa only [Nat.floor_div_eq_div] using Nat.floor_mono low,
    by simpa only [Nat.floor_div_eq_div] using Nat.floor_mono high⟩

private theorem mark_window {L t : ℝ} {lo hi k : ℕ} (hL : 0 ≤ L)
    (enc : Enclosing L lo hi) (hk : k < 1024)
    (loc : scale (left k) ≤ t ∧ t ≤ scale (right k)) :
    (lo-1)*raw (right k)/U ≤ ⌊height t*L/delta⌋₊ ∧
      ⌊height t*L/delta⌋₊ ≤ hi*raw (left k)/U := by
  obtain ⟨_, h1, h2, _, _⟩ := cells hk
  apply level_window hL enc
  · rw [scale_raw h2]
    exact height_anti loc.2
  · rw [scale_raw (h1.le.trans h2)]
    exact height_anti loc.1

private theorem marked_bin (theta : DyadicPrimeMass.Theta4) {L : ℝ} (hL : 2490 ≤ L)
    {k : ℕ} (hk : k < 1024) (P : Finset ℕ)
    (member : ∀ p ∈ P, p.Prime ∧ scale (left k) ≤ log (p:ℝ)/L ∧ log (p:ℝ)/L ≤ scale (right k)) :
    (∑ p ∈ P, TailA8Upstream.markCharge L p) ≤ frac (massNum k) := by
  have Lp : 0 < L := by linarith only [hL]
  obtain ⟨ul, lr, rv, lf, wl⟩ := cells hk
  have start : (31/250:ℝ) ≤ scale (left k) := by
    have eq : scale U = (31/250:ℝ) := by norm_num [u_scale, NestedModel.u]
    exact eq ▸ scale_mono ul
  have stop : scale (right k) ≤ (125/263:ℝ) := by
    have eq : scale Vnum = (125/263:ℝ) := by norm_num [v_scale, NestedModel.v, NestedModel.b]
    exact eq ▸ scale_mono rv
  have ordered := scale_mono lr.le
  have estimate := TailEarlyRows.marked_prime_bin
    (ExplicitPrimeEstimates.canonical_reciprocal_bound theta).2 hL start ordered stop P (by
      intro p hp
      obtain ⟨prime, low, high⟩ := member p hp
      have pos : (0:ℝ) < p := by exact_mod_cast prime.pos
      have lo' := (le_div_iff₀ Lp).mp low
      have hi' := (div_le_iff₀ Lp).mp high
      rw [mul_comm] at lo' hi'
      exact ⟨prime, (le_log_iff_exp_le pos).mp lo', (log_le_iff_le_exp pos).mp hi'⟩)
  have denN : 0 < den := by decide
  have lp : 0 < left k := (show 0 < U by decide).trans_le ul
  have lpR : (0:ℝ)<left k := by exact_mod_cast lp
  have floor : ⌊2500*scale (left k)⌋₊ = logFloor k := by
    unfold scale logFloor
    rw [←mul_div_assoc]
    have cast : (2500:ℝ)*(left k:ℝ) = ((left k*2500:ℕ):ℝ) := by push_cast; ring
    rw [cast, Nat.floor_div_eq_div]
  have reciprocal :
      (scale (right k)-scale (left k))/scale (left k)+5/(logFloor k:ℝ)^3 ≤ frac (massUpper k) := by
    have a := (rounded (Q*(right k-left k)) (left k) lp).2
    have b := (rounded (5*Q) ((logFloor k)^3) (Nat.pow_pos lf)).2
    simp only [Nat.cast_mul, Nat.cast_sub lr.le, Nat.cast_ofNat, Nat.cast_pow] at a b
    unfold frac massUpper
    rw [Nat.cast_add]
    apply (le_div_iff₀ Q_pos).mpr
    calc
      _ = (Q:ℝ)*((right k:ℝ)-left k)/(left k:ℝ)+5*Q/(logFloor k:ℝ)^3 := by
        have eq : (scale (right k)-scale (left k))/scale (left k) =
            ((right k:ℝ)-left k)/(left k:ℝ) := by
          unfold scale
          field_simp [den_pos.ne', lpR.ne']
        rw [eq]
        ring
      _ ≤ _ := add_le_add a b
  have weight : 1-(263/125:ℝ)*scale (left k) ≤ frac (weightUpper k) := by
    refine (le_div_iff₀ Q_pos).mpr ?_
    simp only [weightUpper, Nat.cast_sub wl]
    have f := (rounded (Q*263*left k) (125*den) (by positivity)).1
    push_cast at f
    calc
      _ = (Q:ℝ)-(Q:ℝ)*263*left k/(125*den) := by
        unfold scale
        field_simp [den_pos.ne']
      _ ≤ _ := sub_le_sub_left f _
  have pos : (0:ℝ) ≤ (scale (right k)-scale (left k))/scale (left k)+5/(logFloor k:ℝ)^3 := by
    have hl : 0 ≤ scale (left k) := (by norm_num : (0:ℝ) ≤ 31/250).trans start
    exact add_nonneg (div_nonneg (sub_nonneg.mpr ordered) hl) (by positivity)
  apply estimate.trans
  rw [floor]
  exact (mul_le_mul weight reciprocal pos (by unfold frac; positivity)).trans
    (frac_mul_up _ _)

private theorem normalized_le (bt : TailA8Sound.ButheA8) (theta : DyadicPrimeMass.Theta4)
    {Z l r bound j : ℕ} {w : Words} (done_ : run Z = some w) (cap : Z ≤ 8192)
    {b : Bool} (h : maxOK (w.side b) l r bound = true) (lower : l ≤ j) (upper : j ≤ r) (z : ℝ) :
    relative (atThreshold Z z) b j ≤ frac bound := by
  have endp : r < levels := by
    have hd := h
    simp only [maxOK, Bool.and_eq_true, decide_eq_true_eq] at hd
    exact hd.1.2.1
  have le := TailA8Sound.physical bt theta done_ cap le_rfl (upper.trans_lt endp) b z
  have eq : state Z = w := by simp [state, done_]
  rw [eq] at le
  exact le.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (maxOK_bound h lower upper)) (Nat.cast_nonneg _))

private theorem rounded_gain {minus : ℕ} (ok : minus ≤ Q) :
    frac (gain minus) ≤ (112/125)*(1-frac minus) := by
  have f := (rounded ((Q-minus)*(375-263)) 125 (by decide)).1
  simp only [show (375-263:ℕ)=112 by decide, Nat.cast_mul, Nat.cast_sub ok, Nat.cast_ofNat] at f
  calc
    _ ≤ (((Q:ℝ)-minus)*112/125)/(Q:ℝ) := div_le_div_of_nonneg_right f Q_pos.le
    _ = _ := by unfold frac; field_simp [Q_pos.ne']

/-- Turn the directed ordinary and marked error bounds into the physical
main-term inequality at the chosen slab's score and real height. -/
theorem actualMain_of_window_bounds
    (theta : DyadicPrimeMass.Theta4) {L floor : ℝ} (hL : 2490 ≤ L) {lo hi minus bounds target : ℕ}
    (lower : lo ≤ TailEarlyRows.cutoffScore L) (upper : TailEarlyRows.cutoffScore L ≤ hi)
    (ok : minus ≤ Q) (eq : net minus (boundAt bounds) = target)
    (floor_nonneg : 0 ≤ floor) (pass : floor < frac target)
    (base : ∀ {j : ℕ}, (lo-1)*Gnum/U ≤ j → j ≤ hi*Gnum/U →
      relative (atThreshold hi (exp ((31/250:ℝ)*L))) false j ≤ frac minus)
    (marks : ∀ k < 1024, ∀ {j : ℕ}, (lo-1)*raw (right k)/U ≤ j → j ≤ hi*raw (left k)/U →
      relative (atThreshold hi (exp ((31/250:ℝ)*L))) true j ≤ frac (boundAt bounds k)) :
    floor < actualMain L hi := by
  classical
  have Lp : 0 < L := by linarith only [hL]
  have enc := encloses Lp.le lower upper
  let ss := ordinary L hi
  let V := density mass ss
  let B := model ss
  let j := ⌊(11/20:ℝ)*L/delta⌋₊
  let rank (p : ℕ) := ⌊height (log (p:ℝ)/L)*L/delta⌋₊
  let P := TailA8Upstream.markedPrimes L
  let charge := TailA8Upstream.markCharge L
  let plus := boundAt bounds
  have Vpos : 0 < V := by
    change 0 < density mass (atThreshold hi (exp ((31/250:ℝ)*L)))
    rw [TailA8Upstream.threshold_density (cutoff_fits enc)]
    exact BlockSieve.V_pos (fun p hp => (Nat.mem_primesBelow.mp hp).2)
  have g : scale Gnum = (11/20:ℝ) := by norm_num [g_scale, NestedModel.G]
  have ji := level_window Lp.le enc g.le g.ge
  have baseRel : (V-B.lower j)/V ≤ frac minus := by
    have err := base ji.1 ji.2
    simpa [relative, error, dir, Rosser.Groups.read, B, V, ss, ordinary] using err
  rw [sub_div, div_self Vpos.ne'] at baseRel
  have credit : frac (gain minus) ≤ (112/125)*(B.lower j/V) :=
    (rounded_gain ok).trans (mul_le_mul_of_nonneg_left (by linarith only [baseRel]) (by norm_num))
  have physical (p : ℕ) (hp : p∈P) :
      p.Prime ∧ (31/250:ℝ) ≤ log (p:ℝ)/L ∧ log (p:ℝ)/L < (125/263:ℝ) := by
    obtain ⟨prime, small, large⟩ := TailA8Upstream.mem_markedPrimes.mp hp
    have pos : (0:ℝ) < p := by exact_mod_cast prime.pos
    exact ⟨prime, (le_div_iff₀ Lp).mpr ((le_log_iff_exp_le pos).mpr small),
      (div_lt_iff₀ Lp).mpr ((log_lt_iff_lt_exp pos).mpr large)⟩
  have assignment (p : ℕ) (hp : p∈P) :
      ∃k<1024, scale (left k) ≤ log (p:ℝ)/L ∧ log (p:ℝ)/L < scale (right k) := by
    apply ScoredSieve.Design.cover
    · simpa [NestedModel.u] using (physical p hp).2.1
    · simpa [NestedModel.v, NestedModel.b] using (physical p hp).2.2
  let bin (p : ℕ) := if hp : p∈P then (assignment p hp).choose else 0
  have assignment_spec (p : ℕ) (hp : p∈P) :
      bin p < 1024 ∧ scale (left (bin p)) ≤ log (p:ℝ)/L ∧ log (p:ℝ)/L ≤ scale (right (bin p)) := by
    obtain ⟨hk, left, right⟩ := (assignment p hp).choose_spec
    simpa only [bin, dite_eq_left hp] using ⟨hk, left, right.le⟩
  have charge_nonneg (p : ℕ) (hp : p∈P) : 0 ≤ charge p := by
    unfold charge TailA8Upstream.markCharge
    exact div_nonneg (by linarith only [(physical p hp).2.2.le]) (Nat.cast_nonneg _)
  have selected (k p : ℕ) (hp : p∈P.filter (fun p=>bin p=k)) :
      p.Prime ∧ scale (left k) ≤ log (p:ℝ)/L ∧ log (p:ℝ)/L ≤ scale (right k) := by
    obtain ⟨mem, idx⟩ := mem_filter.mp hp
    have loc := (assignment_spec p mem).2
    rw [idx] at loc
    exact ⟨(physical p mem).1, loc⟩
  have markRel (k : ℕ) (hk : k<1024) (p : ℕ) (hp : p∈P.filter (fun p=>bin p=k)) :
      B.upper (rank p)/V ≤ 1+frac (plus k) := by
    have window := mark_window Lp.le enc hk (selected k p hp).2
    have e := marks k hk window.1 window.2
    have e' : (B.upper (rank p) - V)/V ≤ frac (plus k) := by
      simpa [relative, error, dir, Rosser.Groups.read, B, V, ss, ordinary, plus] using e
    rw [sub_div, div_self Vpos.ne'] at e'
    linarith only [e']
  have debit (k : ℕ) (hk : k<1024) :
      (∑ p ∈ P.filter (fun p=>bin p=k), charge p*(B.upper (rank p)/V)) ≤
        frac (Elementary.up (massNum k*(Q+plus k)) Q) := by
    have fact : 1+frac (plus k) = frac (Q+plus k) := by
      unfold frac
      rw [Nat.cast_add, add_div, div_self Q_pos.ne']
    calc
      _ ≤ ∑ p ∈ P.filter (fun p=>bin p=k), charge p*(1+frac (plus k)) := by
        exact sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (markRel k hk p hp)
          (charge_nonneg p (mem_filter.mp hp).1))
      _ = (∑ p ∈ P.filter (fun p=>bin p=k), charge p)*frac (Q+plus k) := by
        rw [sum_mul, fact]
      _ ≤ frac (massNum k)*frac (Q+plus k) :=
        mul_le_mul_of_nonneg_right (marked_bin theta hL hk _ (selected k)) (by unfold frac; positivity)
      _ ≤ _ := frac_mul_up _ _
  have debits : (∑ p ∈ P, charge p*(B.upper (rank p)/V)) ≤ frac (loss plus) := by
    have maps : ∀ p∈P, bin p∈range 1024 := fun p hp => mem_range.mpr (assignment_spec p hp).1
    rw [←sum_fiberwise_of_maps_to maps]
    apply (sum_le_sum (fun k hk => debit k (mem_range.mp hk))).trans_eq
    simp only [loss, frac, Nat.cast_sum, sum_div]
  have active : 0 < net minus plus := by
    change net minus plus = target at eq
    rw [eq]
    apply Nat.pos_of_ne_zero
    intro zero
    simp [zero,frac] at pass
    exact (not_lt_of_ge floor_nonneg) pass
  have val : frac target = frac (gain minus) - frac (loss plus) := by
    rw [←eq]
    unfold net frac
    rw [Nat.cast_sub (Nat.sub_pos_iff_lt.mp active).le, sub_div]
  apply pass.trans_le
  rw [val]
  exact sub_le_sub credit debits

/-- The archived maxima yield the same real inequality at the actual
Oppermann height and with the corrected A8 input. -/
theorem actualMain_of_certificate
    (buthe : TailA8Sound.ButheA8) (theta : DyadicPrimeMass.Theta4)
    {L : ℝ} (hL : 2490 ≤ L) {lo hi : ℕ}
    (lower : lo ≤ TailEarlyRows.cutoffScore L) (upper : TailEarlyRows.cutoffScore L ≤ hi)
    (certificate : Certified lo hi) :
    0.0063 < actualMain L hi := by
  classical
  obtain ⟨w, minus, bounds, target, done_, total, marks⟩ := certificate
  simp only [totalsOK, Bool.and_eq_true, decide_eq_true_eq] at total
  obtain ⟨⟨cap, ok, eq, pass⟩, base⟩ := total
  have pass' : (0.0063:ℝ) < frac target := by
    have cast : (630:ℝ)*Q < 100000*(target:ℝ) := by exact_mod_cast pass
    exact (lt_div_iff₀ Q_pos).mpr (by linarith only [cast])
  apply actualMain_of_window_bounds theta hL lower upper ok eq (by norm_num) pass'
  · intro j l r
    exact normalized_le (b:=false) buthe theta done_ cap base l r _
  · intro k hk j l r
    exact normalized_le (b:=true) buthe theta done_ cap
      (List.all_eq_true.mp marks k (List.mem_range.mpr hk)) l r _

/-- A certified numerical table gives the actual normalized model bound
throughout the published score range. -/
theorem actualMain_from_slabs
    (buthe : TailA8Sound.ButheA8) (theta : DyadicPrimeMass.Theta4)
    (claims : ∀ i < 240, Certified (Slabs.lo i) (Slabs.hi i))
    {L : ℝ} (hL : 2490 ≤ L) (lower : 1788 ≤ TailEarlyRows.cutoffScore L)
    (upper : TailEarlyRows.cutoffScore L ≤ 6369) :
    ∃ cap, (exp ((31/250:ℝ)*L))^4 ≤ (2:ℝ)^cap ∧ 0.0063 < actualMain L cap := by
  obtain ⟨i, index, lo, hi⟩ := Slabs.covers lower upper
  exact ⟨Slabs.hi i, cutoff_fits (encloses (by linarith only [hL]) lo hi),
    actualMain_of_certificate buthe theta hL lo hi (claims i index)⟩

end
end OppermannP2.TailA10Upstream
