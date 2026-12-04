module

public import LegendreP2.NestedLayerBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace LegendreP2.NestedBJS
open Finset Set MeasureTheory NestedFirstFailure
open scoped Classical
noncomputable section

private def weightedPrimes (ps : List ℕ) (T : ℕ→ℝ) (U : ℝ→ℝ) :=
  (ps.map fun p => t p*density t (ps.filter (· < p))*U (T p)).sum

/-- One integration step using only monotonicity of the integrand. -/
private theorem lower_rectangle {U : ℝ→ℝ} {a b : ℝ} (ab : a≤b)
    (anti : AntitoneOn U (Ici a)) (int : IntegrableOn U (Ioi a)) :
    (b-a)*U b ≤ ∫ x in a..b, U x := by
  rw [intervalIntegral.integral_of_le ab,←Real.volume_real_Ioc_of_le ab,←smul_eq_mul,←setIntegral_const]
  apply setIntegral_mono_on (integrableOn_const (measure_Ioc_lt_top.ne)) (int.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
  intro x hx
  exact anti hx.1.le ab hx.2

/-- A positive affine bound on the cumulative prime masses gives a
Stieltjes sum bound. Each prime has unnormalized mass g(p)V(p). -/
private theorem discrete_integral {ps : List ℕ} (ord : ps.Pairwise (· > ·))
    (T : ℕ→ℝ) (U : ℝ→ℝ) (A : ℝ) (apos : 0≤A) (u : ℝ)
    (lower : ∀ p∈ps, u≤T p) (sort : ∀ p∈ps, ∀ q∈ps, q<p → T p≤T q)
    (bound : ∀ p∈ps, density t (ps.filter (· < p))≤A*T p)
    (slack : density t ps≤A*u)
    (anti : AntitoneOn U (Ici u)) (up : ∀ x, u≤x → 0≤U x)
    (int : IntegrableOn U (Ioi u)) :
    weightedPrimes ps T U ≤ (A*u-density t ps)*U u + A*∫ x in Ioi u,U x := by
  induction ps generalizing u with
  | nil =>
    change 0 ≤ _
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr slack) (up _ le_rfl))
      (mul_nonneg apos (setIntegral_nonneg measurableSet_Ioi (fun x hx => up x hx.le)))
  | cons p ps ih =>
    obtain ⟨head,tail⟩:=List.pairwise_cons.mp ord
    have cut (q : ℕ) (h : q∈ps) : (p::ps).filter (· < q)=ps.filter (· < q) := by simp [(head q h).asymm]
    have same : ps.filter (· < p)=ps := List.filter_eq_self.mpr (fun q h => by simpa using head q h)
    have thisCut : (p::ps).filter (· < p)=ps := by simp [same]
    have ux:=lower p List.mem_cons_self
    have ii := int.mono_set (Ioi_subset_Ioi ux)
    have step:=ih tail (T p) (fun q h=>sort p List.mem_cons_self q (.tail _ h) (head q h))
      (fun q h r hr hrq=>sort q (.tail _ h) r (.tail _ hr) hrq)
      (fun q h => (cut q h) ▸ bound q (.tail _ h)) (thisCut ▸ bound p List.mem_cons_self)
      (anti.mono (Ici_subset_Ici.mpr ux)) (fun y hy=>up y (ux.trans hy)) ii
    have R : weightedPrimes (p::ps) T U = t p*density t ps*U (T p)+weightedPrimes ps T U := by
      unfold weightedPrimes; rw [List.map_cons,List.sum_cons,thisCut]
      congr 2; apply List.map_congr_left; intro q h; rw [cut q h]
    have hrect:=mul_le_mul_of_nonneg_left (lower_rectangle ux anti int) apos
    have hslack:=mul_le_mul_of_nonneg_left (anti (le_refl u) ux ux) (sub_nonneg.mpr slack)
    have split:=intervalIntegral.integral_interval_add_Ioi int ii
    rw [R,←split]; change weightedPrimes ps T U ≤ _ at step
    change (A*u-(1-t p)*density t ps)*U (T p) ≤ (A*u-(1-t p)*density t ps)*U u at hslack
    change _ ≤ (A*u-(1-t p)*density t ps)*U u+_
    linarith only [step,hrect,hslack]

/-- The Stieltjes comparison underlying BJS (34), with the exact Euler
measure on the prime list from the sieve domain. The test function accepts
t = log D/log p, so (34) uses U(t)=fₙ₋₁(t−1)+hₙ₋₁(t−1). -/
theorem prime_integral {ps z D} (dom : Domain ps z D) (U : ℝ→ℝ)
    {s : ℝ} (hs : s=Real.log D/Real.log z)
    (anti : AntitoneOn U (Ici s)) (up : ∀ x, s≤x → 0≤U x) (int : IntegrableOn U (Ioi s)) :
    (∑ p ∈ ps.toFinset,t p*density t (ps.filter (· < p))*U (Real.log D/Real.log p)) ≤
      density t ps*((1.0001199-1)*U s+(1.0001199/s)*∫ x in Ioi s,U x) := by
  let T (p : ℕ):=Real.log D/Real.log p
  let A := density t ps*(1.0001199/s)
  have zz := dom.z_ge_two
  have zd := dom.z_le_level
  have lp (p : ℕ) (h : p∈ps) : 0<Real.log p := Real.log_pos (by exact_mod_cast (dom.elements p h).1.one_lt)
  have lz := Real.log_pos (show 1<z by linarith)
  have ld := Real.log_pos (show 1<D by linarith)
  have sp : 0<s := by rw [hs]; positivity
  have den : 0<density t ps := by
    apply List.prod_pos; intro x h; obtain ⟨p,hp,rfl⟩:=List.mem_map.mp h
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (dom.elements p hp).1.one_lt))
  have boundary : A*s=1.0001199*density t ps := by unfold A; field_simp
  have val (p : ℕ) (h : p∈ps) : density t (ps.filter (· < p))≤A*T p := by
    have pp := (dom.elements p h).1
    have keep : ps.toFinset.filter (fun q : ℕ=>¬ q<p)=ps.toFinset.filter (fun q:ℕ => (p:ℝ)≤q ∧ (q:ℝ)<z) := by
      ext q; simp only [mem_filter,List.mem_toFinset,not_lt,Nat.cast_le]
      exact and_congr_right (fun m => (and_iff_left (dom.elements q m).2).symm)
    have ratio := dom.product_bound p z (by exact_mod_cast pp.one_lt) (dom.elements p h).2 le_rfl
    rw [←keep,←density_ratio dom.ordered.nodup (fun q hh=>(dom.elements q hh).1) (fun q=>q<p)] at ratio
    have bound := (div_le_iff₀ den).mp ratio
    apply bound.trans_eq
    unfold A T; rw [hs]; have nz:=(lp p h).ne'; field_simp
  have term:=discrete_integral dom.ordered T U A (by dsimp [A]; positivity) s
    (fun p h=> by rw [hs]; exact div_le_div_of_nonneg_left ld.le (lp p h) (Real.log_le_log (by exact_mod_cast (dom.elements p h).1.pos) (dom.elements p h).2.le))
    (fun p _ q h qq =>div_le_div_of_nonneg_left ld.le (lp q h) (Real.log_le_log (by have:= (dom.elements q h).1.pos; positivity) (by exact_mod_cast qq.le)))
    val (by rw [boundary]; linarith) anti up int
  change (ps.map (fun p=>t p*density t (ps.filter (· < p))*U (T p))).sum≤_ at term
  rw [←List.sum_toFinset _ dom.ordered.nodup] at term
  rw [boundary] at term
  exact term.trans_eq (by dsimp only [A]; ring)

/-- The Euler-product assumption passes to every endpoint reached in a
prime recursion. Both the ordinary interval and the recursive one are
strict at their right endpoints. -/
theorem restrict_domain {ps z D} (dom : Domain ps z D) {a D' : ℝ}
    (ha : 2≤a) (az : a≤z) (ad : a≤D') :
    Domain (ps.filter (fun q : ℕ=>(q:ℝ)<a)) a D' where
  ordered := dom.ordered.sublist (List.filter_sublist ..)
  elements q h := by
    have ⟨m,lt⟩:=List.mem_filter.mp h
    exact ⟨(dom.elements q m).1,of_decide_eq_true lt⟩
  z_ge_two := ha
  z_le_level := ad
  product_bound l h hl lh hh := by
    have all : (ps.filter (fun q:ℕ=>(q:ℝ)<a)).toFinset.filter (fun p:ℕ=>l≤p ∧ (p:ℝ)<h)=
        ps.toFinset.filter (fun p:ℕ=>l≤p ∧ (p:ℝ)<h) := by
      ext p; simp only [mem_filter,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
      exact ⟨fun x=>⟨x.1.1,x.2⟩, fun x=>⟨⟨x.1,x.2.2.trans_le hh⟩,x.2⟩⟩
    rw [all]; exact dom.product_bound l h hl lh (hh.trans az)

def envelope (fn : ℕ→ℝ→ℝ) (T : ℕ→ℝ) (k : ℕ) (s : ℝ) :=
  fn k s + (NestedTau.eps:ℝ)*T (k-1)*damping s

def OneLayer (fn : ℕ→ℝ→ℝ) (T : ℕ→ℝ) (k : ℕ) : Prop := ∀ {ps z D}, Domain ps z D →
  let s:=Real.log D/Real.log z
  (k%2=0 → 2≤s) → layer D ps k < density t ps*envelope fn T k s

/-- BJS (34), including even n at 2≤s≤3, with the previous layer as
induction hypothesis. The input U is precisely the shifted envelope. -/
theorem induction_integral {ps z D} (dom : Domain ps z D) {k : ℕ} (hk : 1≤k)
    {fn : ℕ→ℝ→ℝ} {T : ℕ→ℝ} (prev : OneLayer fn T k) {s : ℝ} (hs : s=Real.log D/Real.log z)
    (s2 : 2≤s) (U : ℝ→ℝ := fun x=>envelope fn T k (x-1))
    (heq : U=fun x=>envelope fn T k (x-1) := by rfl)
    (anti : AntitoneOn U (Ici s)) (up : ∀ x, s≤x → 0≤U x) (int : IntegrableOn U (Ioi s)) :
    layer D ps (k+1) ≤ density t ps*((1.0001199-1)*U s+(1.0001199/s)*∫ x in Ioi s,U x) := by
  have zz:=dom.z_ge_two; have zd:=dom.z_le_level
  have lz:=Real.log_pos (show 1<z by linarith)
  have dp : 0<D := by linarith
  have ld:=Real.log_pos (show 1<D by linarith)
  have zsq : z^2≤D := by
    apply (Real.log_le_log_iff (by positivity) dp).mp
    rw [Real.log_pow]; rw [hs] at s2; exact (le_div_iff₀ lz).mp s2
  rw [layer_recurrence D ps k hk dom.ordered (fun p h=>(dom.elements p h).1.pos)]
  refine (sum_le_sum (g:=fun p:ℕ=>t p*density t (ps.filter (· < p))*U (Real.log D/Real.log p)) ?_).trans
    (prime_integral dom U hs anti up int)
  intro p h; have mem:=List.mem_toFinset.mp h
  have hp:=(dom.elements p mem).1
  have pz:=(dom.elements p mem).2
  have pp : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have lp:=Real.log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
  have tp : s≤Real.log D/Real.log p := by rw [hs]; exact div_le_div_of_nonneg_left ld.le lp (Real.log_le_log pp pz.le)
  have p2 : (p:ℝ)≤D/p := (le_div_iff₀ pp).mpr (by nlinarith [pow_le_pow_left₀ pp.le pz.le 2])
  have dom' := restrict_domain dom (a:=(p:ℝ)) (by exact_mod_cast hp.two_le) pz.le p2
  have cut : ps.filter (fun q:ℕ=>(q:ℝ)<p)=ps.filter (· < p) := by simp
  rw [cut] at dom'
  by_cases ok : decide ((k+1)%2=1)=true → (p:ℝ)^3<D
  · rw [if_pos ok]
    have prevBound:=prev dom' (fun par => by
      have good:=ok (decide_eq_true (by omega))
      have hlog:=Real.log_le_log (by positivity) good.le
      rw [Real.log_pow] at hlog; norm_num at hlog
      rw [Real.log_div dp.ne' pp.ne']; apply (le_div_iff₀ lp).mpr; linarith)
    change layer (D/p) _ k < density t _*envelope fn T k (Real.log (D/p)/Real.log p) at prevBound
    have eqn : Real.log (D/p)/Real.log p=Real.log D/Real.log p-1 := by rw [Real.log_div dp.ne' pp.ne']; field_simp
    rw [eqn,←congrFun heq] at prevBound
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left prevBound.le (by change 0≤(p:ℝ)⁻¹; positivity)
  · rw [if_neg ok]
    have den : 0≤density t (ps.filter (· < p)) := by
      apply List.prod_nonneg; intro x hx; obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hx
      exact (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (dom'.elements q hq).1.one_lt))).le
    exact mul_nonneg (mul_nonneg (by change 0≤(p:ℝ)⁻¹; positivity) den) (up _ tp)

/-- Only the allowed top primes contribute at an odd layer, including
when a prime lies exactly at the cutoff. -/
theorem layer_clip_cubic {D a : ℝ} (ap : 0≤a) (a3 : a^3=D) (ps : List ℕ)
    (ord : ps.Pairwise (· > ·)) (pp : ∀ p∈ps, 0<p) {k : ℕ} (hk : 1≤k) (even : k%2=0) :
    layer D ps (k+1)=layer D (ps.filter (fun p:ℕ=>(p:ℝ)<a)) (k+1) := by
  let keep (p:ℕ) := (p:ℝ)<a
  let qs:=ps.filter (fun p:ℕ=>keep p)
  have cond (p:ℕ) : (decide ((k+1)%2=1)=true → (p:ℝ)^3<D) ↔ keep p := by
    rw [show decide ((k+1)%2=1)=true by exact decide_eq_true (by omega),←a3]
    simp only [true_implies]
    exact pow_lt_pow_iff_left₀ (Nat.cast_nonneg _) ap (by decide)
  have fin : qs.toFinset=ps.toFinset.filter keep := by ext p; simp [qs]
  have cut (p:ℕ) (h : keep p) : qs.filter (· < p)=ps.filter (· < p) := by
    unfold qs; rw [List.filter_filter]; apply List.filter_congr; intro q _
    by_cases l : q<p
    · have qq : keep q := (show (q:ℝ)<p by exact_mod_cast l).trans h
      simp [l,qq]
    · simp [l]
  change layer D ps (k+1)=layer D qs (k+1)
  rw [layer_recurrence D ps k hk ord pp,layer_recurrence D qs k hk (ord.sublist (List.filter_sublist ..))
    (fun p h => pp p (List.mem_filter.mp h).1)]
  simp_rw [if_congr (cond _) rfl rfl,←Finset.sum_filter]
  rw [fin,filter_filter]
  simp only [and_self]
  apply sum_congr rfl; intro p h; rw [cut p (mem_filter.mp h).2]

/-- The integral inequality (39) for odd n≥3 and 1≤s≤3. Strict cubic
endpoints are carried through both products. -/
theorem induction_integral_odd_low {ps z D} (dom : Domain ps z D) {k : ℕ} (hk : 1≤k) (even : k%2=0)
    {fn : ℕ→ℝ→ℝ} {T : ℕ→ℝ} (prev : OneLayer fn T k) {s : ℝ} (hs : s=Real.log D/Real.log z) (s3 : s≤3)
    (U : ℝ→ℝ) (heq : U=fun x=>envelope fn T k (x-1))
    (anti : AntitoneOn U (Ici 3)) (up : ∀ x, 3≤x → 0≤U x) (int : IntegrableOn U (Ioi 3)) :
    layer D ps (k+1) ≤ density t ps*((3*1.0001199/s)*(1.0001199-1)*U 3+
      (1.0001199^2/s)*∫ x in Ioi 3,U x) := by
  let a:=Real.exp (Real.log D/3)
  have zz:=dom.z_ge_two; have zd:=dom.z_le_level
  have dp : 0<D := by linarith
  have ld:=Real.log_pos (show 1<D by linarith)
  have lz:=Real.log_pos (show 1<z by linarith)
  have la : Real.log a=Real.log D/3 := Real.log_exp _
  have a1 : 1<a := Real.one_lt_exp_iff.mpr (by positivity)
  have ap : 0<a := zero_lt_one.trans a1
  have a3 : a^3=D := by
    rw [show a=Real.exp (Real.log D/3) by rfl,←Real.exp_nat_mul]; convert Real.exp_log dp using 2; ring
  have az : a≤z := by
    apply (Real.log_le_log_iff ap (by linarith)).mp; rw [la,hs] at *; have h:=(div_le_iff₀ lz).mp s3; linarith
  have level : (3:ℝ)=Real.log D/Real.log a := by rw [la]; field_simp
  have sp : 0<s := by rw [hs]; positivity
  have den : 0≤density t ps := by
    apply List.prod_nonneg; intro x h; obtain ⟨p,hp,rfl⟩:=List.mem_map.mp h
    exact (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (dom.elements p hp).1.one_lt))).le
  let qs:=ps.filter (fun p:ℕ=>(p:ℝ)<a)
  have clip:=layer_clip_cubic ap.le a3 ps dom.ordered (fun p h=>(dom.elements p h).1.pos) hk even
  rw [clip]
  have iu : 0≤∫ x in Ioi 3,U x := setIntegral_nonneg measurableSet_Ioi (fun x hx=>up x hx.le)
  have u3:=up 3 le_rfl
  by_cases two : 2≤a
  · have d:=restrict_domain dom two az (az.trans zd)
    have st:=induction_integral d hk prev level (by norm_num) U heq anti up int
    have product' : density t qs ≤ density t ps*(3*1.0001199/s) := by
      by_cases eq : a=z
      · have keep : qs=ps := List.filter_eq_self.mpr (fun p h=>by simpa [eq] using (dom.elements p h).2)
        rw [keep]; apply le_mul_of_one_le_right den; apply (one_le_div sp).mpr; linarith
      · have sub:=dom.product_bound a z a1 (lt_of_le_of_ne az eq) le_rfl
        have same : (ps.toFinset.filter (fun q:ℕ=>¬ (q:ℝ)<a))=ps.toFinset.filter (fun q:ℕ=>a≤q ∧ (q:ℝ)<z) := by
          ext q; simp only [mem_filter,List.mem_toFinset,not_lt]
          exact and_congr_right (fun m => (and_iff_left (dom.elements q m).2).symm)
        rw [←same,←density_ratio dom.ordered.nodup (fun p h=>(dom.elements p h).1) (fun q:ℕ=>(q:ℝ)<a)] at sub
        have pos : 0<density t ps := by
          apply List.prod_pos; intro x h; obtain ⟨p,hp,rfl⟩:=List.mem_map.mp h
          exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (dom.elements p hp).1.one_lt))
        apply ((div_le_iff₀ pos).mp sub).trans_eq
        rw [la,hs]; field_simp
    apply st.trans
    calc
      _ ≤ (density t ps*(3*1.0001199/s))*((1.0001199-1)*U 3+(1.0001199/3)*∫ x in Ioi 3,U x) :=
        mul_le_mul_of_nonneg_right product' (by positivity)
      _ = _ := by ring
  · have empty : qs=[] := List.filter_eq_nil_iff.mpr (fun p h=>by
      have big : (2:ℝ)≤p := by exact_mod_cast (dom.elements p h).1.two_le
      simp [show ¬(p:ℝ)<a by linarith])
    change layer D qs (k+1)≤_
    rw [empty]; simp [layer,NestedDivisors.terms]; positivity

end
end LegendreP2.NestedBJS
