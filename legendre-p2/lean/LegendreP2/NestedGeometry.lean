module

public import LegendreP2.Comparison

@[expose] public section

namespace LegendreP2.NestedGeometry

noncomputable section

/-- At a checked Rosser layer the prefix times the cube of the next prime
must lie strictly below the current (real) level. -/
def supported (D : ℝ) (P : ℕ) (checked : Bool) : List ℕ → Prop
  | [] => True
  | q::qs => (checked=true → (P:ℝ)*q^3 < D) ∧ supported D (P*q) (!checked) qs

/-- An envelope at each possible split, including the last prime of the list. -/
def envelope (D : ℝ) (P : ℕ) (xs : List ℕ) : Prop :=
  ∀ (a b : List ℕ) (q : ℕ), xs = a++q::b → (P:ℝ)*a.prod*q^2 ≤ D

theorem support_envelope {D : ℝ} {P : ℕ} {checked : Bool} {xs : List ℕ}
    (h : supported D P checked xs) (ord : xs.Pairwise (· > ·))
    (pos : ∀ q ∈ xs, 1 ≤ q)
    (first : ∀ q qs, xs=q::qs → checked=false → (P:ℝ)*q^2 ≤ D) :
    envelope D P xs := by
  induction xs generalizing P checked with
  | nil => intro a b q h; simp at h
  | cons q qs ih =>
    obtain ⟨hc,ht⟩ := h
    have hord := List.pairwise_cons.mp ord
    have hq : (1:ℝ) ≤ q := by exact_mod_cast pos q List.mem_cons_self
    have next : ∀ r rs, qs=r::rs → (!checked)=false → ((P*q:ℕ):ℝ)*r^2 ≤ D := by
      intro r rs hs hb
      have hr : r < q := hord.1 r (by simp [hs])
      have hc' := hc (by cases checked <;> simp_all)
      push_cast
      have hr' : (r:ℝ)^2 ≤ (q:ℝ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hr.le) 2
      calc
        _ ≤ ((P:ℝ)*q)*q^2 := mul_le_mul_of_nonneg_left hr' (by positivity)
        _ ≤ D := by linarith only [hc']
    have he := ih (P:=P*q) ht hord.2 (fun r hr => pos r (List.mem_cons_of_mem _ hr)) next
    intro a b r hh
    cases a with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at hh
      obtain ⟨rfl,rfl⟩ := hh
      simp only [List.prod_nil,Nat.cast_one,mul_one]
      cases checked with
      | false => exact first _ _ rfl rfl
      | true =>
        have hh₁ := hc rfl
        have hh₂ := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (P:ℝ)*q^2)
        nlinarith only [hh₁,hh₂]
    | cons r' a =>
      simp only [List.cons_append,List.cons.injEq] at hh
      obtain ⟨rfl,hh⟩ := hh
      simpa only [List.prod_cons,Nat.cast_mul,mul_assoc] using he a b r hh

private theorem crossing {T : ℝ} (P : ℕ) (xs : List ℕ)
    (hp : (P:ℝ)<T) (h : T ≤ (P:ℝ)*xs.prod) :
    ∃ (a : List ℕ) (q : ℕ) (b : List ℕ), xs=a++q::b ∧ (P:ℝ)*a.prod < T ∧ T ≤ (P:ℝ)*a.prod*q := by
  induction xs generalizing P with
  | nil => simp at h; linarith
  | cons q qs ih =>
    by_cases hq : T ≤ (P:ℝ)*q
    · exact ⟨[],q,qs,rfl,by simpa using hp,by simpa using hq⟩
    · obtain ⟨a,r,b,hs,hl,hr⟩ := ih (P*q) (by simpa using not_le.mp hq)
        (by simpa [mul_assoc] using h)
      exact ⟨q::a,r,b,by simp [hs],by simpa [mul_assoc] using hl,by simpa [mul_assoc] using hr⟩

theorem prod_pos {xs : List ℕ} (p : ∀ q ∈ xs, 1 ≤ q) : 0 < xs.prod := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    exact Nat.mul_pos (p q List.mem_cons_self) (ih fun q h => p q (List.mem_cons_of_mem _ h))

/-- If a bounded prefix has all factors at least q, it dominates q. -/
private theorem member_le_prod {a : List ℕ} {p : ℕ} (hp : p ∈ a)
    (hpos : ∀ q ∈ a, 1 ≤ q) : p ≤ a.prod := by
  obtain ⟨left,right,rfl⟩ := List.append_of_mem hp
  have hL : 1 ≤ left.prod := prod_pos (fun q h => hpos q (by simp [h]))
  have hR : 1 ≤ right.prod := prod_pos (fun q h => hpos q (by simp [h]))
  simp only [List.prod_append,List.prod_cons]
  nlinarith only [Nat.mul_le_mul_left p hR, Nat.mul_le_mul_right (p*right.prod) hL]

/-- The modulus is ordered as prefix, middle, suffix. The selected row
factor is the product of the prefix and suffix. -/
structure Pieces (xs : List ℕ) where
  pre : List ℕ
  mid : List ℕ
  suf : List ℕ
  join : xs=pre++mid++suf

def Pieces.row {xs : List ℕ} (v : Pieces xs) : ℕ := v.pre.prod*v.suf.prod

theorem Pieces.product {xs : List ℕ} (v : Pieces xs) : v.row*v.mid.prod=xs.prod := by
  obtain ⟨a,b,c,rfl⟩ := v
  simp [Pieces.row,mul_comm,mul_left_comm]

/-- The decision made by the prefix/shortest-suffix rule, recorded before
the dyadic rectangle is formed. The mixed branch records both crossings. -/
inductive Route (A : ℝ) {xs : List ℕ} (v : Pieces xs) : Prop
  | small (h : (xs.prod:ℝ) < A^3) (pre : v.pre=xs) (mid : v.mid=[]) (suf : v.suf=[])
  | front (s : List ℕ) (q : ℕ) (pre : v.pre=s++[q]) (suf : v.suf=[])
      (before : (s.prod:ℝ)<A^3) (after : A^3 ≤ (s.prod:ℝ)*q)
      (short : (q:ℝ) ≤ A ∨ (s.prod:ℝ) ≤ A^2)
  | ends (q r : ℕ) (t z : List ℕ)
      (rest : v.mid++v.suf=q::t) (suf : v.suf=r::z)
      (size : v.pre.length=1 ∨ v.pre.length=2)
      (before : (v.pre.prod:ℝ)<A^3) (after : A^3 ≤ (v.pre.prod:ℝ)*q)
      (large : A < (q:ℝ) ∧ A^2 < (v.pre.prod:ℝ))
      (lastBefore : (v.pre.prod:ℝ)*z.prod < A^3)
      (lastAfter : A^3 ≤ (v.pre.prod:ℝ)*z.prod*r)

private theorem pow_le_prod {q : ℕ} (xs : List ℕ) (h : ∀ p ∈ xs, q ≤ p) :
    q^xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    simp only [List.length_cons,List.prod_cons,pow_succ]
    exact (Nat.mul_comm ..) ▸ Nat.mul_le_mul (h p List.mem_cons_self)
      (ih fun r hr => h r (List.mem_cons_of_mem _ hr))

/-- The two-ended modulus selection. A is X^(alpha/3), and Z is the ordinary
prime cutoff. The small-modulus branch has an empty middle and sends the
entire modulus to the row. -/
theorem select {xs : List ℕ} {D A Z : ℝ}
    (hA : 1 < A) (hz : 1 ≤ Z) (hzT : Z < A^3)
    (ord : xs.Pairwise (· > ·)) (pos : ∀ q ∈ xs, 1 ≤ q)
    (cap : ∀ q ∈ xs, (q:ℝ) ≤ Z) (hd : (xs.prod:ℝ) ≤ D)
    (layers : envelope D 1 xs) :
    ∃ v : Pieces xs, Route A v ∧
      ((xs.prod:ℝ) < A^3 → v.mid=[]) ∧
      (A^3 ≤ (xs.prod:ℝ) → A^3 ≤ (v.row:ℝ)) ∧
      (v.row:ℝ) ≤ A^3*Z ∧ (v.row:ℝ)*xs.prod ≤ D*A^4 := by
  have hAp : 0<A := by linarith
  have hT : (1:ℝ)<A^3 := one_lt_pow₀ hA (by decide)
  have hT4 : A^3 ≤ A^4 := pow_le_pow_right₀ hA.le (by decide)
  have hdp : 0 < (xs.prod:ℝ) := by exact_mod_cast prod_pos pos
  by_cases small : (xs.prod:ℝ)<A^3
  · let v : Pieces xs := ⟨xs,[],[],by simp⟩
    have hr : v.row=xs.prod := by simp [v,Pieces.row]
    refine ⟨v,.small small rfl rfl rfl,fun _ => rfl,fun h => (small.not_ge h).elim,?_,?_⟩
    · rw [hr]; nlinarith only [small,mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ A^3)]
    · rw [hr]; exact (mul_le_mul small.le hd hdp.le (by positivity)).trans
        (by nlinarith only [mul_le_mul_of_nonneg_left hT4 (hdp.le.trans hd)])
  have hlarge := le_of_not_gt small
  obtain ⟨s,q,t,hs0,hsl,hsh⟩ := crossing (T:=A^3) 1 xs (by simpa using hT)
    (by simpa using hlarge)
  simp only [Nat.cast_one,one_mul] at hsl hsh
  have hqm : q ∈ xs := by simp [hs0]
  have hqz := cap q hqm
  have hsp : 0 < (s.prod:ℝ) := by
    exact_mod_cast prod_pos (fun p hp => pos p (by simp [hs0,hp]))
  have hsne : s ≠ [] := by rintro rfl; simp at hsh; linarith
  have hqle : (q:ℝ) ≤ s.prod := by
    obtain ⟨p,ps,hps⟩ := List.exists_cons_of_ne_nil hsne
    have hpqs : q < p := (List.pairwise_cons.mp (by simpa [hs0,hps] using ord :
      (p::(ps++q::t)).Pairwise (· > ·))).1 q (by simp)
    exact_mod_cast hpqs.le.trans (member_le_prod (a:=s) (p:=p) (by simp [hps])
      (fun p hp => pos p (by simp [hs0,hp])))
  by_cases takePre : (q:ℝ) ≤ A ∨ (s.prod:ℝ) ≤ A^2
  · let v : Pieces xs := ⟨s++[q],t,[],by simp [hs0]⟩
    have hr : (v.row:ℝ)=(s.prod:ℝ)*q := by simp [v,Pieces.row]
    have hv4 : (v.row:ℝ) ≤ A^4 := by
      rw [hr]
      rcases takePre with hq | hs
      · exact (mul_le_mul hsl.le hq (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
      · have hc := mul_le_mul hs (hqle.trans hs) (Nat.cast_nonneg _) (by positivity)
        nlinarith only [hc]
    refine ⟨v,.front s q rfl rfl hsl hsh takePre,fun h => False.elim (small h),fun _ => by rwa [hr],?_,?_⟩
    · rw [hr]; exact mul_le_mul hsl.le hqz (Nat.cast_nonneg _) (by positivity)
    · simpa only [mul_comm] using mul_le_mul hv4 hd hdp.le (by positivity)
  push Not at takePre
  obtain ⟨hqa,hsa⟩ := takePre
  have hrge : A^3 ≤ (s.prod:ℝ)*(q::t).reverse.prod := by
    simpa [hs0,mul_comm,mul_left_comm,mul_assoc] using hlarge
  obtain ⟨revTail,r,revMid,hr0,hrlo,hrhi⟩ := crossing s.prod (q::t).reverse hsl hrge
  have hsplit : q::t = revMid.reverse++r::revTail.reverse := by
    have hrev := congrArg List.reverse hr0
    simpa using hrev
  let v : Pieces xs := ⟨s,revMid.reverse,r::revTail.reverse,by simp [hs0,hsplit]⟩
  have hr : (v.row:ℝ)=(s.prod:ℝ)*revTail.prod*r := by simp [v,Pieces.row,mul_comm,mul_left_comm]
  have hrz : (r:ℝ) ≤ Z := cap r (by rw [hs0,hsplit]; simp)
  have hL := layers (s++revMid.reverse) revTail.reverse r (by rw [hs0,hsplit]; simp)
  simp only [Nat.cast_one,one_mul,List.prod_append,List.prod_reverse,Nat.cast_mul] at hL
  have hdEq : (xs.prod:ℝ) = (s.prod:ℝ)*revMid.prod*r*revTail.prod := by
    rw [hs0,hsplit]; simp [mul_assoc]
  have hsuf : 0 ≤ (revTail.prod:ℝ) := Nat.cast_nonneg _
  have hleft : (s.prod:ℝ)*revTail.prod < A^3 := hrlo
  have hsq := (mul_self_le_mul_self (by positivity : 0 ≤ (s.prod:ℝ)*revTail.prod) hleft.le)
  have h4 : (v.row:ℝ)*xs.prod ≤ D*A^4 := by
    rw [hr,hdEq]
    have hh := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ (s.prod:ℝ)*revTail.prod^2)
    have hmass : (s.prod:ℝ)*revTail.prod^2 ≤ A^4 := by
      apply le_of_mul_le_mul_left (a := (s.prod:ℝ)) _ hsp
      calc
        _ ≤ A^6 := by nlinarith only [hsq]
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hsa.le (by positivity : 0≤A^4)]
    nlinarith only [hh,mul_le_mul_of_nonneg_right hmass (hdp.le.trans hd)]
  have hsize : s.length=1 ∨ s.length=2 := by
    have hs' : 0<s.length := List.length_pos_iff.mpr hsne
    have qq : q^s.length ≤ s.prod := pow_le_prod _ (fun p pm =>
      ((List.pairwise_append.mp (hs0 ▸ ord)).2.2 p pm q List.mem_cons_self).le)
    by_contra! hn
    have three : 3 ≤ s.length := by omega
    have qcube := (Nat.pow_le_pow_right (pos q hqm) three).trans qq
    have hq3 : A^3 ≤ (q:ℝ)^3 := pow_le_pow_left₀ hAp.le hqa.le 3
    have hh : (q:ℝ)^3 ≤ s.prod := by exact_mod_cast qcube
    linarith
  have tr : Route A v := .ends q r t revTail.reverse hsplit.symm rfl hsize hsl hsh
    ⟨hqa,hsa⟩ (by simpa [v] using hrlo) (by simpa [v] using hrhi)
  exact ⟨v,tr,fun h => False.elim (small h),fun _ => by rwa [hr],by
    rw [hr]; exact mul_le_mul hleft.le hrz (Nat.cast_nonneg _) (by positivity),h4⟩

abbrev G : ℝ := 0.55
abbrev beta : ℝ := 14/29
abbrev alpha : ℝ := 2*(G-beta)
abbrev u : ℝ := 0.124
abbrev vmax : ℝ := 1/2.104

/-- All geometry used in the analytic estimate is inherited by the dyadic
rectangle containing a selected point. The marked level supplies both
pD ≤ X^G and p²D ≤ X^(2 beta); an unmarked modulus has p=1. -/
theorem rosser_rectangle {xs : List ℕ} {D X : ℝ} {p : ℕ} {checked : Bool}
    (hX : 1 < X) (hp : 0 < p) (hpv : (p:ℝ) ≤ X^vmax)
    (hG : (p:ℝ)*D ≤ X^G) (hβ : (p:ℝ)^2*D ≤ X^(2*beta))
    (h : supported D 1 checked xs) (ord : xs.Pairwise (· > ·))
    (pos : ∀ q ∈ xs, 1 ≤ q) (cap : ∀ q ∈ xs, (q:ℝ) ≤ X^u) (hd : (xs.prod:ℝ) ≤ D)
    (first : ∀ q qs, xs=q::qs → checked=false → (q:ℝ)^2 ≤ D) :
    ∃ v : Pieces xs, Route (X^(alpha/3)) v ∧ ∀ M L : ℕ, M ≤ v.row → L ≤ p*v.mid.prod →
      (M:ℝ)*L ≤ X^G ∧ (M:ℝ) ≤ X^(alpha+u) ∧
      ((M:ℝ)*L)*M ≤ X^(4*alpha/3+G) ∧
      ((M:ℝ)*L)*(max M L:ℕ) ≤ (X^beta)^2 ∧ (L:ℝ) ≤ X^vmax := by
  have hx : 0<X := zero_lt_one.trans hX
  let A := X^(alpha/3)
  have Apow (n : ℕ) : A^n = X^((alpha/3)*(n:ℝ)) := by
    rw [Real.rpow_mul hx.le,Real.rpow_natCast]
  have hA : 1 < A := Real.one_lt_rpow hX (by norm_num [alpha,G,beta])
  have hZ : 1 ≤ X^u := Real.one_le_rpow hX.le (by norm_num [u])
  have hT : A^3 = X^alpha := by rw [Apow]; norm_num
  have h4 : A^4 = X^(4*alpha/3) := by rw [Apow]; congr 1; push_cast; ring
  have hTz : X^u < A^3 := by rw [hT]; exact Real.rpow_lt_rpow_of_exponent_lt hX (by norm_num [u,alpha,G,beta])
  obtain ⟨v,tr,vsmall,vlarge,vm,v4⟩ := select hA hZ hTz ord pos cap hd
    (support_envelope h ord pos (by simpa using first))
  rw [hT] at vsmall vlarge vm
  rw [h4] at v4
  have hp0 : 0 ≤ (p:ℝ) := Nat.cast_nonneg _
  have hρ : 0 < (v.row:ℝ) := by
    have dpos := prod_pos pos
    have hrow := v.product
    exact_mod_cast (show 0 < v.row by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at hrow; omega)
  have hβeq : (X^beta)^2 = X^(2*beta) := by
    rw [mul_comm (2:ℝ),Real.rpow_mul hx.le,Real.rpow_two]
  have hT0 := Real.rpow_pos_of_pos hx alpha
  have hg0 := Real.rpow_pos_of_pos hx G
  have hB0 := Real.rpow_pos_of_pos hx (4*alpha/3)
  have hvprod : (v.row:ℝ)*v.mid.prod = xs.prod := by exact_mod_cast v.product
  have hpd : (p:ℝ)*xs.prod ≤ X^G := (mul_le_mul_of_nonneg_left hd hp0).trans hG
  refine ⟨v,tr,?_⟩
  intro M L hM hL
  have hm : (M:ℝ) ≤ v.row := by exact_mod_cast hM
  have hl : (L:ℝ) ≤ (p:ℝ)*v.mid.prod := by exact_mod_cast hL
  have hd' : (M:ℝ)*L ≤ p*(xs.prod:ℝ) := by
    have hh := mul_le_mul hm hl (Nat.cast_nonneg _) hρ.le
    nlinarith only [hh,congrArg (fun t : ℝ => (p:ℝ)*t) hvprod]
  have hdim := hd'.trans hpd
  have hshort : (M:ℝ) ≤ X^(alpha+u) := by rw [Real.rpow_add hx]; exact hm.trans vm
  have hrowprod : ((M:ℝ)*L)*M ≤ X^(4*alpha/3+G) := by
    rw [Real.rpow_add hx]
    have h₁ := mul_le_mul hd' hm (Nat.cast_nonneg _) (by positivity)
    have h₂ := mul_le_mul_of_nonneg_left v4 hp0
    have h₃ := mul_le_mul_of_nonneg_right hG hB0.le
    nlinarith only [h₁,h₂,h₃]
  have hmaxM : ((M:ℝ)*L)*M ≤ (X^beta)^2 := by
    rw [hβeq]
    calc
      _ ≤ X^G*X^(alpha+u) := mul_le_mul hdim hshort (Nat.cast_nonneg _) hg0.le
      _ = X^(G+(alpha+u)) := (Real.rpow_add hx ..).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX.le (by norm_num [G,alpha,beta,u])
  have hN : ((M:ℝ)*L)*L ≤ (X^beta)^2 ∧ (L:ℝ) ≤ X^vmax := by
    by_cases hs : (xs.prod:ℝ) < X^alpha
    · have hmid := vsmall hs
      have hLp : (L:ℝ) ≤ p := by simpa [hmid] using hl
      refine ⟨?_,hLp.trans hpv⟩
      have hh := mul_le_mul hd' hLp (Nat.cast_nonneg _) (by positivity)
      rw [hβeq]
      nlinarith only [hh,hβ,mul_le_mul_of_nonneg_left hd (sq_nonneg (p:ℝ))]
    · have hρT := vlarge (le_of_not_gt hs)
      have hlG : (L:ℝ)*X^alpha ≤ X^G := by
        have hl' := mul_le_mul hl hρT hT0.le (by positivity)
        nlinarith only [hl',hpd,congrArg (fun t : ℝ => (p:ℝ)*t) hvprod]
      have heq : X^(G-alpha)*X^alpha = X^G := by rw [← Real.rpow_add hx]; congr 1; ring
      have hLG : (L:ℝ) ≤ X^(G-alpha) := le_of_mul_le_mul_right (hlG.trans_eq heq.symm) hT0
      refine ⟨?_,hLG.trans (Real.rpow_le_rpow_of_exponent_le hX.le (by norm_num [G,alpha,beta,vmax]))⟩
      rw [hβeq]
      calc
        _ ≤ X^G*X^(G-alpha) := mul_le_mul hdim hLG (Nat.cast_nonneg _) hg0.le
        _ = X^(2*beta) := by rw [← Real.rpow_add hx]; congr 1; unfold alpha; ring
  refine ⟨hdim,hshort,hrowprod,?_,hN.2⟩
  rcases le_total L M with hh | hh
  · simpa [max_eq_left hh] using hmaxM
  · simpa [max_eq_right hh] using hN.1

/-- Actual sieve levels used by the base lower/upper sieve and the marked
upper sieve. -/
inductive Level (X : ℝ) (p : ℕ) (D : ℝ) (checked : Bool) : Prop
  | base (unp : p=1) (level : D=X^G)
  | marked (t : ℝ) (upper : checked=true) (primeSize : (p:ℝ)=X^t)
      (range : u ≤ t ∧ t ≤ vmax) (level : D=X^(min G (2*beta-t))/p)

theorem level_bounds {X : ℝ} {p : ℕ} {D : ℝ} {checked : Bool} (hX : 1 < X)
    (lev : Level X p D checked) :
    0<p ∧ 1 ≤ D ∧ (p:ℝ) ≤ X^vmax ∧ (p:ℝ)*D ≤ X^G ∧ (p:ℝ)^2*D ≤ X^(2*beta) ∧
    (checked=false → X^u*X^u ≤ D) := by
  have hx : 0 < X := zero_lt_one.trans hX
  cases lev with
  | base unp level =>
    subst p D
    simp only [Nat.cast_one,one_mul,one_pow]
    refine ⟨by decide,Real.one_le_rpow hX.le (by norm_num [G]),Real.one_le_rpow hX.le
      (by norm_num [vmax]),le_rfl,Real.rpow_le_rpow_of_exponent_le hX.le (by norm_num [G,beta]),?_⟩
    intro _
    rw [← Real.rpow_add hx]
    exact Real.rpow_le_rpow_of_exponent_le hX.le (by norm_num [u,G])
  | marked t upper ht ran level =>
    have hp' : (0:ℝ)<p := ht ▸ Real.rpow_pos_of_pos hx t
    have hp : 0<p := by exact_mod_cast hp'
    rw [level]
    have hpd : (p:ℝ)*(X^(min G (2*beta-t))/(p:ℝ))=X^(min G (2*beta-t)) := by
      field_simp
    have hmin : t ≤ min G (2*beta-t) := le_min (by linarith only [ran.2,show vmax ≤ G by norm_num [vmax,G]])
      (by linarith only [ran.2,show vmax ≤ beta by norm_num [vmax,beta]])
    refine ⟨hp,(le_div_iff₀ hp').mpr (by simpa [ht] using Real.rpow_le_rpow_of_exponent_le hX.le hmin),
      ht.trans_le (Real.rpow_le_rpow_of_exponent_le hX.le ran.2),hpd.le.trans
        (Real.rpow_le_rpow_of_exponent_le hX.le (min_le_left ..)),?_,by simp [upper]⟩
    rw [sq,mul_assoc,hpd,ht,← Real.rpow_add hx]
    apply Real.rpow_le_rpow_of_exponent_le hX.le
    linarith only [min_le_right G (2*beta-t)]

theorem envelope_prod {D : ℝ} {xs : List ℕ} (hD : 1 ≤ D) (pos : ∀ q ∈ xs, 1 ≤ q)
    (env : envelope D 1 xs) : (xs.prod:ℝ) ≤ D := by
  rcases xs.eq_nil_or_concat' with rfl | ⟨s,q,hq⟩
  · simpa using hD
  · have h := env s [] q hq
    have hp : (1:ℝ) ≤ q := by exact_mod_cast pos q (by simp [hq])
    simp only [Nat.cast_one,one_mul] at h
    rw [hq,List.prod_append,List.prod_singleton,Nat.cast_mul]
    nlinarith only [h,mul_le_mul_of_nonneg_left hp (by positivity : 0≤(s.prod:ℝ)*q)]

/-- The dyadic support estimates straight from the checked Rosser weight, for
the marked and both unmarked cases. No separate budget or last-layer
hypothesis about the completed divisor is needed. -/
theorem paper_geometry {xs : List ℕ} {D X : ℝ} {p : ℕ} {checked : Bool}
    (hX : 1 < X) (lev : Level X p D checked)
    (h : supported D 1 checked xs) (ord : xs.Pairwise (· > ·))
    (pos : ∀ q ∈ xs, 1 ≤ q) (cap : ∀ q ∈ xs, (q:ℝ) ≤ X^u) :
    ∃ v : Pieces xs, Route (X^(alpha/3)) v ∧ ∀ M L : ℕ, M ≤ v.row → L ≤ p*v.mid.prod →
      (M:ℝ)*L ≤ X^G ∧ (M:ℝ) ≤ X^(alpha+u) ∧
      ((M:ℝ)*L)*M ≤ X^(4*alpha/3+G) ∧
      ((M:ℝ)*L)*(max M L:ℕ) ≤ (X^beta)^2 ∧ (L:ℝ) ≤ X^vmax := by
  obtain ⟨hp,hD,hv,hG,hβ,first⟩ := level_bounds hX lev
  have hf q qs (hs : xs=q::qs) (hc : checked=false) : (q:ℝ)^2 ≤ D := by
    have hz := cap q (by simp [hs])
    rw [sq]
    exact (mul_le_mul hz hz (Nat.cast_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hX.le) _)).trans (first hc)
  exact rosser_rectangle hX hp hv hG hβ h ord pos cap
    (envelope_prod hD pos (support_envelope h ord pos (by simpa using hf))) hf

end
end LegendreP2.NestedGeometry
