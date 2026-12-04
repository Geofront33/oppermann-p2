module

public import LegendreP2.JointMass
public import LegendreP2.TriangleBounds

@[expose] public section

namespace LegendreP2.FiniteSieve
open Finset BlockSieve FiniteTriangle

def sign (up : Bool) : ℝ := if up then 1 else -1
def flip (up : Bool) (i : ℕ) : Bool := if Even i then up else !up
def legal (up : Bool) (j size : ℕ) : Prop := up = decide (Even j) ∨ j = size
instance (up : Bool) (j size : ℕ) : Decidable (legal up j size) := by unfold legal; infer_instance

private theorem flip_sign (up : Bool) (i : ℕ) :
    sign (flip up i) = sign up * (-1:ℝ)^i := by
  by_cases h : Even i
  · simp [flip,h,h.neg_one_pow]
  · cases up <;> simp [flip,sign,h,(Nat.not_even_iff_odd.mp h).neg_one_pow]

noncomputable def oldWeight (n : ℕ) (P : Finset ℕ) (m : ℕ) : ℝ := by
  classical
  exact if Rough P m then g n m else 0

noncomputable def mass (n d : ℕ) (P : Finset ℕ) : ℝ :=
  (d:ℝ)/H n * JointMass.multiples n d (oldWeight n P)

private theorem g_nonneg (n m : ℕ) : 0 ≤ g n m :=
  div_nonneg (mul_nonneg (by norm_num) (le_max_left ..)) (radius_pos n).le

private theorem rough_no_hit (B : Finset ℕ) (m : ℕ) :
    Rough B m ↔ (B.filter fun p => p ∣ m).card = 0 := by
  classical
  simp [Rough, Finset.filter_eq_empty_iff]

private theorem union_rough {P B : Finset ℕ} {m : ℕ} : Rough (P∪B) m ↔ Rough P m ∧ Rough B m := by
  simp only [Rough,mem_union]
  aesop

private theorem signed_count (up : Bool) (j : ℕ) (B : Finset ℕ) (m : ℕ)
    (hB : ∀ p ∈ B, p.Prime) (hj : legal up j B.card) :
    sign up * (if (B.filter fun p => p ∣ m).card = 0 then 1 else 0) ≤
    ∑ i ∈ range (j+1), sign (flip up i) * (primeSubsetCount B m i : ℝ) := by
  classical
  simp_rw [flip_sign, primeSubsetCount_eq_choose _ _ _ hB, mul_assoc, ← Finset.mul_sum]
  generalize he : (B.filter fun p => p ∣ m).card = K
  cases K with
  | zero => simp [Finset.sum_range_succ']
  | succ k =>
    have eqn : (∑ i ∈ range (j+1), (-1:ℝ)^i*((k+1).choose i:ℝ)) = (-1:ℝ)^j*k.choose j := by
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n:=k) (m:=j))
    simp only [Nat.succ_ne_zero,if_false,mul_zero,eqn]
    rcases hj with hj|hj
    · subst up
      by_cases h : Even j
      · simp [sign,h,h.neg_one_pow]
      · simp [sign,h,(Nat.not_even_iff_odd.mp h).neg_one_pow]
    · have h := Finset.card_filter_le B (fun p => p ∣ m)
      rw [he,←hj] at h
      simp [Nat.choose_eq_zero_of_lt (by omega : k < j)]

/-- One signed Bonferroni truncation on the actual signal (first volume).
Only the new primes must be coprime to the starting modulus. -/
theorem truncation (n d j : ℕ) (P B : Finset ℕ) (up : Bool)
    (hB : ∀ p ∈ B, p.Prime) (hcop : ∀ p ∈ B, d.Coprime p) (hj : legal up j B.card) :
    sign up * mass n d (P∪B) ≤
      (d:ℝ)/H n * ∑ i ∈ range (j+1), sign (flip up i) * JointMass.layer n d B i (oldWeight n P) := by
  classical
  rw [mass, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg _) (by unfold H; positivity))
  simp only [JointMass.layer, ← JointMass.subset_layer n d _ B _ hcop]
  simp only [JointMass.multiples, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro m _
  by_cases hd : d ∣ m
  · simp only [if_pos hd]
    by_cases hp : Rough P m
    · simp only [oldWeight,union_rough,hp,true_and,if_true,rough_no_hit B m]
      have h := mul_le_mul_of_nonneg_right (signed_count up j B m hB hj) (g_nonneg n m)
      rw [Finset.sum_mul] at h
      simp only [mul_assoc] at h
      split_ifs at h ⊢ <;> simpa using h
    · simp [oldWeight,union_rough,hp]
  · simp [hd]

/-- A pair of signed outward integer bounds, in units Q. -/
structure Table where
  pos : ℕ → ℤ
  neg : ℕ → ℤ

def Table.atSign (t : Table) (up : Bool) (s : ℕ) : ℤ := if up then t.pos s else t.neg s

def Sound (Q n top : ℕ) (P : Finset ℕ) (t : Table) : Prop :=
  ∀ d s : ℕ, 0 < d → s ≤ top → d^128 ≤ 2^s → (∀ p ∈ P, d.Coprime p) →
    ∀ up : Bool, (Q:ℝ)*sign up*mass n d P ≤ (t.atSign up s : ℝ)

/-- Signed integer ceiling as used for an individual term. -/
def ceilZ (z : ℤ) (Q : ℕ) := -((-z)/(Q:ℤ))

theorem ceilZ_bound (z : ℤ) {Q : ℕ} (hQ : 0 < Q) : (z:ℝ)/Q ≤ ceilZ z Q := by
  have h := Int.ediv_mul_le (-z) (show (Q:ℤ) ≠ 0 by exact_mod_cast hQ.ne')
  apply (div_le_iff₀ (by exact_mod_cast hQ)).mpr
  exact_mod_cast (by unfold ceilZ; rw [neg_mul]; omega : z ≤ ceilZ z Q * Q)

structure Group where
  score : ℕ
  size : ℕ
  low : ℕ → ℕ
  high : ℕ → ℕ

def addterm (Q : ℕ) (b : Group) (z : ℤ) (j : ℕ) : ℤ :=
  ceilZ (z * (if z ≥ 0 then b.high j else b.low j : ℕ)) Q

structure Certifies (Q top : ℕ) (B : Finset ℕ) (b : Group) : Prop where
  score_pos : 0 < b.score
  card : B.card = b.size
  primes : ∀ p ∈ B, p.Prime
  scored : ∀ p ∈ B, p^128 ≤ 2^b.score
  enclosure : ∀ i, i*b.score ≤ top →
    (b.low i:ℝ) ≤ Q*coeff B i ∧ Q*coeff B i ≤ b.high i

private theorem addterm_ge {Q top : ℕ} {B : Finset ℕ} {b : Group} (cert : Certifies Q top B b)
    (hQ : 0 < Q) (z : ℤ) (i : ℕ) (hi : i*b.score ≤ top) :
    coeff B i * z ≤ (addterm Q b z i : ℝ) := by
  obtain ⟨lo,up⟩ := cert.enclosure i hi
  unfold addterm
  apply le_trans _ (ceilZ_bound _ hQ)
  rw [le_div_iff₀ (by exact_mod_cast hQ)]
  by_cases hz : 0 ≤ z
  · rw [if_pos hz]; push_cast
    have h := mul_le_mul_of_nonneg_right up (by exact_mod_cast hz : (0:ℝ)≤z)
    linarith only [h]
  · rw [if_neg hz]; push_cast
    have h := mul_le_mul_of_nonpos_right lo (by exact_mod_cast (le_of_not_ge hz) : (z:ℝ)≤0)
    linarith only [h]

private theorem product_score {B U : Finset ℕ} {v : ℕ} (hs : ∀ p ∈ B, p^128 ≤ 2^v)
    (hU : U ⊆ B) : (divisor U)^128 ≤ 2^(U.card*v) := by
  rw [pow_mul]
  simpa only [divisor,Finset.prod_pow,Finset.prod_const] using
    (Finset.prod_le_prod' (s:=U) (f:=fun p => p^128) (g:=fun _ => 2^v)
      (fun p hp => hs p (hU hp)))

private theorem raw_layer_bound {Q n top d s i : ℕ} {P B : Finset ℕ}
    {b : Group} {t : Table} (cert : Certifies Q top B b) (old : Sound Q n top P t)
    (hd : 0 < d) (hscore : d^128 ≤ 2^s) (hlim : s+i*b.score ≤ top)
    (hP : ∀ p ∈ P, p.Prime) (dis : Disjoint B P) (cop : ∀ p ∈ P, d.Coprime p)
    (u : Bool) :
    (Q:ℝ)*((d:ℝ)/H n)*(sign u*JointMass.layer n d B i (oldWeight n P)) ≤
      coeff B i * (t.atSign u (s+i*b.score) : ℝ) := by
  classical
  unfold JointMass.layer coeff
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro U hU
  obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp hU
  have vu : 0 < divisor U := Finset.prod_pos (fun p hp => (cert.primes p (sub hp)).pos)
  have vr : 0 < (divisor U:ℝ) := by exact_mod_cast vu
  have score : (d*divisor U)^128 ≤ 2^(s+i*b.score) := by
    rw [mul_pow,pow_add,←card]
    exact Nat.mul_le_mul hscore (product_score cert.scored sub)
  have cp (p : ℕ) (hp : p ∈ P) : (d*divisor U).Coprime p := by
    apply Nat.coprime_mul_iff_left.mpr ⟨cop p hp, ?_⟩
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    exact (Nat.coprime_primes (cert.primes q (sub hq)) (hP p hp)).mpr
      (fun eq => Finset.disjoint_left.mp dis (sub hq) (eq ▸ hp))
  have hb := old (d*divisor U) _ (Nat.mul_pos hd vu) hlim score cp u
  rw [mass,Nat.cast_mul] at hb
  rw [inv_mul_eq_div,le_div_iff₀ vr]
  change (Q:ℝ)*((d:ℝ)/H n)*(sign u*JointMass.multiples n (d*divisor U) (oldWeight n P))
    *(divisor U:ℝ) ≤ _
  convert hb using 1; ring

/-- Cost of a legal truncation, including the exact unchanged empty-subset term. -/
def candidate (Q : ℕ) (t : Table) (b : Group) (up : Bool) (s j : ℕ) : ℤ :=
  ∑ i ∈ range (j+1), if i=0 then t.atSign up s else
    addterm Q b (t.atSign (flip up i) (s+i*b.score)) i

theorem candidate_bound {Q n top d s j : ℕ} {P B : Finset ℕ} {b : Group} {t : Table}
    (cert : Certifies Q top B b) (old : Sound Q n top P t) (hQ : 0 < Q)
    (hd : 0 < d) (hscore : d^128 ≤ 2^s) (hlim : s+j*b.score ≤ top)
    (hP : ∀ p ∈ P, p.Prime) (dis : Disjoint B P) (cop : ∀ p ∈ P∪B, d.Coprime p)
    (u : Bool) (hj : legal u j b.size) :
    (Q:ℝ)*sign u*mass n d (P∪B) ≤ (candidate Q t b u s j : ℝ) := by
  classical
  rw [mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left
    (truncation n d j P B u cert.primes (fun p hp => cop p (mem_union_right _ hp))
      (cert.card.symm ▸ hj)) (Nat.cast_nonneg Q))
  rw [←mul_assoc, Finset.mul_sum, candidate, Int.cast_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hlim' : s+i*b.score ≤ top := by
    have hij : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) _).trans hlim
  have h := raw_layer_bound cert old hd hscore hlim' hP dis
    (fun p hp => cop p (mem_union_left _ hp)) (flip u i)
  by_cases h0 : i=0
  · subst i
    simpa [flip,coeff,divisor] using h
  · rw [if_neg h0]
    exact h.trans (addterm_ge cert hQ _ i (by omega))

private theorem nonneg_mass (n d : ℕ) (P : Finset ℕ) : 0 ≤ mass n d P := by
  classical
  unfold mass JointMass.multiples
  apply mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by unfold H; positivity))
  apply Finset.sum_nonneg
  intro m _
  simp only [oldWeight]
  split_ifs <;> first | exact g_nonneg .. | rfl

def seed (Q : ℕ) (x : ℕ → ℕ) : Table where
  pos s := (Q:ℤ)+(errors Q (x s)).1
  neg s := -(Q:ℤ)+(errors Q (x s)).2

theorem seed_sound {Q n top : ℕ} (x : ℕ → ℕ) (hQ : 0 < Q)
    (hx : ∀ d s : ℕ, 0 < d → s ≤ top → d^128 ≤ 2^s → (d:ℝ)/H n ≤ (x s:ℝ)/Q) :
    Sound Q n top ∅ (seed Q x) := by
  classical
  intro d s hd hs hsc _ u
  have h := errors_sound n hd hQ (hx d s hd hs hsc)
  have hm : mass n d ∅ = 1 + error n d := by
    simp [mass,oldWeight,Rough,JointMass.multiples,error]
  cases u <;> simp [sign,hm,Table.atSign,seed] <;> linarith [h.1,h.2]

/-- Execute one block with a simultaneous prefix sum and minimum. -/
def scan (Q : ℕ) (b : Group) (t : Table) (u : Bool) (s : ℕ) :
    ℕ → ℤ×ℤ
  | 0 => (t.atSign u s, if u then t.pos s else 0)
  | j+1 =>
    let prev := scan Q b t u s j
    let acc := prev.1 + addterm Q b (t.atSign (flip u (j+1)) (s+(j+1)*b.score)) (j+1)
    (acc, if legal u (j+1) b.size then min prev.2 acc else prev.2)

private theorem scan_eq (Q : ℕ) (b : Group) (t : Table) (u : Bool) (s j : ℕ) :
    (scan Q b t u s j).1 = candidate Q t b u s j := by
  induction j with
  | zero => simp [scan,candidate]
  | succ j ih => simp [scan,candidate,Finset.sum_range_succ,ih,candidate]

def best (Q top : ℕ) (b : Group) (t : Table) (u : Bool) (s : ℕ) : ℤ :=
  if b.size=0 then t.atSign u s else
    (scan Q b t u s (min b.size ((top-s)/b.score))).2

private theorem best_bound {Q n top d s : ℕ} {P B : Finset ℕ} {b : Group} {t : Table}
    (cert : Certifies Q top B b) (old : Sound Q n top P t) (hQ : 0 < Q)
    (hd : 0 < d) (hscore : d^128 ≤ 2^s) (hs : s ≤ top)
    (hP : ∀ p ∈ P, p.Prime) (dis : Disjoint B P)
    (cop : ∀ p ∈ P∪B, d.Coprime p) (u : Bool) :
    (Q:ℝ)*sign u*mass n d (P∪B) ≤ (best Q top b t u s:ℝ) := by
  unfold best
  split_ifs with hb
  · have he : B=∅ := Finset.card_eq_zero.mp (cert.card.trans hb)
    subst B
    simp only [Finset.union_empty] at cop ⊢
    exact old d s hd hs hscore cop u
  have aux (j : ℕ) (hlim : s+j*b.score ≤ top) :
      (Q:ℝ)*sign u*mass n d (P∪B) ≤ ((scan Q b t u s j).2 : ℝ) := by
    induction j with
    | zero =>
      cases u
      · simp only [scan, sign, Bool.false_eq_true, if_false, mul_neg, mul_one, neg_mul]
        rw [Int.cast_zero]
        exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (nonneg_mass ..))
      · have h := candidate_bound cert old hQ hd hscore hlim hP dis cop true
          (j:=0) (Or.inl (by decide))
        simpa [scan,candidate,Table.atSign] using h
    | succ j ih =>
      have hlim' : s+j*b.score ≤ top := by rw [Nat.succ_mul] at hlim; omega
      change _ ≤ ((if legal u (j+1) b.size then min _ _ else _ : ℤ):ℝ)
      split_ifs with legalj
      · rw [Int.cast_min]
        exact le_min (ih hlim') (by
          have h := candidate_bound cert old hQ hd hscore hlim hP dis cop u legalj
          rw [←scan_eq] at h
          exact h)
      · exact ih hlim'
  apply aux
  have hl := Nat.le_div_iff_mul_le cert.score_pos |>.mp
    (min_le_right b.size ((top-s)/b.score))
  omega

/-- Materializing the whole row avoids recomputing earlier blocks when the
next group asks the table for larger scores. -/
def step (Q top : ℕ) (b : Group) (t : Table) : Table :=
  let row := Array.ofFn (n:=top+1) (fun s => (best Q top b t true s, best Q top b t false s))
  ⟨fun s => (row[s]?.getD (0,0)).1, fun s => (row[s]?.getD (0,0)).2⟩

theorem step_sound {Q n top : ℕ} {P B : Finset ℕ} {b : Group} {t : Table}
    (cert : Certifies Q top B b) (old : Sound Q n top P t) (hQ : 0 < Q)
    (hP : ∀ p ∈ P, p.Prime) (dis : Disjoint B P) : Sound Q n top (P∪B) (step Q top b t) := by
  intro d s hd hs hscore cop u
  have h := best_bound cert old hQ hd hscore hs hP dis cop u
  have hs' : s < top+1 := by omega
  cases u <;> simpa [step,Table.atSign,Array.getElem?_eq_getElem,hs'] using h

end LegendreP2.FiniteSieve
