module

public import LegendreP2.GreavesSoft

@[expose] public section

namespace LegendreP2.Greaves
open Finset FiniteTriangle FiniteSieve BlockSieve
noncomputable section

/-- The size slot can be the true size or an unattainable order, as in
analytic_group(). At an attainable full-block truncation it must cover B. -/
structure GroupCertificate (Q top : ℕ) (B : Finset ℕ) (b : Group) (α : ℝ) : Prop where
  score_pos : 0<b.score
  full : b.size*b.score≤top → B.card≤b.size
  primes : ∀p∈B,p.Prime
  scored : ∀p∈B,p^128≤2^b.score
  enclosure : ∀ i, i*b.score≤top →
    (b.low i:ℝ)≤Q*(α^i*coeff B i) ∧ Q*(α^i*coeff B i)≤b.high i

theorem groupCertificate_of_soften {Q top num den : ℕ} {B : Finset ℕ} {b : Group}
    (hQ : 0<Q) (hd : 0<den) (sp : 0<b.score) (full : b.size*b.score≤top → B.card≤b.size)
    (pr : ∀p∈B,p.Prime) (sc : ∀p∈B,p^128≤2^b.score)
    (bounds : ∀ i, i*b.score≤top → (b.low i:ℝ) ≤ Q*coeff B i ∧ Q*coeff B i ≤ b.high i) :
    GroupCertificate Q top B (soften Q num den b) ((num:ℝ)/den) := by
  refine ⟨sp,full,pr,sc,?_⟩
  intro i hi
  obtain ⟨l,u⟩ := bounds i hi
  exact soften_enclose hQ hd b i (sum_nonneg fun _ _ => by positivity) l u

private theorem boundedTerm {Q top : ℕ} {B : Finset ℕ} {b : Group} {α : ℝ}
    (cert : GroupCertificate Q top B b α) (hQ : 0<Q) (z : ℤ) (i : ℕ) (hi : i*b.score≤top) :
    (α^i*coeff B i)*z ≤ (addterm Q b z i : ℝ) := by
  obtain ⟨lo,up⟩ := cert.enclosure i hi
  unfold addterm
  apply le_trans _ (ceilZ_bound _ hQ)
  rw [le_div_iff₀ (by exact_mod_cast hQ)]
  by_cases hz : 0≤z
  · rw [if_pos hz]; push_cast
    linarith only [mul_le_mul_of_nonneg_right up (by exact_mod_cast hz : (0:ℝ)≤z)]
  · rw [if_neg hz]; push_cast
    linarith only [mul_le_mul_of_nonpos_right lo (by exact_mod_cast (le_of_not_ge hz) : (z:ℝ)≤0)]

private theorem rawLayer {Q n top d s i : ℕ} {P B : Finset ℕ} {b : Group} {t : Table} {α : ℝ}
    {w : ℕ→ℝ} (cert : GroupCertificate Q top B b α) (old : WeightedSound Q n top P w t)
    (hd : 0<d) (hscore : d^128≤2^s) (hlim : s+i*b.score≤top) (hP : ∀ p∈P,p.Prime)
    (dis : Disjoint B P) (cop : ∀ p∈P,d.Coprime p) (u : Bool) :
    (Q:ℝ)*((d:ℝ)/H n)*(sign u*JointMass.layer n d B i w) ≤
      coeff B i*(t.atSign u (s+i*b.score):ℝ) := by
  classical
  unfold JointMass.layer coeff
  rw [sum_mul, mul_sum, mul_sum]
  apply sum_le_sum
  intro U hU
  obtain ⟨sub,ct⟩ := mem_powersetCard.mp hU
  have up : 0<divisor U := prod_pos fun p hp => (cert.primes p (sub hp)).pos
  have ur : 0<(divisor U:ℝ) := by exact_mod_cast up
  have sc : (d*divisor U)^128≤2^(s+i*b.score) := by
    rw [mul_pow,pow_add,←ct,pow_mul]
    apply Nat.mul_le_mul hscore
    simpa only [divisor,prod_pow,prod_const] using
      (prod_le_prod' (s:=U) (f:=fun p => p^128) (g:=fun _ => 2^b.score) (fun p hp => cert.scored p (sub hp)))
  have cp (p : ℕ) (hp : p∈P) : (d*divisor U).Coprime p := by
    apply Nat.coprime_mul_iff_left.mpr ⟨cop p hp,?_⟩
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    exact (Nat.coprime_primes (cert.primes q (sub hq)) (hP p hp)).mpr
      (fun e => Finset.disjoint_left.mp dis (sub hq) (e ▸ hp))
  have hb := old (d*divisor U) _ (Nat.mul_pos hd up) hlim sc cp u
  rw [softMass,Nat.cast_mul] at hb
  rw [inv_mul_eq_div,le_div_iff₀ ur]
  change (Q:ℝ)*((d:ℝ)/H n)*(sign u*JointMass.multiples n (d*divisor U) w)*(divisor U:ℝ) ≤ _
  convert hb using 1; ring

private theorem candidate_le {Q n top d s j : ℕ} {P B : Finset ℕ} {b : Group} {t : Table}
    {α : ℝ} {w : ℕ→ℝ} (cert : GroupCertificate Q top B b α) (old : WeightedSound Q n top P w t)
    (hw : ∀m,0≤w m) (ha : 0≤α) (ha1 : α≤1) (hQ : 0<Q) (hd : 0<d) (score : d^128≤2^s)
    (lim : s+j*b.score≤top) (pp : ∀p∈P,p.Prime) (dis : Disjoint B P)
    (cop : ∀ p∈P∪B,d.Coprime p) (u : Bool) (hj : legal u j b.size) :
    (Q:ℝ)*sign u*softMass n d (fun m => w m*softFactor B α m) ≤ candidate Q t b u s j := by
  have hj' : u=decide (Even j) ∨ B.card≤j := hj.imp_right (by
    intro he; subst j; exact cert.full (by omega))
  rw [mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (weighted_truncation n d j B w hw ha ha1 cert.primes
    (fun p hp => cop p (mem_union_right _ hp)) u hj') (Nat.cast_nonneg Q))
  rw [←mul_assoc,mul_sum,candidate,Int.cast_sum]
  apply sum_le_sum
  intro i hi
  have il : i≤j := by simpa only [mem_range,Nat.lt_succ_iff] using hi
  have ilim : s+i*b.score≤top := (Nat.add_le_add_left (Nat.mul_le_mul_right _ il) _).trans lim
  have raw := rawLayer cert old hd score ilim pp dis (fun p hp => cop p (mem_union_left _ hp)) (flip u i)
  have hs := mul_le_mul_of_nonneg_left raw (pow_nonneg ha i)
  have hh : (Q:ℝ)*(d/H n)*(sign (flip u i)*α^i*JointMass.layer n d B i w) ≤
      (α^i*coeff B i)*(t.atSign (flip u i) (s+i*b.score):ℝ) := by linarith only [hs]
  by_cases h : i=0
  · subst i; simpa [FiniteSieve.flip,coeff,divisor] using hh
  · rw [if_neg h]; exact hh.trans (boundedTerm cert hQ _ i (by omega))

/-- One entire apply_group step, with the same directed integer truncations
as the verifier, now bounds actual tent weights multiplied by the soft factors. -/
theorem weighted_step {Q n top : ℕ} {P B : Finset ℕ} {b : Group} {t : Table}
    {α : ℝ} {w : ℕ→ℝ} (cert : GroupCertificate Q top B b α) (old : WeightedSound Q n top P w t)
    (hw : ∀m,0≤w m) (ha : 0≤α) (ha1 : α≤1) (hQ : 0<Q)
    (pp : ∀p∈P,p.Prime) (dis : Disjoint B P) :
    WeightedSound Q n top (P∪B) (fun m => w m*softFactor B α m) (step Q top b t) := by
  intro d s hd hs sc cop u
  have sn : s<top+1 := by omega
  have ans : (Q:ℝ)*sign u*softMass n d (fun m => w m*softFactor B α m) ≤best Q top b t u s := by
    unfold best
    split_ifs with hb
    · have no : B=∅ := card_eq_zero.mp (by have h:=cert.full (by simp [hb]); omega)
      subst B
      simp only [union_empty] at cop
      simpa [softFactor] using old d s hd hs sc cop u
    have aux (j : ℕ) (bound : s+j*b.score ≤ top) :
        (Q:ℝ)*sign u*softMass n d (fun m=>w m*softFactor B α m) ≤ ((scan Q b t u s j).2:ℝ) := by
      induction j with
      | zero =>
        cases u
        · simp only [scan,sign,Bool.false_eq_true,if_false,mul_neg,mul_one,neg_mul,Int.cast_zero]
          apply neg_nonpos.mpr
          apply mul_nonneg (Nat.cast_nonneg _)
          apply mul_nonneg (by unfold H; positivity)
          apply sum_nonneg
          intro m _
          split_ifs
          · exact mul_nonneg (hw _) (pow_nonneg (sub_nonneg.mpr ha1) _)
          · rfl
        · simpa [scan,candidate,Table.atSign] using
            candidate_le cert old hw ha ha1 hQ hd sc bound pp dis cop true (j:=0) (Or.inl (by decide))
      | succ j ih =>
        have oldlim : s+j*b.score≤top := by rw [Nat.succ_mul] at bound; omega
        change _ ≤ ((if legal u (j+1) b.size then min _ _ else _ : ℤ):ℝ)
        split_ifs with ok
        · rw [Int.cast_min]
          have acc (k : ℕ) : (scan Q b t u s k).1=candidate Q t b u s k := by
            induction k with
            | zero => simp [scan,candidate]
            | succ k ih => simp [scan,candidate,sum_range_succ,ih,candidate]
          have h := candidate_le cert old hw ha ha1 hQ hd sc bound pp dis cop u ok
          rw [←acc] at h
          exact le_min (ih oldlim) h
        · exact ih oldlim
    apply aux
    have l := (Nat.le_div_iff_mul_le cert.score_pos).mp (min_le_right b.size ((top-s)/b.score))
    omega
  cases u <;> simpa [step,Table.atSign,Array.getElem?_eq_getElem,sn] using ans

end
end LegendreP2.Greaves
