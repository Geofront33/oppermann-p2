import OppermannP2.HalfGreaves

/-! The finite weighted recurrence on a translated support. Adapted from
LegendreP2.JointMass, LegendreP2.GreavesSoft and LegendreP2.GreavesGroups
(Apache-2.0), with the sum and its normalization parameterized once. -/

namespace OppermannP2.HalfGreaves.Recurrence

open Finset LegendreP2.BlockSieve LegendreP2.FiniteSieve
open LegendreP2 (primeSubsetCount)
open LegendreP2.Greaves (GroupCertificate softFactor soft_truncation)
open private boundedTerm from LegendreP2.GreavesGroups

noncomputable section

def multiples (support : Finset ℕ) (d : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ m ∈ support, if d ∣ m then w m else 0

def softMass (support : Finset ℕ) (H : ℝ) (d : ℕ) (w : ℕ → ℝ) : ℝ :=
  (d:ℝ)/H * multiples support d w

def WeightedSound (Q : ℕ) (support : Finset ℕ) (H : ℝ) (top : ℕ)
    (P : Finset ℕ) (w : ℕ → ℝ) (t : Table) : Prop :=
  ∀ d s : ℕ, 0<d → s≤top → d^128≤2^s → (∀p∈P, d.Coprime p) →
    ∀ u : Bool, (Q:ℝ)*sign u * softMass support H d w ≤ (t.atSign u s:ℝ)

/-- Multiplying the old weight by a subset count is exactly the sum of the
    old weights at the product moduli used by the finite sieve. -/
theorem subset_layer (support : Finset ℕ) (d j : ℕ) (B : Finset ℕ) (f : ℕ → ℝ)
    (hcop : ∀ p ∈ B, d.Coprime p) :
    multiples support d (fun m => (primeSubsetCount B m j : ℝ)*f m) =
    ∑ T ∈ B.powersetCard j, multiples support (d*∏ p ∈ T,p) f := by
  classical
  unfold multiples
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  have eqv (T : Finset ℕ) (hT : T ∈ B.powersetCard j) :
      (d * ∏ p ∈ T,p) ∣ m ↔ d ∣ m ∧ (∏ p ∈ T,p) ∣ m := by
    have hc : d.Coprime (∏ p ∈ T,p) :=
      Nat.coprime_prod_right_iff.mpr (fun p hp => hcop p ((Finset.mem_powersetCard.mp hT).1 hp))
    exact ⟨fun h => ⟨(dvd_mul_right d _).trans h, (dvd_mul_left _ d).trans h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases hd : d ∣ m
  · simp only [ite_eq_left hd, primeSubsetCount, Finset.natCast_card_filter, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro T hT
    by_cases h : (∏ p ∈ T,p) ∣ m <;> simp [eqv T hT, h, hd]
  · rw [ite_eq_right hd]
    symm
    exact Finset.sum_eq_zero (fun T ht => ite_eq_right (fun h => hd ((eqv T ht).mp h).1))

def layer (support : Finset ℕ) (d : ℕ) (B : Finset ℕ) (j : ℕ) (f : ℕ → ℝ) :=
  ∑ T ∈ B.powersetCard j, multiples support (d*∏ p ∈ T,p) f

theorem weighted_truncation (support : Finset ℕ) (H : ℝ) (hH : 0 ≤ H) (d j : ℕ) (B : Finset ℕ) (w : ℕ→ℝ) (hw : ∀m, 0≤w m)
    {α : ℝ} (ha : 0≤α) (ha1 : α≤1) (hp : ∀ p∈B,p.Prime) (cop : ∀p∈B,d.Coprime p)
    (u : Bool) (hj : u=decide (Even j) ∨ B.card≤j) :
    sign u*softMass support H d (fun m => w m*softFactor B α m) ≤ (d:ℝ)/H*
      ∑ i∈range (j+1), sign (flip u i)*α^i*layer support d B i w := by
  rw [softMass,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg _) hH)
  simp only [layer,←subset_layer support d _ B w cop]
  simp only [multiples,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro m _
  by_cases hd : d∣m
  · simp only [ite_eq_left hd]
    have h := mul_le_mul_of_nonneg_right (soft_truncation B m j ha ha1 hp u hj) (hw m)
    rw [sum_mul] at h
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h
  · simp [hd]

private theorem rawLayer {Q top d s i : ℕ} {support P B : Finset ℕ} {H : ℝ} {b : Group} {t : Table} {α : ℝ}
    {w : ℕ→ℝ} (cert : GroupCertificate Q top B b α) (old : WeightedSound Q support H top P w t)
    (hd : 0<d) (hscore : d^128≤2^s) (hlim : s+i*b.score≤top) (hP : ∀ p∈P,p.Prime)
    (dis : Disjoint B P) (cop : ∀ p∈P,d.Coprime p) (u : Bool) :
    (Q:ℝ)*((d:ℝ)/H)*(sign u*layer support d B i w) ≤
      coeff B i*(t.atSign u (s+i*b.score):ℝ) := by
  classical
  unfold layer coeff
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
      (prod_le_prod (s:=U) (f:=fun p => p^128) (g:=fun _ => 2^b.score) (fun p hp => cert.scored p (sub hp)))
  have cp (p : ℕ) (hp : p∈P) : (d*divisor U).Coprime p := by
    apply Nat.coprime_mul_iff_left.mpr ⟨cop p hp,?_⟩
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    exact (Nat.coprime_primes (cert.primes q (sub hq)) (hP p hp)).mpr
      (fun e => Finset.disjoint_left.mp dis (sub hq) (e ▸ hp))
  have hb := old (d*divisor U) _ (Nat.mul_pos hd up) hlim sc cp u
  rw [softMass,Nat.cast_mul] at hb
  rw [inv_mul_eq_div,le_div_iff₀ ur]
  change (Q:ℝ)*((d:ℝ)/H)*(sign u*multiples support (d*divisor U) w)*(divisor U:ℝ) ≤ _
  convert hb using 1; ring

private theorem candidate_le {Q top d s j : ℕ} {support P B : Finset ℕ} {H : ℝ} {b : Group} {t : Table}
    {α : ℝ} {w : ℕ→ℝ} (cert : GroupCertificate Q top B b α) (old : WeightedSound Q support H top P w t)
    (hH : 0≤H) (hw : ∀m,0≤w m) (ha : 0≤α) (ha1 : α≤1) (hQ : 0<Q) (hd : 0<d) (score : d^128≤2^s)
    (lim : s+j*b.score≤top) (pp : ∀p∈P,p.Prime) (dis : Disjoint B P)
    (cop : ∀ p∈P∪B,d.Coprime p) (u : Bool) (hj : legal u j b.size) :
    (Q:ℝ)*sign u*softMass support H d (fun m => w m*softFactor B α m) ≤ candidate Q t b u s j := by
  have hj' : u=decide (Even j) ∨ B.card≤j := hj.imp_right (by
    intro he; subst j; exact cert.full (by omega))
  rw [mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (weighted_truncation support H hH d j B w hw ha ha1 cert.primes
    (fun p hp => cop p (mem_union_right _ hp)) u hj') (Nat.cast_nonneg Q))
  rw [←mul_assoc,mul_sum,candidate,Int.cast_sum]
  apply sum_le_sum
  intro i hi
  have il : i≤j := by simpa only [mem_range,Nat.lt_succ_iff] using hi
  have ilim : s+i*b.score≤top := (Nat.add_le_add_left (Nat.mul_le_mul_right _ il) _).trans lim
  have raw := rawLayer cert old hd score ilim pp dis (fun p hp => cop p (mem_union_left _ hp)) (flip u i)
  have hs := mul_le_mul_of_nonneg_left raw (pow_nonneg ha i)
  have hh : (Q:ℝ)*(d/H)*(sign (flip u i)*α^i*layer support d B i w) ≤
      (α^i*coeff B i)*(t.atSign (flip u i) (s+i*b.score):ℝ) := by linarith only [hs]
  by_cases h : i=0
  · subst i; simpa [LegendreP2.FiniteSieve.flip,coeff,divisor] using hh
  · rw [ite_eq_right h]; exact hh.trans (boundedTerm cert hQ _ i (by omega))

/-- The archived directed integer recurrence is valid for any finite
support and positive normalization length. This includes the two physical
Oppermann supports with length `2 * (n/2)`. -/
theorem weighted_step {Q top : ℕ} {support P B : Finset ℕ} {H : ℝ} {b : Group} {t : Table}
    {α : ℝ} {w : ℕ→ℝ} (cert : GroupCertificate Q top B b α) (old : WeightedSound Q support H top P w t)
    (hH : 0≤H) (hw : ∀m,0≤w m) (ha : 0≤α) (ha1 : α≤1) (hQ : 0<Q)
    (pp : ∀p∈P,p.Prime) (dis : Disjoint B P) :
    WeightedSound Q support H top (P∪B) (fun m => w m*softFactor B α m) (step Q top b t) := by
  intro d s hd hs sc cop u
  have sn : s<top+1 := by omega
  have ans : (Q:ℝ)*sign u*softMass support H d (fun m => w m*softFactor B α m) ≤best Q top b t u s := by
    unfold best
    split_ifs with hb
    · have no : B=∅ := card_eq_zero.mp (by have h:=cert.full (by simp [hb]); omega)
      subst B
      simp only [union_empty] at cop
      simpa [softFactor] using old d s hd hs sc cop u
    have aux (j : ℕ) (bound : s+j*b.score ≤ top) :
        (Q:ℝ)*sign u*softMass support H d (fun m=>w m*softFactor B α m) ≤ ((scan Q b t u s j).2:ℝ) := by
      induction j with
      | zero =>
        cases u
        · simp only [scan,sign,Bool.false_eq_true,ite_false,mul_neg,mul_one,neg_mul,Int.cast_zero]
          apply neg_nonpos.mpr
          apply mul_nonneg (Nat.cast_nonneg _)
          apply mul_nonneg (div_nonneg (Nat.cast_nonneg _) hH)
          apply sum_nonneg
          intro m _
          split_ifs
          · exact mul_nonneg (hw _) (pow_nonneg (sub_nonneg.mpr ha1) _)
          · rfl
        · simpa [scan,candidate,Table.atSign] using
            candidate_le cert old hH hw ha ha1 hQ hd sc bound pp dis cop true (j:=0) (Or.inl (by decide))
      | succ j ih =>
        have oldlim : s+j*b.score≤top := by rw [Nat.succ_mul] at bound; omega
        change _ ≤ ((if legal u (j+1) b.size then min _ _ else _ : ℤ):ℝ)
        split_ifs with ok
        · rw [Int.cast_min]
          have acc (k : ℕ) : (scan Q b t u s k).1=candidate Q t b u s k := by
            induction k with
            | zero => simp [scan,candidate]
            | succ k ih => simp [scan,candidate,sum_range_succ,ih,candidate]
          have h := candidate_le cert old hH hw ha ha1 hQ hd sc bound pp dis cop u ok
          rw [←acc] at h
          exact le_min (ih oldlim) h
        · exact ih oldlim
    apply aux
    have l := (Nat.le_div_iff_mul_le cert.score_pos).mp (min_le_right b.size ((top-s)/b.score))
    omega
  cases u <;> simpa [step,Table.atSign,Array.getElem?_eq_getElem,sn] using ans

end

end OppermannP2.HalfGreaves.Recurrence
