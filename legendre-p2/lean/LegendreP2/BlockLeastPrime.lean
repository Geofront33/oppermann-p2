module

public import LegendreP2.DyadicMass

@[expose] public section

namespace LegendreP2.BlockSieve
open Finset
noncomputable section

private theorem raw_insert (n d p : ℕ) {P : Finset ℕ} (hd : 0<d)
    (hp : p.Prime) (hf : p∉P) (hP : ∀q∈P,q.Prime) :
    raw n d (insert p P) = raw n d P - raw n (d*p) P := by
  have h := full_block n d 1 (B:={p}) hd
    (Finset.disjoint_singleton_right.mpr hf) hP (by simpa using hp) (by simp)
  simpa [sum_range_succ, layer, divisor, powersetCard_one, sub_eq_add_neg, add_comm] using h

/-- Process a finite family in increasing prime order. Each removed cofactor
is charged exactly once, even when its smallest new factor is repeated. -/
theorem least_prime_identity (n d : ℕ) {P B : Finset ℕ} (hd : 0 < d)
    (hP : ∀p∈P,p.Prime) (hB : ∀p∈B,p.Prime) (hdis : Disjoint P B) :
    raw n d (P∪B) = raw n d P -
      ∑ p ∈ B, raw n (d*p) (P∪B.filter (·<p)) := by
  classical
  induction B using Finset.induction_on_max with
  | empty => simp
  | @insert p B hlt ih =>
    have hp := hB p (mem_insert_self ..)
    have hB' : ∀q∈B,q.Prime := fun q hq => hB q (mem_insert_of_mem hq)
    have hb : p∉B := fun h => (hlt p h).false
    have hdis' : Disjoint P B := hdis.mono_right (subset_insert ..)
    have hpP : p∉P := fun h => Finset.disjoint_left.mp hdis h (mem_insert_self ..)
    have hf : (insert p B).filter (·<p) = B := by
      ext q
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl|hq, hq'⟩
        · exact False.elim (lt_irrefl _ hq')
        · exact hq
      · exact fun hq => ⟨Or.inr hq,hlt q hq⟩
    have he (q : ℕ) (hq : q∈B) :
        (insert p B).filter (·<q) = B.filter (·<q) := by
      ext r
      simp only [mem_filter,mem_insert]
      constructor
      · rintro ⟨rfl|hr, hlt'⟩
        · exact False.elim ((hlt q hq).not_gt hlt')
        · exact ⟨hr,hlt'⟩
      · exact fun h => ⟨Or.inr h.1,h.2⟩
    rw [union_insert, raw_insert n d p hd hp (by simp [hpP,hb])
      (fun q hq => (mem_union.mp hq).elim (hP q) (hB' q)), ih hB' hdis',sum_insert hb,hf]
    have sum_eq := sum_congr rfl (fun q hq => congrArg (fun C => raw n (d*q) (P∪C)) (he q hq))
    rw [sum_eq]
    ring

theorem raw_antitone (n d : ℕ) : Antitone (raw n d) := by
  classical
  intro P B hsub
  apply sum_le_sum
  intro m _
  by_cases h : Survives B d m
  · have hs : Survives P d m := ⟨h.1,fun p hp => h.2 p (hsub hp)⟩
    simp [h,hs]
  · simp only [if_neg h]
    split_ifs
    · exact div_nonneg (le_max_left ..) (Nat.cast_nonneg _)
    · exact le_rfl

/-- Each prime may use the earlier cutoff assigned to its own score cell.
Using it in the subtracted mass yields the manuscript's lower bound. -/
theorem least_prime_lower (n d : ℕ) {P B : Finset ℕ} (hd : 0 < d)
    (hP : ∀p∈P,p.Prime) (hB : ∀p∈B,p.Prime) (hdis : Disjoint P B)
    (C : ℕ → Finset ℕ) (earlier : ∀p∈B,C p ⊆ P ∪ B.filter (·<p)) :
    raw n d P - ∑ p ∈ B, raw n (d*p) (C p) ≤ raw n d (P∪B) := by
  rw [least_prime_identity n d hd hP hB hdis]
  exact sub_le_sub_left (sum_le_sum fun p hp => raw_antitone n (d*p) (earlier p hp)) _

open DyadicMass in
/-- With the actual cutoffs, this compares the normalized mass at z to a
lower bound at any earlier u and upper bounds for the intervening marked
primes. The individual density factors are those of the actual cell starts. -/
theorem cutoff_lower {n d : ℕ} (hd : 0 < d) {u z : ℝ} (huz : u ≤ z)
    (c : ℕ → ℝ) (past : ∀ p ∈ primesBelow z \ primesBelow u, c p ≤ p)
    (L : ℝ) (U : ℕ → ℝ)
    (base : V (primesBelow u)*L ≤ T n d (primesBelow u))
    (mark : ∀ p ∈ primesBelow z \ primesBelow u,
      T n (d*p) (primesBelow (c p)) ≤ V (primesBelow (c p))*U p) :
    V (primesBelow u)/V (primesBelow z)*L -
      ∑ p ∈ primesBelow z \ primesBelow u, V (primesBelow (c p))/V (primesBelow z)*U p/p ≤
      T n d (primesBelow z)/V (primesBelow z) := by
  classical
  let P := primesBelow u
  let Z := primesBelow z
  let B := Z \ P
  have sub : P ⊆ Z := fun q hq =>
    let h := mem_primesBelow.mp hq
    mem_primesBelow.mpr ⟨h.1,h.2.trans_le huz⟩
  have un : P ∪ B = Z := by
    ext q
    simp only [B, mem_union,mem_sdiff]
    by_cases hq : q∈P
    · simp [hq,sub hq]
    · simp [hq]
  have bp (p : ℕ) (hp : p∈B) := (mem_primesBelow.mp (mem_sdiff.mp hp).1).1
  have zb (q : ℕ) (hq : q∈Z) := (mem_primesBelow.mp hq).1
  have vp := V_pos zb
  have earlier (p : ℕ) (hp : p∈B) : primesBelow (c p) ⊆ P ∪ B.filter (·<p) := by
    intro q hq
    have hq' := mem_primesBelow.mp hq
    have hp' := mem_primesBelow.mp (mem_sdiff.mp hp).1
    have hlt := hq'.2.trans_le (past p hp)
    by_cases hu : q∈P
    · exact mem_union_left _ hu
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨mem_primesBelow.mpr ⟨hq'.1,hlt.trans hp'.2⟩,hu⟩,by exact_mod_cast hlt⟩)
  have rawBound := least_prime_lower n d hd (fun _ hq => (mem_primesBelow.mp hq).1)
    bp disjoint_sdiff (fun p => primesBelow (c p)) earlier
  rw [un] at rawBound
  have mulBound := mul_le_mul_of_nonneg_left rawBound (div_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg n))
  rw [mul_sub, Finset.mul_sum] at mulBound
  have m (p : ℕ) (hp : p∈B) : (d:ℝ)/n*raw n (d*p) (primesBelow (c p)) ≤
      V (primesBelow (c p))*U p/p := by
    have pp : 0 < (p:ℝ) := by exact_mod_cast (bp p hp).pos
    apply (le_div_iff₀ pp).mpr
    simpa only [T,Nat.cast_mul,mul_div_assoc,mul_assoc,mul_comm,mul_left_comm,div_eq_mul_inv] using mark p hp
  have final : V P * L - (∑ p ∈ B, V (primesBelow (c p))*U p/p) ≤ T n d Z :=
    (sub_le_sub base (sum_le_sum m)).trans mulBound
  change V P / V Z * L - (∑ p ∈ B, V (primesBelow (c p)) / V Z * U p / p) ≤ T n d Z / V Z
  calc
    _ = (V P * L - (∑ p ∈ B, V (primesBelow (c p))*U p/p)) / V Z := by
      rw [sub_div, Finset.sum_div]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro p _
        ring
    _ ≤ _ := div_le_div_of_nonneg_right final vp.le

end
end LegendreP2.BlockSieve
