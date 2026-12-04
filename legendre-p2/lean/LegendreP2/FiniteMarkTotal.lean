module

public import LegendreP2.FiniteCharges

@[expose] public section

namespace LegendreP2.FiniteSieve
open Finset FiniteTriangle Cutpoints

private theorem edge_mono' {a b : ℕ} (hab : a≤b) : edge a ≤ edge b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (by exact_mod_cast hab) (by norm_num))

private theorem edge_positive (k : ℕ) : 0 < edge k := by unfold edge; positivity

private theorem bucket_mem (p a b : ℕ) :
    p∈MarkBuckets.bucket a b ↔ p.Prime ∧ edge a≤p ∧ (p:ℝ)<edge b := by
  simp only [MarkBuckets.bucket,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  exact ⟨And.right,fun h => ⟨Nat.le_floor h.2.2.le,h⟩⟩

private theorem bucket_sum (K : ℕ) (F : ℕ→ℝ) :
    (∑ k ∈ range K, ∑ p ∈ MarkBuckets.bucket (2816+k) (2816+(k+1)), F p) =
      ∑ p ∈ MarkBuckets.bucket 2816 (2816+K), F p := by
  induction K with
  | zero =>
    have h : MarkBuckets.bucket 2816 2816=∅ := by
      ext p; simp [bucket_mem]
    simp [h]
  | succ K ih =>
    let a := MarkBuckets.bucket 2816 (2816+K)
    let b := MarkBuckets.bucket (2816+K) (2816+(K+1))
    have un : a∪b = MarkBuckets.bucket 2816 (2816+(K+1)) := by
      ext p; simp only [a,b,Finset.mem_union,bucket_mem]
      have lo := edge_mono' (Nat.le_add_right 2816 K)
      have hi := edge_mono' (show 2816+K ≤ 2816+(K+1) by omega)
      constructor
      · rintro (⟨pr,h₁,h₂⟩|⟨pr,h₁,h₂⟩)
        · exact ⟨pr,h₁,h₂.trans_le hi⟩
        · exact ⟨pr,lo.trans h₁,h₂⟩
      · rintro ⟨pr,h₁,h₂⟩; by_cases H : (p:ℝ)< edge (2816+K:ℕ)
        · exact .inl ⟨pr,h₁,H⟩
        · exact .inr ⟨pr,le_of_not_gt H,h₂⟩
    have dis : Disjoint a b := by
      apply Finset.disjoint_left.mpr
      intro p ha hb
      exact ((bucket_mem ..).mp ha).2.2.not_ge ((bucket_mem ..).mp hb).2.1
    rw [Finset.sum_range_succ,ih,←un,Finset.sum_union dis]

def smallSet (z : ℕ) := (Nat.primesBelow (2^22)).filter (z≤·)
def smallScore (p : ℕ) := (p^128).log2
def smallCost (t : Table) (Y z : ℕ) : ℕ :=
  ∑ p ∈ smallSet z, directCost t Y p (smallScore p+1) (smallScore p)

private theorem small_score_lower {p : ℕ} (hp : p.Prime) : edge (smallScore p) ≤ p := by
  apply le_of_pow_le_pow_left₀ (n:=128) (by decide) (Nat.cast_nonneg p)
  have h : (edge (smallScore p))^128 = (2:ℝ)^(smallScore p) := by
    rw [edge,←Real.rpow_mul_natCast (by norm_num)]; norm_num
  rw [h]; exact_mod_cast Nat.log2_self_le (pow_ne_zero _ hp.ne_zero)

set_option exponentiation.threshold 2900 in
theorem small_score_range {p : ℕ} (hp : p<2^22) : smallScore p < 2816 := by
  have h : p^128 < 2^2816 := by
    simpa only [←pow_mul] using Nat.pow_lt_pow_left hp (by decide : 128≠0)
  by_cases hz : p=0
  · simp [smallScore,hz]
  exact (Nat.log2_lt (pow_ne_zero _ hz)).mpr h

theorem smallCost_sound {Q n top z K : ℕ} {t : Table} (old : Sound Q n top z.primesBelow t)
    (hs : 2816≤top) :
    (∑ p ∈ smallSet z, primeCharge Q n z (2816+K) p / p) ≤ smallCost t (2816+K) z := by
  rw [smallCost,Nat.cast_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hlim,hz⟩ := Finset.mem_filter.mp hp
  obtain ⟨lt,pr⟩ := Nat.mem_primesBelow.mp hlim
  have h := small_score_range lt
  exact directCost_sound old pr hz (by omega) (Nat.lt_log2_self.le) (by omega) (by omega)
    (small_score_lower pr)

/-- A single backward pass computes both the suffix maximum and the sum of
rounded bucket costs. Coordinates in this recursion are offsets from 2816. -/
def tailScan (f : ℕ→ℕ) (a : ℕ) : ℕ→ℕ×ℕ
  | 0 => (0,0)
  | j+1 =>
    let next := tailScan f (a+1) j
    let mx := max (f a) next.1
    (mx, next.2 + Elementary.up mx (2816+a))

def tailCost (t : Table) (K : ℕ) :=
  let r := tailScan (fun k => bucketCost t (2816+K) (2816+k)) 0 K
  r.2 + Elementary.up (400000*r.1) ((69*22)^3)

private theorem tailScan_eq (f : ℕ→ℕ) (a j : ℕ) :
    tailScan f a j = (MarkBuckets.suffix f a j, ∑ i ∈ range j,
      Elementary.up (MarkBuckets.suffix f (a+i) (j-i)) (2816+(a+i))) := by
  induction j generalizing a with
  | zero => simp [tailScan,MarkBuckets.suffix]
  | succ j ih =>
    rw [tailScan,ih,MarkBuckets.suffix,Finset.sum_range_succ']
    simp only [Nat.add_zero,Nat.sub_zero,Nat.add_sub_add_right]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [show a+1+i=a+(i+1) by omega]

theorem tailCost_eq (t : Table) (K : ℕ) :
    tailCost t K = MarkBuckets.total K (fun k => bucketCost t (2816+K) (2816+k)) := by
  simp [tailCost,tailScan_eq,MarkBuckets.total,MarkBuckets.envelope]

theorem mark_readout_of_tail {Q n top z K : ℕ} {t : Table} (old : Sound Q n top z.primesBelow t)
    (hz : z≤2^22) (hs : 2816+K≤top) {tail : ℝ}
    (upper : (∑ k∈range K, ∑ p∈MarkBuckets.bucket (2816+k) (2816+(k+1)),
        primeCharge Q n z (2816+K) p/p) ≤ tail) :
    (Q:ℝ)/H n * (∑ m∈Richert.rough n z, g n m*Richert.charges (edge (2816+K:ℕ)) m) ≤
      (smallCost t (2816+K) z : ℝ) + tail := by
  have E : edge (2816:ℕ) = (2:ℝ)^22 := by
    norm_num [edge, show (2816:ℝ)/128=(22:ℕ) by norm_num,Real.rpow_natCast]
  have lo := edge_mono' (Nat.le_add_right 2816 K)
  have hy : 1<edge (2816+K:ℕ) := lt_of_lt_of_le (by rw [E]; norm_num) lo
  rw [marked_sum n z _ hy,Finset.mul_sum]
  let F (p : ℕ) := primeCharge Q n z (2816+K) p / p
  let S := (Nat.primesBelow ⌈edge (2816+K:ℕ)⌉₊).filter (z≤·)
  have eqn : (∑ p∈S, (Q:ℝ)/H n*(Richert.unitCharge (edge (2816+K:ℕ)) p * roughMultiples n z p)) =
      ∑ p∈S, F p := by
    apply Finset.sum_congr rfl
    intro p hp
    have pr := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2
    have nz : (p:ℝ)≠0 := by exact_mod_cast pr.ne_zero
    unfold F primeCharge
    field_simp
  rw [eqn]
  have un : S = smallSet z ∪ MarkBuckets.bucket 2816 (2816+K) := by
    ext p
    simp only [S,smallSet,Finset.mem_filter,Nat.mem_primesBelow,Nat.lt_ceil,Finset.mem_union,bucket_mem,E]
    by_cases hp : p<2^22
    · have hr : (p:ℝ)<(2:ℝ)^22 := by exact_mod_cast hp
      have hlt := hr.trans_le (E ▸ lo)
      simp only [hp,hr.not_ge,hlt]; tauto
    · have hr : (2:ℝ)^22≤p := by exact_mod_cast le_of_not_gt hp
      have hzp : z≤p := hz.trans (le_of_not_gt hp)
      simp only [hp,hr,hzp]; tauto
  have dis : Disjoint (smallSet z) (MarkBuckets.bucket 2816 (2816+K)) := by
    apply Finset.disjoint_left.mpr
    intro p hp hb
    have h₁ := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).1
    have h₂ := ((bucket_mem ..).mp hb).2.1
    rw [E] at h₂
    exact (not_le_of_gt h₁) (by exact_mod_cast h₂)
  rw [un,Finset.sum_union dis,←bucket_sum]
  exact add_le_add (smallCost_sound old (by omega)) upper

theorem mark_readout {Q n top z K : ℕ} {t : Table} {C : ℝ}
    (hd : Dusart56 C) (old : Sound Q n top z.primesBelow t)
    (hz : z≤2^22) (hs : 2816+K≤top) :
    (Q:ℝ)/H n * (∑ m∈Richert.rough n z, g n m*Richert.charges (edge (2816+K:ℕ)) m) ≤
      (smallCost t (2816+K) z : ℝ) + tailCost t K := by
  apply mark_readout_of_tail old hz hs
  rw [tailCost_eq]
  exact largeCharges_sound hd old hz hs

end LegendreP2.FiniteSieve
