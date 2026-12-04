module

public import LegendreP2.BuchstabTwoCutPhysical
public import LegendreP2.TwoCutSmallPrimes

@[expose] public section

namespace LegendreP2.BuchstabTwoCut
open FiniteSieve FiniteTriangle Cutpoints Finset
noncomputable section

private theorem bucket_mem (p a b : ℕ) :
    p∈MarkBuckets.bucket a b ↔ p.Prime ∧ edge a≤p ∧ (p:ℝ)<edge b := by
  simp only [MarkBuckets.bucket,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  exact ⟨And.right,fun h => ⟨Nat.le_floor h.2.2.le,h⟩⟩

theorem score_buckets {C : ℝ} (hd : Dusart56 C) (base : ℕ) (hb : base≤22) (K : ℕ) (F : ℕ → ℕ) :
    (∑ p ∈ (Nat.primesBelow ⌈edge (2816+K:ℕ)⌉₊).filter (2^base≤·),
      (F (smallScore p):ℝ)/p) ≤ smallFee F (SimdReciprocal.bins base) + (highFee K F:ℝ) := by
  let S := (Nat.primesBelow ⌈edge (2816+K:ℕ)⌉₊).filter (2^base≤·)
  let T := MarkBuckets.bucket 2816 (2816+K)
  have E : edge (2816:ℕ) = (2:ℝ)^22 := by
    norm_num [edge, show (2816:ℝ)/128=(22:ℕ) by norm_num,Real.rpow_natCast]
  have lo : edge 2816≤edge (2816+K:ℕ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_add_right 2816 K) (by norm_num))
  have un : S=smallSet (2^base) ∪ T := by
    ext p
    simp only [S,T,smallSet,Finset.mem_filter,Nat.mem_primesBelow,Nat.lt_ceil,Finset.mem_union,bucket_mem,E]
    by_cases hp : p<2^22
    · have hr : (p:ℝ)<(2:ℝ)^22 := by exact_mod_cast hp
      have hlt := hr.trans_le (E ▸ lo)
      simp only [hp,hr.not_ge,hlt]; tauto
    · have hr : (2:ℝ)^22≤p := by exact_mod_cast le_of_not_gt hp
      have hzp : 2^base≤p := (Nat.pow_le_pow_right (by decide : 0<2) hb).trans (le_of_not_gt hp)
      simp only [hp,hr,hzp]; tauto
  have dis : Disjoint (smallSet (2^base)) T := by
    apply Finset.disjoint_left.mpr
    intro p hp hT
    have h₁ := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).1
    have h₂ := ((bucket_mem ..).mp hT).2.1
    rw [E] at h₂
    exact (not_le_of_gt h₁) (by exact_mod_cast h₂)
  change (∑ p∈S,_) ≤ _
  rw [un,Finset.sum_union dis,highFee_eq]
  apply add_le_add (smallFee_actual F base)
  let idx (p : ℕ) := smallScore p-2816
  have scoremem {p a b : ℕ} : p∈MarkBuckets.bucket a b ↔ p.Prime ∧ a≤smallScore p ∧ smallScore p<b := by
    rw [bucket_mem]
    constructor
    · rintro ⟨pr,low,high⟩
      exact ⟨pr,le_of_not_gt (mt (score_lt_edge pr).mp low.not_gt),(score_lt_edge pr).mpr high⟩
    · rintro ⟨pr,low,high⟩
      exact ⟨pr,le_of_not_gt (mt (score_lt_edge pr).mpr low.not_gt),(score_lt_edge pr).mp high⟩
  have cover : ∀ p∈T,idx p∈range K := by
    intro p hp
    obtain ⟨_,hl,hu⟩ := scoremem.mp hp
    simp only [idx,Finset.mem_range]; omega
  have fiber (k : ℕ) (hk : k∈range K) : T.filter (fun p=>idx p=k) =
      MarkBuckets.bucket (2816+k) (2816+(k+1)) := by
    ext p
    simp only [T,mem_filter,scoremem,idx]
    have bound := mem_range.mp hk
    constructor
    · rintro ⟨⟨pr,lo,hi⟩,eq⟩; exact ⟨pr,by omega,by omega⟩
    · rintro ⟨pr,lo,hi⟩; exact ⟨⟨pr,by omega,by omega⟩,by omega⟩
  rw [←Finset.sum_fiberwise_of_maps_to cover (fun p=>(F (smallScore p):ℝ)/p)]
  simp_rw [Finset.sum_congr rfl (fun k hk => congrArg (fun a:Finset ℕ=> ∑ p∈a,(F (smallScore p):ℝ)/p) (fiber k hk))]
  apply MarkBuckets.total_sound hd _ _ (fun _ p=>(F (smallScore p):ℝ))
  intro k _ p hp
  obtain ⟨_,lo,hi⟩ := scoremem.mp hp
  rw [show smallScore p=2816+k by omega]

theorem one_mark {n z Q top p Y : ℕ} {t : Table} (h : Sound Q n top z.primesBelow t)
    (hp : p.Prime) (hz : z≤p) (hy : 0<Y) (inTop : smallScore p+1≤top) (a : ℕ) :
    (Q:ℝ)/H n*((a:ℝ)*roughMultiples n z p)/(Y:ℝ) ≤
      (Elementary.up (cap t (smallScore p+1)*a) Y:ℝ)/p := by
  have read := prime_readout h hp hz inTop (Nat.lt_log2_self.le)
  have c : (t.pos (smallScore p+1):ℝ)≤cap t (smallScore p+1) := by exact_mod_cast Int.self_le_toNat _
  have ic := read.trans (div_le_div_of_nonneg_right c (Nat.cast_nonneg p))
  have sc : 0≤(a/Y:ℝ) := div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg Y)
  have ceil := up_real (cap t (smallScore p+1)*a) Y hy
  push_cast only [Nat.cast_mul] at ceil
  calc
    _ = (a/Y:ℝ)*((Q:ℝ)/H n*roughMultiples n z p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ic sc
    _ = ((cap t (smallScore p+1):ℝ)*a/Y)/p := by ring
    _ ≤ _ := div_le_div_of_nonneg_right ceil (Nat.cast_nonneg p)

theorem paid_bound {C : ℝ} (hd : Dusart56 C) {n : ℕ} {t u : Table}
    (ht : Sound Grid.Q n 11559 (2^17:ℕ).primesBelow t)
    (hu : Sound Grid.Q n 11559 (2^19:ℕ).primesBelow u) :
    (Grid.Q:ℝ)/H n * paid n ≤
      smallFee (scoreFee 21936 10912 2432 t u) (SimdReciprocal.bins 17) +
        (highFee 8096 (scoreFee 21936 10912 2432 t u):ℝ) := by
  let a := ordinary 21936 10912 2432
  let b := rebate 21936 10912 2432
  have stop (k : ℕ) (hk : 10912≤k) : a k=0 ∧ b k=0 := by
    have h := ordinary_add (J:=21936) (Y:=10912) (R:=2432) (by decide) k
    change ordinary ..=0 ∧ rebate ..=0
    omega
  rw [paid, factorMarks_eq (low:=2^17) (Y:=10912) (by decide) _ (fun k hk=>(stop k hk).1),
    factorMarks_eq (low:=2^17) (Y:=10912) (by decide) _ (fun k hk=>(stop k hk).2)]
  apply le_trans _ (score_buckets hd 17 (by decide) 8096 (scoreFee 21936 10912 2432 t u))
  rw [←Finset.sum_add_distrib,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hp',low⟩ := Finset.mem_filter.mp hp
  obtain ⟨elt,pr⟩ := Nat.mem_primesBelow.mp hp'
  have sk : smallScore p<10912 := (score_lt_edge pr).mpr (Nat.lt_ceil.mp elt)
  have left := one_mark ht pr low (by decide : 0<10912) (by omega) (a (smallScore p))
  have right : (Grid.Q:ℝ)/H n*((b (smallScore p):ℝ)*roughMultiples n (2^19) p)/10912 ≤
      (Elementary.up (cap u (smallScore p+1)*b (smallScore p)) 10912:ℝ)/p := by
    by_cases big : 2^19≤p
    · exact one_mark hu pr big (by decide) (by omega) _
    · have hscore : smallScore p<2432 := by
        rw [smallScore,Nat.log2_lt (pow_ne_zero _ pr.ne_zero)]
        simpa only [←pow_mul] using Nat.pow_lt_pow_left (lt_of_not_ge big) (by decide : 128≠0)
      simp [b,rebate,hscore.not_ge,Elementary.up]
  conv_rhs => rw [scoreFee,Nat.cast_add,add_div]
  rw [add_div,mul_add]
  dsimp only [a,b]
  dsimp only [a,b] at left right
  push_cast only [Nat.cast_ofNat] at left
  linarith only [left,right]

end
end LegendreP2.BuchstabTwoCut
