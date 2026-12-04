module

public import LegendreP2.GreavesFirstNumbers

@[expose] public section

namespace LegendreP2.Greaves.First
open Finset FiniteSieve Cutpoints MarkBuckets
noncomputable section
set_option maxRecDepth 30000

def prior (k : ℕ) := Nat.primesBelow ⌈edge k⌉₊

theorem prior_union {a b : ℕ} (ab : a≤b) : prior a ∪ bucket a b = prior b := by
  ext p
  simp only [prior,bucket,mem_union,mem_filter,mem_range,Nat.lt_succ_iff,Nat.mem_primesBelow,Nat.lt_ceil]
  have ord : edge a≤edge b := Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (by exact_mod_cast ab) (by norm_num))
  constructor
  · rintro (⟨lo,pr⟩|⟨_,pr,_,hi⟩)
    · exact ⟨lo.trans_le ord,pr⟩
    · exact ⟨hi,pr⟩
  · rintro ⟨hi,pr⟩
    by_cases lo : (p:ℝ)<edge a
    · exact Or.inl ⟨lo,pr⟩
    · exact Or.inr ⟨Nat.le_floor hi.le,pr,not_lt.mp lo,hi⟩

theorem bucket_disjoint {a b : ℕ} : Disjoint (bucket a b) (prior a) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have t := (mem_filter.mp hp).2.2.1
  exact (Nat.lt_ceil.mp (Nat.mem_primesBelow.mp hq).1).not_ge t

private theorem lower_mantissa : ∀j : Fin 128, Grid.Q≤(Grid.cell j.val).1 := by decide +kernel

private theorem edge_split (k : ℕ) : edge k=(2:ℝ)^(k/128:ℕ)*edge (k%128:ℕ) := by
  have adv := Nat.mod_add_div k 128
  have e : (k:ℝ)/128 = ((k/128:ℕ):ℝ)+((k%128:ℕ):ℝ)/128 := by
    have t := congrArg (fun m : ℕ=>(m:ℝ)) adv
    push_cast at t;linarith
  rw [edge,e,Real.rpow_add (by norm_num),Real.rpow_natCast,edge]

theorem lowerCut_bounds (k : ℕ) : 0<lowerCut k ∧ lowerCut k^128≤2^k := by
  have l := lower_mantissa ⟨k%128,by omega⟩
  have q := Grid.cell_bounds (Nat.mod_lt k (by decide : 0<128))
  have npos : 0<Grid.Q := by decide
  constructor
  · apply Nat.div_pos _ npos
    exact l.trans (Nat.le_mul_of_pos_right _ (by positivity))
  apply (scored_iff _ _).mpr
  rw [edge_split]
  have floor : (lowerCut k:ℝ)≤((Grid.cell (k%128)).1*2^(k/128):ℕ)/ (Grid.Q:ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast npos)).mpr
    exact_mod_cast Nat.div_mul_le_self ((Grid.cell (k%128)).1*2^(k/128)) Grid.Q
  apply floor.trans
  push_cast;apply (div_le_iff₀ (by exact_mod_cast npos)).mpr
  linarith only [mul_le_mul_of_nonneg_right q.1 (show (0:ℝ)≤2^(k/128) by positivity)]

theorem upperCut_bounds (k : ℕ) : 2^k≤upperCut k^128 := by
  have e : edge k≤(upperCut k:ℝ) := by
    have u := Grid.cell_bounds (Nat.mod_lt k (by decide : 0<128))
    rw [edge_split]
    apply le_trans _ (FiniteTriangle.up_real _ _ (by decide : 0<Grid.Q))
    apply (le_div_iff₀ (by norm_num [Grid.Q] : (0:ℝ)<Grid.Q)).mpr
    push_cast
    linarith only [mul_le_mul_of_nonneg_right u.2.1 (show (0:ℝ)≤2^(k/128) by positivity)]
  have p := pow_le_pow_left₀ (show 0≤edge k by unfold edge;positivity) e 128
  rw [edge,←Real.rpow_mul_natCast (by norm_num)] at p
  norm_num only [Nat.cast_ofNat] at p
  rw [show (k:ℝ)/128*128=k by ring,Real.rpow_natCast] at p
  exact_mod_cast p

theorem cell_certificate {a b upper : ℕ} (b0 : 0<b) (bb : b≤2816) :
    GroupCertificate Grid.Q upper (bucket a b) (cell a b).group 1 := by
  have h := @Bank.group_certificate a b (lowerCut a) (upperCut b) upper b0 bb
    (lowerCut_bounds a).1 (lowerCut_bounds a).2 (upperCut_bounds b)
  simpa only [Descriptor.group,cell,Bank.group] using h

private theorem cell_hard {a b upper : ℕ} (b0 : 0<b) (bb : b≤2816) :
    Certifies Grid.Q upper (bucket a b) (cell a b).group := by
  let cert := cell_certificate (upper:=upper) (a:=a) b0 bb
  refine ⟨cert.score_pos,?_,cert.primes,cert.scored,?_⟩
  · simp [cell,Descriptor.group,Bank.numbers_eq bb]
  · intro i h;simpa using cert.enclosure i h

def baseTable := Wheel.Six.seed Grid.Q (fun s=>Grid.upper ((s:ℤ)-(start+127:ℕ)))
def hardTable := hard.foldl (fun t p=>step Grid.Q top p.group t) baseTable

private theorem start_prior : prior 256=({2,3}:Finset ℕ) := by
  have e : edge (256:ℕ)=4 := by norm_num [edge,show (256:ℝ)/128=(2:ℕ) by norm_num,Real.rpow_natCast]
  unfold prior;rw [e];norm_num;decide

theorem hard_sound {n : ℕ} (lo : 2^start≤(n+1)^128) : Sound Grid.Q n top (2^20).primesBelow hardTable := by
  have prop (i : ℕ) (hi : i≤576) : Sound Grid.Q n top (prior (256+4*i))
      (((List.range i).map fun j=>cell (256+4*j) (260+4*j)).foldl
        (fun t p=>step Grid.Q top p.group t) baseTable) := by
    induction i with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero,List.range_zero,List.map_nil,List.foldl_nil,start_prior]
      exact Wheel.Six.row_seed_sound (e:=start) (by decide) lo
    | succ i ih =>
      rw [List.range_succ,List.map_append,List.foldl_append]
      simp only [List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil]
      have h := step_sound (cell_hard (a:=256+4*i) (b:=260+4*i) (by omega) (by omega))
        (ih (by omega)) (by decide) (fun p hp=>(Nat.mem_primesBelow.mp hp).2) bucket_disjoint
      rw [prior_union (by omega : 256+4*i≤260+4*i)] at h
      convert h using 2 <;> omega
  have result := prop 576 (by decide)
  have e : edge (256+4*576:ℕ)=2^20 := by
    norm_num [edge,show (256+4*576:ℝ)/128=(20:ℕ) by norm_num,Real.rpow_natCast]
  have p : prior (256+4*576)=(2^20).primesBelow := by
    unfold prior;rw [e]; norm_num
  rw [p] at result
  exact result

end
end LegendreP2.Greaves.First
