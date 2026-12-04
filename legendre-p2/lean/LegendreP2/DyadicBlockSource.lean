module

public import LegendreP2.DyadicBlockChecks
public import LegendreP2.SimdVerifiedBank
public import LegendreP2.DyadicMass

@[expose] public section

namespace LegendreP2.DyadicBlockMachine
open Finset FiniteSieve
/-- The strict fourth-power cutoff also covers the integral dyadic endpoints. -/
def prefixPrimes (v : ℕ) := (Nat.primesBelow (2^v+1)).filter (fun p => p^4<2^v)
def blockPrimes (v : ℕ) := prefixPrimes v \ prefixPrimes (v-1)

theorem mem_prefix {p v : ℕ} : p∈prefixPrimes v ↔ p.Prime ∧ p^4<2^v := by
  simp only [prefixPrimes,mem_filter,Nat.mem_primesBelow]
  constructor
  · exact fun x=>⟨x.1.2,x.2⟩
  · rintro ⟨hp,h⟩
    have : p≤p^4 := Nat.le_pow (by decide)
    exact ⟨⟨by omega,hp⟩,h⟩

theorem mem_block {p v : ℕ} : p∈blockPrimes v ↔ p.Prime ∧ 2^(v-1)≤p^4 ∧ p^4<2^v := by
  rw [blockPrimes,mem_sdiff,mem_prefix,mem_prefix]
  constructor
  · rintro ⟨⟨pr,r⟩,l⟩
    exact ⟨pr,le_of_not_gt (fun e=>l ⟨pr,e⟩),r⟩
  · rintro ⟨pr,l,r⟩
    exact ⟨⟨pr,r⟩,fun h=>h.2.not_ge l⟩

theorem join_block (v : ℕ) : prefixPrimes (v-1) ∪ blockPrimes v = prefixPrimes v := by
  apply Finset.union_sdiff_of_subset
  intro p hp
  obtain ⟨h,l⟩:=mem_prefix.mp hp
  exact mem_prefix.mpr ⟨h,l.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))⟩

theorem disjoint_block (v : ℕ) : Disjoint (prefixPrimes (v-1)) (blockPrimes v) :=
  Finset.disjoint_sdiff

theorem cutoff_prefix (v : ℕ) :
    prefixPrimes v = DyadicMass.primesBelow ((2:ℝ)^((v:ℝ)/4)) := by
  ext p
  rw [mem_prefix,DyadicMass.mem_primesBelow]
  apply and_congr_right
  intro _
  have rhs : ((2:ℝ)^((v:ℝ)/4))^4=(2:ℝ)^v := by
    rw [←Real.rpow_mul_natCast (by norm_num),show (v:ℝ)/4*(4:ℕ)=v by push_cast; ring,Real.rpow_natCast]
  have eq := pow_lt_pow_iff_left₀ (Nat.cast_nonneg (α:=ℝ) p)
    (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) ((v:ℝ)/4)) (by decide : 4≠0)
  rw [rhs] at eq
  exact_mod_cast eq

def belongs (v k : ℕ) := decide (k/32+1=v)
def tally (v : ℕ) (bs : List ReciprocalBin) : ℕ×ℕ :=
  ((bs.map fun b=>if belongs v b.score then b.count else 0).sum,
   (bs.map fun b=>if belongs v b.score then b.mass else 0).sum)

private theorem add_tally (v k r : ℕ) (bs : List ReciprocalBin) :
    tally v (addReciprocal k r bs)=
      (if belongs v k then (1+(tally v bs).1,r+(tally v bs).2) else tally v bs) := by
  cases bs with
  | nil => by_cases hl : belongs v k <;> simp [addReciprocal,tally,hl]
  | cons b bs =>
    by_cases eq : b.score=k <;> by_cases hl : belongs v k <;>
      simp [addReciprocal,tally,eq,hl] <;> omega

private theorem sum_bank (v : ℕ) (xs : List (ℕ×ℕ)) :
    tally v (reciprocalBins (2^70) 1 xs)=
     ((xs.map fun pk => if 0<pk.1 ∧ belongs v pk.2 then 1 else 0).sum,
      (xs.map fun pk => if 0<pk.1 ∧ belongs v pk.2 then Elementary.up (2^70) pk.1 else 0).sum) := by
  induction xs with
  | nil => rfl
  | cons pk xs ih =>
    obtain ⟨p,k⟩:=pk
    change tally v (if 1≤p ∧ 0<p then addReciprocal k _ _ else _) = _
    by_cases h : 0<p
    · rw [if_pos ⟨h,h⟩,add_tally,ih]
      by_cases b : belongs v k <;> simp [h,b]
    · rw [if_neg (fun a=>h a.2),ih]
      simp [h]

private theorem score_before {p v : ℕ} (hp : 0<p) :
    smallScore p/32<v ↔ p^4<2^v := by
  rw [Nat.div_lt_iff_lt_mul (by decide : 0<32),smallScore,Nat.log2_lt (pow_ne_zero _ hp.ne'),
    pow_mul,show p^128=(p^4)^32 by rw [←pow_mul]]
  exact Nat.pow_lt_pow_iff_left (by decide)

theorem actual_tally {v : ℕ} (hv : 1≤v) (ht : v≤88) :
    tally v (SimdReciprocal.bins 0) =
     ((blockPrimes v).card,∑p∈blockPrimes v, Elementary.up (2^70) p) := by
  let ps := CompletePrimes.primeList CompletePrimes.limit
  have nd : ps.Nodup := (CompletePrimes.primeList_sorted _).imp fun h=>ne_of_lt h
  have bs : blockPrimes v = ps.toFinset.filter fun p=>0<p ∧ belongs v (smallScore p) := by
    ext p
    rw [mem_block,mem_filter,List.mem_toFinset,CompletePrimes.primeList_spec le_rfl]
    simp only [belongs,decide_eq_true_eq]
    constructor
    · rintro ⟨pr,lo,hi⟩
      have a := (score_before pr.pos).2 hi
      have b := not_congr (score_before (v:=v-1) pr.pos)
      have c : ¬p^4<2^(v-1) := not_lt.mpr lo
      have lt : p<CompletePrimes.limit := by
        apply (Nat.pow_lt_pow_iff_left (by decide : 4≠0)).mp
        exact hi.trans_le (Nat.pow_le_pow_right (by decide) ht)
      exact ⟨⟨lt,pr⟩,pr.pos,by have := b.mpr c; omega⟩
    · rintro ⟨⟨_,pr⟩,positive,e⟩
      exact ⟨pr,le_of_not_gt (fun hh=> by have := (score_before positive).2 hh; omega),
        (score_before positive).1 (by omega)⟩
  have c := sum_bank v (scoreList ps)
  rw [←SimdReciprocal.bins_eq SimdReciprocal.allBins_checked 0]
  change tally v (reciprocalBins (2^70) 1 (scoreList ps)) = _
  have cnt (a : Finset ℕ) : a.card = ∑ _p∈a,(1:ℕ) := by simp
  rw [c,bs,cnt,Finset.sum_filter,Finset.sum_filter,List.sum_toFinset _ nd,List.sum_toFinset _ nd]
  simp [scoreList,List.map_map,Function.comp_def]

end LegendreP2.DyadicBlockMachine
