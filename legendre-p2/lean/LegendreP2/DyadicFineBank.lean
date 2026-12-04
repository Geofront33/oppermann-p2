module

public import LegendreP2.DyadicBlockCoefficients

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.Fine
open Finset FiniteSieve

def smallPrefix (v : ℕ) := (Nat.primesBelow (2^v+1)).filter (fun p => p^16<2^v)
def smallBlock (v : ℕ) := smallPrefix v \ smallPrefix (v-1)

theorem mem_smallPrefix {p v : ℕ} : p∈smallPrefix v ↔ p.Prime ∧ p^16<2^v := by
  simp only [smallPrefix,mem_filter,Nat.mem_primesBelow]
  constructor
  · exact fun x=>⟨x.1.2,x.2⟩
  · rintro ⟨hp,h⟩
    have : p≤p^16 := Nat.le_pow (by decide)
    exact ⟨⟨by omega,hp⟩,h⟩

theorem mem_smallBlock {p v : ℕ} : p∈smallBlock v ↔ p.Prime ∧ 2^(v-1)≤p^16 ∧ p^16<2^v := by
  rw [smallBlock,mem_sdiff,mem_smallPrefix,mem_smallPrefix]
  constructor
  · rintro ⟨⟨pr,r⟩,l⟩
    exact ⟨pr,le_of_not_gt (fun e=>l ⟨pr,e⟩),r⟩
  · rintro ⟨pr,l,r⟩
    exact ⟨⟨pr,r⟩,fun h=>h.2.not_ge l⟩

def fineBelongs (v k : ℕ) := decide (k/8+1=v)
def fineTally (v : ℕ) (bs : List ReciprocalBin) : ℕ×ℕ :=
  ((bs.map fun b=>if fineBelongs v b.score then b.count else 0).sum,
   (bs.map fun b=>if fineBelongs v b.score then b.mass else 0).sum)

private theorem add_tally (v k r : ℕ) (bs : List ReciprocalBin) :
    fineTally v (addReciprocal k r bs)=
      (if fineBelongs v k then (1+(fineTally v bs).1,r+(fineTally v bs).2) else fineTally v bs) := by
  cases bs with
  | nil => by_cases hl : fineBelongs v k <;> simp [addReciprocal,fineTally,hl]
  | cons b bs =>
    by_cases eq : b.score=k <;> by_cases hl : fineBelongs v k <;>
      simp [addReciprocal,fineTally,eq,hl] <;> omega

private theorem sum_bank (v : ℕ) (xs : List (ℕ×ℕ)) :
    fineTally v (reciprocalBins (2^70) 1 xs)=
     ((xs.map fun pk => if 0<pk.1 ∧ fineBelongs v pk.2 then 1 else 0).sum,
      (xs.map fun pk => if 0<pk.1 ∧ fineBelongs v pk.2 then Elementary.up (2^70) pk.1 else 0).sum) := by
  induction xs with
  | nil => rfl
  | cons pk xs ih =>
    obtain ⟨p,k⟩:=pk
    change fineTally v (if 1≤p ∧ 0<p then addReciprocal k _ _ else _) = _
    by_cases h : 0<p
    · rw [if_pos ⟨h,h⟩,add_tally,ih]
      by_cases b : fineBelongs v k <;> simp [h,b]
    · rw [if_neg (fun a=>h a.2),ih]
      simp [h]

private theorem score_before {p v : ℕ} (hp : 0<p) :
    smallScore p/8<v ↔ p^16<2^v := by
  rw [Nat.div_lt_iff_lt_mul (by decide : 0<8),smallScore,Nat.log2_lt (pow_ne_zero _ hp.ne'),
    pow_mul,show p^128=(p^16)^8 by rw [←pow_mul]]
  exact Nat.pow_lt_pow_iff_left (by decide)

theorem actual_fineTally {v : ℕ} (hv : 1≤v) (ht : v≤352) :
    fineTally v (SimdReciprocal.bins 0) =
     ((smallBlock v).card,∑p∈smallBlock v, Elementary.up (2^70) p) := by
  let ps := CompletePrimes.primeList CompletePrimes.limit
  have nd : ps.Nodup := (CompletePrimes.primeList_sorted _).imp fun h=>ne_of_lt h
  have bs : smallBlock v = ps.toFinset.filter fun p=>0<p ∧ fineBelongs v (smallScore p) := by
    ext p
    rw [mem_smallBlock,mem_filter,List.mem_toFinset,CompletePrimes.primeList_spec le_rfl]
    simp only [fineBelongs,decide_eq_true_eq]
    constructor
    · rintro ⟨pr,lo,hi⟩
      have a := (score_before pr.pos).2 hi
      have b := not_congr (score_before (v:=v-1) pr.pos)
      have c : ¬p^16<2^(v-1) := not_lt.mpr lo
      have lt : p<CompletePrimes.limit := by
        apply (Nat.pow_lt_pow_iff_left (by decide : 16≠0)).mp
        exact hi.trans_le (Nat.pow_le_pow_right (by decide) ht)
      exact ⟨⟨lt,pr⟩,pr.pos,by have := b.mpr c; omega⟩
    · rintro ⟨⟨_,pr⟩,positive,e⟩
      exact ⟨pr,le_of_not_gt (fun hh=> by have := (score_before positive).2 hh; omega),
        (score_before positive).1 (by omega)⟩
  have c := sum_bank v (scoreList ps)
  rw [←SimdReciprocal.bins_eq SimdReciprocal.allBins_checked 0]
  change fineTally v (reciprocalBins (2^70) 1 (scoreList ps)) = _
  have cnt (a : Finset ℕ) : a.card = ∑ _p∈a,(1:ℕ) := by simp
  rw [c,bs,cnt,Finset.sum_filter,Finset.sum_filter,List.sum_toFinset _ nd,List.sum_toFinset _ nd]
  simp [scoreList,List.map_map,Function.comp_def]


theorem quarter_eq (i : ℕ) : smallPrefix (4*i)=prefixPrimes i := by
  ext p;rw [mem_smallPrefix,mem_prefix]
  apply and_congr_right;intro _
  rw [Nat.mul_comm 4 i,pow_mul,show p^16=(p^4)^4 by rw [←pow_mul]]
  exact Nat.pow_lt_pow_iff_left (by decide)

def smallMass (v : ℕ) := Elementary.up (S*(fineTally v (SimdReciprocal.bins 0)).2) (2^70)
def smallSize (v : ℕ) := (fineTally v (SimdReciprocal.bins 0)).1

theorem small_sound {v : ℕ} (lower : 1≤v) (top : v≤352) (fits : smallMass v<S) :
    (explicitCoeff (smallMass v) (some (smallSize v))).Sound (smallBlock v) := by
  apply explicitCoeff_sound (fun p hp=>(mem_smallBlock.mp hp).1) _ _ fits
  · intro c ec; obtain rfl:=Option.some.inj ec
    rw [smallSize,actual_fineTally lower top]
  · rw [smallMass,actual_fineTally lower top]
    apply le_trans _ (coeff_up _ _ (by positivity))
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sum]
    have one (p : ℕ) (hp : p∈smallBlock v) : (2:ℝ)^70*(p:ℝ)⁻¹≤Elementary.up (2^70) p := by
      have q:=coeff_up (2^70) p (mem_smallBlock.mp hp).1.pos
      simpa only [Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv] using q
    have total:=sum_le_sum one
    rw [←mul_sum] at total
    calc
      _ = (S:ℝ)*((2:ℝ)^70*(∑p∈smallBlock v,(p:ℝ)⁻¹))/(2:ℝ)^70 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left total (Nat.cast_nonneg S)) (by positivity)

end LegendreP2.DyadicBlockMachine.Fine
