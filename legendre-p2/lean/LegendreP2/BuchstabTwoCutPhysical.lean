module

public import LegendreP2.BuchstabTwoCut

@[expose] public section

namespace LegendreP2.BuchstabTwoCut
open FiniteSieve FiniteTriangle Cutpoints
noncomputable section

def factorMarks (n z : ℕ) (f : ℕ → ℕ) : ℝ :=
  ∑ m ∈ Richert.rough n z, g n m * (∑ p ∈ m.primeFactors, f (smallScore p) : ℕ)

def paid (n : ℕ) : ℝ :=
  (factorMarks n (2^17) (ordinary 21936 10912 2432) +
   factorMarks n (2^19) (rebate 21936 10912 2432)) / 10912

private theorem guarded_marks (n : ℕ) :
    (∑ m ∈ Richert.rough n (2^17:ℕ), g n m *
      (debit 21936 10912 2432 m (decide (m∈Richert.rough n (2^19:ℕ))) : ℝ)) =
      paid n * 10912 := by
  classical
  let s := Richert.rough n (2^17:ℕ)
  let t := Richert.rough n (2^19:ℕ)
  have sub : t ⊆ s := by
    intro m hm
    obtain ⟨interval,hr⟩ := Finset.mem_filter.mp hm
    apply Finset.mem_filter.mpr ⟨interval,?_⟩
    exact fun p hp => le_trans (by norm_num : ((2^17:ℕ):ℝ)≤((2^19:ℕ):ℝ)) (hr p hp)
  have hst : s.filter (·∈t) = t := by
    ext m; simp only [Finset.mem_filter]; exact ⟨And.right,fun h=>⟨sub h,h⟩⟩
  let a (m : ℕ) := ∑ p∈m.primeFactors, ordinary 21936 10912 2432 (smallScore p)
  let b (m : ℕ) := ∑ p∈m.primeFactors, rebate 21936 10912 2432 (smallScore p)
  calc
    _ = ∑ m∈s, (g n m * (a m:ℝ) + if m∈t then g n m*(b m:ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro m hm
      change g n m * ((a m + if decide (m∈t) then b m else 0 : ℕ):ℝ) = _
      by_cases ht : m∈t <;> simp [ht,mul_add]
    _ = (∑ m∈s,g n m*(a m:ℝ)) + ∑ m∈t,g n m*(b m:ℝ) := by
      rw [Finset.sum_add_distrib,←Finset.sum_filter,hst]
    _ = _ := by unfold paid factorMarks; dsimp [s,t,a,b]; ring

set_option exponentiation.threshold 24000 in
private theorem small_of_not_rough {n m : ℕ} (hm : m∈Richert.rough n (2^17:ℕ))
    (ht : m∉Richert.rough n (2^19:ℕ)) : ∃ p∈m.primeFactors, smallScore p<2432 := by
  have hI := (Finset.mem_filter.mp hm).1
  by_contra! h
  apply ht
  apply Finset.mem_filter.mpr ⟨hI,?_⟩
  intro p hp
  apply Nat.cast_le.mpr
  by_contra! small
  have pos := pow_ne_zero 128 (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hc := Nat.pow_lt_pow_left small (by decide : 128≠0)
  rw [←pow_mul] at hc
  exact (h p hp).not_gt ((Nat.log2_lt pos).mpr hc)

private theorem weight_bounds (n m : ℕ) : 0≤g n m ∧ g n m≤2 := by
  rw [g_eq_manuscript]
  have h : 0≤2*|(m:ℝ)-center n|/H n := by unfold H; positivity
  constructor
  · positivity
  · have := max_le (by norm_num : (0:ℝ)≤1) (show 1-2*|(m:ℝ)-center n|/H n≤1 by linarith)
    linarith

set_option maxRecDepth 8000 in
theorem inSquare_of_paid {n : ℕ} (hn : 1≤n) (hi : (n+1)^128≤2^10968)
    (margin : 2*(2*(n:ℝ)/(((2^17:ℕ):ℝ)-1)+2*((n^2+2*n:ℕ):ℝ)^(1/3:ℝ)) <
      (10800/10912:ℝ)*(∑ m ∈ Richert.rough n (2^17:ℕ), g n m) - paid n) : InSquare n := by
  classical
  let S := Richert.rough n (2^17:ℕ)
  let bad := S.filter (fun m => ¬Squarefree m)
  have inI {m : ℕ} (hm : m∈S) := Finset.mem_Ioo.mp (Finset.mem_filter.mp hm).1
  have count := SquareLoss.rough_nonsquarefree_card (by norm_num : (1:ℝ)<((2^17:ℕ):ℝ)) bad
    (fun m h => inI (Finset.mem_filter.mp h).1) (by
      intro m hm p hp hd
      have hmem := (Finset.mem_filter.mp hm).1
      exact (Finset.mem_filter.mp hmem).2 p (hp.mem_primeFactors hd (by have := (inI hmem).1; omega)))
    (fun _ h => (Finset.mem_filter.mp h).2)
  by_contra absent
  let d (m : ℕ) := debit 21936 10912 2432 m (decide (m∈Richert.rough n (2^19:ℕ)))
  have pointwise (m : ℕ) (hm : m∈S) :
      (10800/10912:ℝ)*g n m - g n m*(d m:ℝ)/10912 ≤ if ¬Squarefree m then 2 else 0 := by
    obtain ⟨left,right⟩ := inI hm
    have gt : 1<m := lt_of_le_of_lt (Nat.pow_pos (by omega : 0<n) : 0<n^2) left
    by_cases hs : Squarefree m
    · rw [if_neg (not_not.mpr hs)]
      have len : 3≤m.primeFactorsList.length := by
        by_contra! neg
        apply absent
        refine ⟨m,left,right,(p2_iff_length (by omega)).2 ⟨?_,by omega⟩⟩
        by_contra! hempty
        have eq : m.primeFactorsList=[] := List.length_eq_zero_iff.mp (by omega)
        have hprod := Nat.prod_primeFactorsList (show m≠0 by omega)
        simp [eq] at hprod; omega
      have size : 3≤m.primeFactors.card := by
        change _≤m.primeFactorsList.toFinset.card
        rwa [List.toFinset_card_of_nodup hs.nodup_primeFactorsList]
      have maxM : m^128≤2^21936 := calc
        _ ≤ ((n+1)^2)^128 := Nat.pow_le_pow_left right.le _
        _ = ((n+1)^128)^2 := by rw [←pow_mul,←pow_mul]
        _ ≤ (2^10968)^2 := Nat.pow_le_pow_left hi _
        _ = _ := by rw [←pow_mul]
      have h₀ : 10800≤d m := threshold (J:=21936) (Y:=10912) (R:=2432) (by decide) (by decide) hs size maxM _ (by
        intro lt; exact small_of_not_rough hm (by simpa using lt))
      have h : (10800:ℝ)≤d m := by exact_mod_cast h₀
      linarith only [mul_le_mul_of_nonneg_left h (weight_bounds n m).1]
    · rw [if_pos hs]
      have hn₀ : (0:ℝ)≤d m := Nat.cast_nonneg _
      obtain ⟨wg,wt⟩ := weight_bounds n m
      linarith only [mul_nonneg wg hn₀,wt]
  have total := Finset.sum_le_sum pointwise
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_div,←Finset.sum_filter] at total
  have badsum : (∑ _m∈bad,(2:ℝ)) = 2*(bad.card:ℝ) := by simp [mul_comm]
  change _ - (∑ m∈Richert.rough n (2^17:ℕ), g n m *
    (debit 21936 10912 2432 m (decide (m∈Richert.rough n (2^19:ℕ))) : ℝ))/10912 ≤
      ∑ _m∈bad,(2:ℝ) at total
  rw [badsum,guarded_marks] at total
  dsimp only [S] at total
  linarith only [count,total,margin]

theorem score_lt_edge {p k : ℕ} (hp : p.Prime) : smallScore p<k ↔ (p:ℝ)<edge k := by
  have eq : (edge k)^128=(2:ℝ)^k := by rw [edge,←Real.rpow_mul_natCast (by norm_num)]; norm_num
  rw [smallScore,Nat.log2_lt (pow_ne_zero _ hp.ne_zero)]
  have epos : 0≤edge k := by unfold edge; positivity
  rw [←pow_lt_pow_iff_left₀ (Nat.cast_nonneg p) epos (by decide : 128≠0),eq]
  exact_mod_cast Iff.rfl

/-- Fubini for any integer charge supported below the chosen score. -/
theorem factorMarks_eq {n z low Y : ℕ} (cut : low≤z) (f : ℕ→ℕ) (hf : ∀ k, Y≤k→f k=0) :
    factorMarks n z f = ∑ p∈(Nat.primesBelow ⌈edge Y⌉₊).filter (low≤·),
      (f (smallScore p):ℝ)*roughMultiples n z p := by
  classical
  simp only [roughMultiples,Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold factorMarks
  apply Finset.sum_congr rfl
  intro m hm
  have hmI := Finset.mem_filter.mp hm
  have nz : m≠0 := Nat.ne_zero_of_lt (Finset.mem_Ioo.mp hmI.1).1
  have rough : ∀ p∈m.primeFactors, (z:ℝ)≤p := hmI.2
  rw [Nat.cast_sum,Finset.mul_sum]
  let support := (Nat.primesBelow ⌈edge Y⌉₊).filter (low≤·)
  have restr : (m.primeFactors.filter fun p : ℕ => (p:ℝ)<edge Y) = support.filter (·∣m) := by
    ext p
    simp only [Finset.mem_filter,support,Nat.mem_primesBelow,Nat.lt_ceil,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨pp,hd,_⟩,lt⟩
      exact ⟨⟨⟨lt,pp⟩,cut.trans (Nat.cast_le.mp (rough p (Nat.mem_primeFactors.mpr ⟨pp,hd,nz⟩)))⟩,hd⟩
    · rintro ⟨⟨⟨lt,pp⟩,_⟩,hd⟩; exact ⟨⟨pp,hd,nz⟩,lt⟩
  calc
    _ = ∑ p ∈ m.primeFactors.filter (fun p : ℕ => (p:ℝ)<edge Y), g n m*(f (smallScore p):ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      split_ifs with lt
      · rfl
      · have high := mt (score_lt_edge (Nat.prime_of_mem_primeFactors hp)).mp lt
        simp [hf _ (le_of_not_gt high)]
    _ = _ := by
      rw [restr,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _; by_cases h : p∣m <;> simp [h,mul_comm]
end
end LegendreP2.BuchstabTwoCut
