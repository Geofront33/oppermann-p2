module

public import LegendreP2.FiniteRow

@[expose] public section

namespace LegendreP2.BuchstabTwoCut
open FiniteSieve FiniteTriangle

/-- An integer credit for a large marked prime when a smaller ordinary prime is present. -/
def rebate (J Y R k : ℕ) : ℕ := if R≤k then J-Y-R-(k+1) else 0

def ordinary (J Y R k : ℕ) : ℕ := Y-k-rebate J Y R k

private theorem rebate_le {J Y R : ℕ} (h : J≤2*Y+R) (k : ℕ) : rebate J Y R k≤Y-k := by
  unfold rebate; split <;> omega

theorem ordinary_add {J Y R : ℕ} (h : J≤2*Y+R) (k : ℕ) :
    ordinary J Y R k+rebate J Y R k=Y-k := Nat.sub_add_cancel (rebate_le h k)

private theorem score_total {m J : ℕ} (sq : Squarefree m) (maximal : m^128≤2^J) :
    ∑ p∈m.primeFactors, smallScore p ≤ J := by
  have h := Finset.prod_le_prod' (s:=m.primeFactors)
    (fun p hp => Nat.log2_self_le (pow_ne_zero 128 (Nat.prime_of_mem_primeFactors hp).ne_zero))
  change (∏ p∈m.primeFactors, 2^smallScore p) ≤ ∏ p∈m.primeFactors,p^128 at h
  rw [Finset.prod_pow, Nat.prod_primeFactors_of_squarefree sq,Finset.prod_pow_eq_pow_sum] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (h.trans maximal)

private theorem ordinary_threshold {m J Y : ℕ} (sq : Squarefree m) (size : 3≤m.primeFactors.card)
    (maximal : m^128≤2^J) : 3*Y-J ≤ ∑ p∈m.primeFactors,(Y-smallScore p) := by
  have h := Finset.sum_le_sum (s:=m.primeFactors) (fun p _ => (by omega : Y≤smallScore p + (Y-smallScore p)))
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at h
  simp only [Nat.cast_id] at h
  have ht := score_total sq maximal
  have hm := Nat.mul_le_mul_right Y size
  omega

/-- The first part of the debit is paid by every rough integer. The credit
is also charged on integers all of whose factors exceed the second cutoff. -/
def debit (J Y R m : ℕ) (higher : Bool) :=
  (∑ p∈m.primeFactors, ordinary J Y R (smallScore p)) +
    if higher then ∑ p∈m.primeFactors, rebate J Y R (smallScore p) else 0

/-- Pointwise nonpositivity of the resulting weight on every squarefree
integer with three or more prime divisors. -/
theorem threshold {m J Y R : ℕ} (budget : J≤2*Y+R) (mid : R≤Y)
    (sq : Squarefree m) (size : 3≤m.primeFactors.card) (maximal : m^128≤2^J)
    (higher : Bool) (lower : higher=false → ∃ p∈m.primeFactors, smallScore p<R) :
    3*Y-J ≤ debit J Y R m higher := by
  cases higher with
  | true =>
    simp only [debit,if_true,←Finset.sum_add_distrib,ordinary_add budget]
    exact ordinary_threshold sq size maximal
  | false =>
    simp only [debit,Bool.false_eq_true,if_false,Nat.add_zero]
    by_cases existsCredit : ∃ q∈m.primeFactors,0<rebate J Y R (smallScore q)
    · obtain ⟨q,hq,hc⟩ := existsCredit
      obtain ⟨p,hp,small⟩ := lower rfl
      have big : R≤smallScore q := by by_contra! h; simp [rebate,h.not_ge] at hc
      have ne : p≠q := by intro h; subst q; omega
      have members : {p,q}⊆m.primeFactors := by
        intro t ht; rcases Finset.mem_insert.mp ht with rfl|h
        · exact hp
        · exact Finset.mem_singleton.mp h ▸ hq
      have total := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun t => ordinary J Y R (smallScore t))
        members (fun t _ _ => Nat.zero_le _)
      rw [Finset.sum_pair ne] at total
      have hp₀ : rebate J Y R (smallScore p)=0 := by simp [rebate,small.not_ge]
      rw [ordinary,ordinary,hp₀,Nat.sub_zero,rebate,if_pos big] at total
      rw [rebate,if_pos big] at hc
      omega
    · have zero (p : ℕ) (hp : p∈m.primeFactors) : rebate J Y R (smallScore p)=0 := by
        by_contra! pos; exact existsCredit ⟨p,hp,by omega⟩
      apply (ordinary_threshold (Y:=Y) sq size maximal).trans
      apply Finset.sum_le_sum
      intro p hp
      simp [ordinary,zero p hp]

end LegendreP2.BuchstabTwoCut
