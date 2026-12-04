module

public import LegendreP2.BuchstabTwoCut

@[expose] public section

namespace LegendreP2.BuchstabTwoCut
open FiniteSieve

/-- A cutoff is passed exactly when every prime factor lies beyond this score. -/
def passes (m r : ℕ) : Bool := decide (∀ p∈m.primeFactors,r≤smallScore p)

theorem passes_iff {m r : ℕ} : passes m r=true ↔ ∀ p∈m.primeFactors,r≤smallScore p := by
  simp [passes]

theorem rebate_antitone {J Y r R : ℕ} (h : r≤R) (k : ℕ) : rebate J Y R k ≤ rebate J Y r k := by
  unfold rebate; split_ifs <;> omega

/-- Each successive sieve bears the remaining part of the charge. -/
def stages (J Y m : ℕ) (w : ℕ → ℕ) : List ℕ → ℕ
  | [] => ∑ p∈m.primeFactors,w (smallScore p)
  | r::rs => (∑ p∈m.primeFactors,(w (smallScore p)-rebate J Y r (smallScore p))) +
      if passes m r then stages J Y m (rebate J Y r) rs else 0

def firstMissing (m : ℕ) : List ℕ → Option ℕ
  | [] => none
  | r::rs => if passes m r then firstMissing m rs else some r

private theorem missing_mem {m r : ℕ} {rs : List ℕ} (h : firstMissing m rs=some r) :
    r∈rs ∧ ∃ p∈m.primeFactors,smallScore p<r := by
  induction rs with
  | nil => simp [firstMissing] at h
  | cons a rs ih =>
    rw [firstMissing] at h
    split at h
    · obtain ⟨mem,p⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ mem,p⟩
    · obtain rfl := Option.some.inj h
      refine ⟨List.mem_cons_self,?_⟩
      by_contra! big
      exact ‹¬_› (passes_iff.mpr big)

private def omitted (J Y m : ℕ) : Option ℕ → ℕ
  | none => 0
  | some r => ∑ p∈m.primeFactors,rebate J Y r (smallScore p)

private theorem sum_sub_restore {m : ℕ} (w b : ℕ→ℕ) (hb : ∀ k,b k≤w k) :
    (∑ p∈m.primeFactors,(w (smallScore p)-b (smallScore p))) +
      (∑ p∈m.primeFactors,b (smallScore p)) = ∑ p∈m.primeFactors,w (smallScore p) := by
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  exact fun p _=>Nat.sub_add_cancel (hb _)

private theorem stages_balance (J Y m : ℕ) (w : ℕ→ℕ) (rs : List ℕ)
    (sorted : rs.Pairwise (·≤·)) (within : ∀ r∈rs,∀ k,rebate J Y r k≤w k) :
    stages J Y m w rs + omitted J Y m (firstMissing m rs) = ∑ p∈m.primeFactors,w (smallScore p) := by
  induction rs generalizing w with
  | nil => simp [stages,firstMissing,omitted]
  | cons r rs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    have bound := sum_sub_restore (m:=m) w (rebate J Y r) (within r List.mem_cons_self)
    by_cases ok : passes m r=true
    · simp only [stages,firstMissing,ok,if_true,add_assoc]
      rw [ih _ tail (fun s hs=>rebate_antitone (head s hs))]
      exact bound
    · simpa [stages,firstMissing,ok,omitted] using bound

/-- Pointwise validity for every ordered schedule of (possibly non-dyadic)
cutoffs. Any spacing, including a final coarse bin, is allowed. -/
theorem stages_threshold {m J Y : ℕ} (rs : List ℕ) (sorted : rs.Pairwise (·≤·))
    (bounds : ∀ r∈rs,J≤2*Y+r ∧ r≤Y)
    (sq : Squarefree m) (size : 3≤m.primeFactors.card) (maximal : m^128≤2^J) :
    3*Y-J≤ stages J Y m (fun k=>Y-k) rs := by
  have budget (r : ℕ) (hr : r∈rs) (k : ℕ) : rebate J Y r k≤Y-k := by
    have := ordinary_add (bounds r hr).1 k
    omega
  have total := stages_balance J Y m (fun k=>Y-k) rs sorted budget
  cases h : firstMissing m rs with
  | none =>
    rw [h] at total
    simp only [omitted,Nat.add_zero] at total
    rw [total]
    have t := Finset.prod_le_prod' (s:=m.primeFactors)
      (fun p hp=>Nat.log2_self_le (pow_ne_zero 128 (Nat.prime_of_mem_primeFactors hp).ne_zero))
    change (∏ p∈m.primeFactors,2^smallScore p)≤∏p∈m.primeFactors,p^128 at t
    rw [Finset.prod_pow,Nat.prod_primeFactors_of_squarefree sq,Finset.prod_pow_eq_pow_sum] at t
    have mj := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (t.trans maximal)
    have v := Finset.sum_le_sum (s:=m.primeFactors) (fun p _ => (by omega : Y≤smallScore p + (Y-smallScore p)))
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at v
    have := Nat.mul_le_mul_right Y size
    omega
  | some r =>
    obtain ⟨mem,poor⟩ := missing_mem h
    obtain ⟨bound,rmax⟩ := bounds r mem
    have cert := threshold bound rmax sq size maximal false (fun _=>poor)
    simp only [debit,Bool.false_eq_true,if_false,Nat.add_zero] at cert
    rw [h] at total
    change stages J Y m (fun k=>Y-k) rs + (∑ p∈m.primeFactors,rebate J Y r (smallScore p)) = _ at total
    have raw := sum_sub_restore (m:=m) (fun k=>Y-k) (rebate J Y r) (budget r mem)
    change (∑ p∈m.primeFactors,ordinary J Y r (smallScore p)) + _ = _ at raw
    omega

end LegendreP2.BuchstabTwoCut
