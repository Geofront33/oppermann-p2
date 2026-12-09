import WeightedFrequencyCollision
import OppermannP2.Analytic.ScoreSieveCofactorPrimeCount

/-! Equal frequencies with prime short moduli have only the identical
denominator and integer frequency cases. This controls the diagonal
through reciprocal moments without changing the other Fourier terms. -/

namespace OppermannP2.PrimeFrequencyCollision

open Finset Real
open private matching_pairs_cast from OppermannP2.Analytic.HeadTail.PrefixFrequencyDiagonal

theorem different_primes_match {a d k l : ℕ} (pa : a.Prime) (pd : d.Prime) (different : a ≠ d) :
    k*d=l*a ↔ ∃ t, k=a*t ∧ l=d*t := by
  constructor
  · intro equal
    have coprime := (Nat.coprime_primes pa pd).mpr different
    have divides : a ∣ k*d := ⟨l,by simpa only [Nat.mul_comm a l] using equal⟩
    obtain ⟨t,ht⟩ := coprime.dvd_of_dvd_mul_right divides
    refine ⟨t,ht,Nat.mul_right_cancel pa.pos ?_⟩
    rw [←equal,ht]
    ring
  · rintro ⟨t,rfl,rfl⟩
    ring

private def count (F : Finset ℕ) (ab : ℕ×ℕ) : ℕ :=
  ((F ×ˢ F).filter (fun kl => kl.1*ab.2=kl.2*ab.1)).card

private theorem same_denominator (F : Finset ℕ) {d : ℕ} (dp : 0 < d) : count F (d,d) ≤ F.card := by
  change ((F ×ˢ F).filter (fun kl : ℕ×ℕ => kl.1*d=kl.2*d)).card ≤ F.card
  exact card_le_card_of_injOn
    (s := (F ×ˢ F).filter (fun kl => kl.1*d=kl.2*d)) (t := F) Prod.fst
    (fun kl hk => (mem_product.mp (mem_filter.mp hk).1).1)
    (fun kl hk xy hx equal => by
      have first := Nat.mul_right_cancel dp (mem_filter.mp hk).2
      have second := Nat.mul_right_cancel dp (mem_filter.mp hx).2
      exact Prod.ext equal (first.symm.trans (equal.trans second)))

theorem weighted_matches_prime (S F : Finset ℕ) {N K : ℕ} (np : 0 < N)
    (short : ∀ d ∈ S, d.Prime ∧ N ≤ d)
    (positive : ∀ k ∈ F, 0 < k) (bounded : ∀ k ∈ F, k < 2*K) (card : F.card ≤ K)
    {rho : ℝ} (rho0 : 0 ≤ rho) (density : (S.card:ℝ) ≤ rho*N) :
    (∑ q ∈ S ×ˢ F,∑ v ∈ S ×ˢ F,
        if q.2*v.1=v.2*q.1 then (1:ℝ)/((q.1:ℝ)*v.1) else 0) ≤
      (K:ℝ)/(4*N)*(4*rho+8*rho^2) := by
  classical
  have nr : (0:ℝ) < N := by exact_mod_cast np
  let charge (ab : ℕ×ℕ) := (count F ab:ℝ)/((ab.1:ℝ)*ab.2)
  have pair_sum (a d : ℕ) : (∑ k ∈ F,∑ l ∈ F,
      if k*d=l*a then (1:ℝ)/((a:ℝ)*d) else 0)=charge (a,d) := by
    rw [←sum_product F F (fun kl => if kl.1*d=kl.2*a then (1:ℝ)/((a:ℝ)*d) else 0)]
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    unfold charge count
    ring
  have rearrange : (∑ q ∈ S ×ˢ F,∑ v ∈ S ×ˢ F,
        if q.2*v.1=v.2*q.1 then (1:ℝ)/((q.1:ℝ)*v.1) else 0) =
          ∑ ab ∈ S ×ˢ S,charge ab := by
    simp only [sum_product]
    apply sum_congr rfl
    intro a ha
    rw [sum_comm]
    exact sum_congr rfl fun d _ => pair_sum a d
  have part := sum_filter_add_sum_filter_not (S ×ˢ S) (fun ab : ℕ×ℕ => ab.1=ab.2) charge
  rw [←S.diag_eq_filter] at part
  have diag : (∑ ab ∈ S.diag,charge ab) ≤ (K:ℝ)*rho/N := by
    rw [Finset.diag,sum_map]
    change (∑ d ∈ S,charge (d,d)) ≤ _
    have each (d : ℕ) (hd : d ∈ S) : charge (d,d) ≤ (K:ℝ)/((N:ℝ)^2) := by
      obtain ⟨prime,low⟩ := short d hd
      have cast : (N:ℝ) ≤ d := by exact_mod_cast low
      have coins : (count F (d,d):ℝ) ≤ K := by exact_mod_cast (same_denominator F prime.pos).trans card
      unfold charge
      rw [←pow_two]
      exact (div_le_div_of_nonneg_right coins (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos nr) (pow_le_pow_left₀ nr.le cast 2))
    calc
      _ ≤ ∑ _d ∈ S, (K:ℝ)/((N:ℝ)^2) := sum_le_sum each
      _ = (S.card:ℝ)*((K:ℝ)/((N:ℝ)^2)) := by simp
      _ ≤ (rho*N)*((K:ℝ)/((N:ℝ)^2)) := mul_le_mul_of_nonneg_right density (by positivity)
      _ = _ := by field_simp <;> ring
  have off : (∑ ab ∈ (S ×ˢ S).filter (fun ab : ℕ×ℕ => ¬ab.1=ab.2),charge ab) ≤
      (2*(K:ℝ)/N)*rho^2 := by
    let term := (2*(K:ℝ)/N)/((N:ℝ)^2)
    have each (ab : ℕ×ℕ) (hab : ab∈(S ×ˢ S).filter (fun ab : ℕ×ℕ => ¬ab.1=ab.2)) :
        charge ab ≤ term := by
      obtain ⟨both,different⟩ := mem_filter.mp hab
      obtain ⟨pa,al⟩ := short _ (mem_product.mp both).1
      obtain ⟨pd,dl⟩ := short _ (mem_product.mp both).2
      have aa : (N:ℝ) ≤ ab.1 := by exact_mod_cast al
      have dd : (N:ℝ) ≤ ab.2 := by exact_mod_cast dl
      have gcd : ab.1.gcd ab.2=1 := (Nat.coprime_primes pa pd).mpr different
      have pairs := matching_pairs_cast (a:=ab.1) (b:=ab.2) (T:=2*K) F pa.pos
        positive (fun k hk => (bounded k hk).le)
      simp only [gcd,Nat.cast_one,mul_one,Nat.cast_mul,Nat.cast_ofNat] at pairs
      have price : (count F ab:ℝ) ≤ 2*(K:ℝ)/N :=
        pairs.trans (div_le_div_of_nonneg_left (by positivity) nr aa)
      have denominator : (N:ℝ)^2 ≤ (ab.1:ℝ)*ab.2 := by rw [pow_two]; gcongr
      unfold charge term
      exact (div_le_div_of_nonneg_right price (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos nr) denominator)
    calc
      _ ≤ ∑ ab ∈ (S ×ˢ S).filter (fun ab : ℕ×ℕ => ¬ab.1=ab.2),term := sum_le_sum each
      _ ≤ ∑ _ab ∈ S ×ˢ S,term :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by unfold term; positivity)
      _ = (S.card:ℝ)^2*term := by simp [card_product,pow_two]
      _ ≤ (rho*N)^2*term :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) density 2) (by unfold term; positivity)
      _ = _ := by unfold term; field_simp <;> ring
  rw [rearrange,←part]
  exact (add_le_add diag off).trans_eq (by ring)

theorem dyadic_prime_density {S : Finset ℕ} {j : ℕ} {h : ℝ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 1077 ≤ h) (length : 0.04*h ≤ j)
    (short : ∀ d ∈ S, d.Prime ∧ 2^j ≤ d ∧ d < 2*2^j) :
    (S.card:ℝ) ≤ 0.0342*((2^j:ℕ):ℝ) := by
  let N : ℝ := ((2^j:ℕ):ℝ)
  have np : 0 < N := by unfold N; positivity
  have logN : log N = (j:ℝ)*log 2 := by unfold N; push_cast; rw [log_pow]
  have lo : 29.86 ≤ log N := by
    rw [logN]
    have bound : (0.04:ℝ)*1077 ≤ (j:ℝ) :=
      (mul_le_mul_of_nonneg_left height (by norm_num)).trans length
    have product := mul_le_mul_of_nonneg_right bound (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    linarith only [product,Real.log_two_gt_d9]
  have old := ScoreSieveCofactorPrimeCount.dyadic_prime_count theta np
    (show 14 ≤ log N by linarith only [lo]) S (fun d hd => by
      obtain ⟨prime,low,high⟩ := short d hd
      exact ⟨prime,by unfold N; exact_mod_cast low,by unfold N; exact_mod_cast high.le⟩)
  refine old.trans ?_
  apply (div_le_iff₀ (show 0 < log N by linarith only [lo])).mpr
  nlinarith only [mul_le_mul_of_nonneg_left lo np.le]

#print axioms different_primes_match
#print axioms weighted_matches_prime
#print axioms dyadic_prime_density

end OppermannP2.PrimeFrequencyCollision
