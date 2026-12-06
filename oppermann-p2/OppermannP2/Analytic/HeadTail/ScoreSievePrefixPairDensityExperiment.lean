import OppermannP2.Analytic.ScoreSieveNarrowPrimeMass
import OppermannP2.Analytic.ScoreSieveCofactorDensity

/-! The near-upper end of a shortest-prefix row has exactly two
prime factors; this lemma prices all integer products in the dyadic cell. -/

namespace OppermannP2.ScoreSievePrefixPairDensityExperiment

open Real Finset
open LegendreP2.DyadicPrimeMass (Theta4)
open ScoreSieveCofactorDensity ScoreSieveNarrowPrimeMass
open scoped Classical

/-- A uniform relative density estimate for a short axis with two
prime factors, both restricted to one physical logarithmic window. -/
theorem density_of_two_primes (theta : Theta4) (S : Finset ℕ) (p q : ℕ → ℕ)
    {M a b : ℝ} (mp : 0 < M) (lo : 80 ≤ a) (ab : a ≤ b)
    (cell : ∀ m ∈ S, M ≤ (m:ℝ) ∧ (m:ℝ) < 2*M)
    (factors : ∀ m ∈ S, p m * q m = m ∧ (p m).Prime ∧ a ≤ log (p m:ℝ) ∧
      (q m).Prime ∧ a ≤ log (q m:ℝ) ∧ log (q m:ℝ) ≤ b) :
    (S.card:ℝ) ≤ (1.02*M/(a-log 2)) * ((b-a)/a + 2/a^3) := by
  let P := S.image q
  let Q : Finset (Finset ℕ) := P.image (fun p => {p})
  have ap : 0 < a := by linarith only [lo]
  have e14 : 14 ≤ a-log 2 := by linarith only [lo,log_two_lt_d9]
  have one (z : ℕ) (hz : z ∈ P) : z.Prime ∧ exp a ≤ (z:ℝ) ∧ (z:ℝ) ≤ exp b := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
    obtain ⟨_,_,_,prime,logLo,logHi⟩ := factors m hm
    have pp : (0:ℝ) < q m := by exact_mod_cast prime.pos
    exact ⟨prime,(le_log_iff_exp_le pp).mp logLo,(log_le_iff_le_exp pp).mp logHi⟩
  have reciprocals := prime_interval_log_mass theta lo ab P one
  have band : log (b/a) ≤ (b-a)/a := by
    have x := log_le_sub_one_of_pos (div_pos (ap.trans_le ab) ap)
    convert x using 1
    field_simp [ap.ne']
  have sumQ : (∑ C ∈ Q, ∏ z ∈ C, (z:ℝ)⁻¹) = ∑ z ∈ P, (z:ℝ)⁻¹ := by
    unfold Q
    rw [sum_image]
    · simp only [prod_singleton]
    · intro i _ j _ eq
      simpa only [singleton_inj] using eq
  have count := card_le_leading_prime_density theta S Q p (fun m => {q m}) mp e14 cell
    (fun m hm => mem_image_of_mem _ (mem_image_of_mem _ hm))
    (fun m hm => by simpa only [prod_singleton] using (factors m hm).1)
    (fun m hm => by rw [sub_add_cancel]; exact ⟨(factors m hm).2.1,(factors m hm).2.2.1⟩)
  rw [sumQ] at count
  exact count.trans (mul_le_mul_of_nonneg_left (reciprocals.trans (add_le_add band le_rfl))
    (div_nonneg (by positivity) (by linarith only [e14])))

#print axioms density_of_two_primes

end OppermannP2.ScoreSievePrefixPairDensityExperiment
