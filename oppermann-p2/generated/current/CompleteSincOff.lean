import CompleteSincCauchy
import CompleteSincMoments
import SincFrequencyMoments

/-! Sum the actual two-cutoff correlations in frequency order so that
the inverse determinant is averaged on the physical short axis. -/

namespace OppermannP2.CompleteSincCorrelation

open Finset Real
open CompleteSincMoments (determinant momentZero momentHalf non_equal_sum)
open SincFourthDiagonal (sameFrequency)

noncomputable section

private theorem interchange (S : Finset ℕ) (F : Finset ℤ) (h : ℤ → ℤ → ℕ → ℕ → ℝ) :
    (∑ d ∈ S, ∑ k ∈ F, ∑ e ∈ S, ∑ l ∈ F, h k l d e) =
      ∑ k ∈ F, ∑ l ∈ F, ∑ d ∈ S, ∑ e ∈ S, h k l d e := by
  rw [sum_comm (s:=S) (t:=F)]
  apply sum_congr rfl
  intro k _
  have inside (d : ℕ) : (∑ e ∈ S, ∑ l ∈ F, h k l d e) = ∑ l ∈ F, ∑ e ∈ S, h k l d e := sum_comm
  simp_rw [inside]
  exact sum_comm

theorem off_covariance_bound {P T : ℕ} {t r X K rho : ℝ} (S : Finset ℕ) (F : Finset ℤ)
    (stop : TaggedFrequency → ℕ) (pp : 0 < P) (tp : 0 < T) (xp : 0 < X) (rho0 : 0 ≤ rho)
    (rp : 0 < r) (rx : r ≤ X) (K0 : 0 ≤ K) (tl : X/4 ≤ t) (tu : t ≤ X/2)
    (hcap : 2*r*K*((2*T:ℕ):ℝ) ≤ X/8)
    (short : ∀ d ∈ S, 2*T ≤ d ∧ d < 4*T ∧ Odd d)
    (freq : ∀ k ∈ F, k ≠ 0 ∧ |(k:ℝ)| ≤ K)
    (harmonic : (∑ d ∈ S, 1/(d:ℝ)) ≤ rho) :
    let U := cutoff P (2*T) r
    let M : ℝ := 2*(P:ℝ)
    let N : ℝ := 2*(T:ℝ)
    offCovariance P t r S F stop ≤
      64*sqrt (X/(M*N))*rho^2*(4*U)*(6*(U*sqrt U)) +
        4*DeterminantCorrelation.inverseCost (2*P) (2*T) X*rho*(4*U)^2/sqrt N := by
  intro U M N
  let g := envelope U
  let corr (k l : ℤ) (d e : ℕ) := ‖pairPhase P t r stop (d,k) (e,l)‖
  have np : 0 < 2*T := by omega
  have Upos : 0 < U := by unfold U cutoff; positivity
  have g0 (k : ℤ) (_ : k ∈ F) : 0 ≤ g k := by unfold g envelope; positivity
  have sums := non_equal_sum S F (M:=2*P) (P:=T) tp xp.le rho0 short
    (fun k hk => (freq k hk).1) harmonic g g0 corr (fun k hk l hl d hd e he det => by
      unfold corr pairPhase
      have lu (d : ℕ) (hd : d ∈ S) : (d:ℝ) ≤ 2*((2*T:ℕ):ℝ) := by
        exact_mod_cast (show d ≤ 2*(2*T) by have := (short d hd).2.1; omega)
      have phase := cell_correlation (d₁:=(d:ℤ)) (d₂:=(e:ℤ))
        (T:=min (2*P) (min (stop (d,k)) (stop (e,l)))) pp le_rfl (min_le_left _ _) np xp rp rx K0 tl tu
        (freq k hk).2 (freq l hl).2 (freq k hk).1 (freq l hl).1
        (by exact_mod_cast (short d hd).1) (by exact_mod_cast (short e he).1)
        (by simpa only [Int.cast_natCast] using lu d hd) (by simpa only [Int.cast_natCast] using lu e he)
        hcap (by simpa only [determinant] using det)
      simpa only [g,U,Int.cast_natCast,determinant,Nat.cast_mul,Nat.cast_ofNat] using phase)
  have expand : offCovariance P t r S F stop =
      ∑ k ∈ F, ∑ l ∈ F, ∑ d ∈ S, ∑ e ∈ S,
        if determinant k l d e ≠ 0 then corr k l d e/((d:ℝ)*e) else 0 := by
    unfold offCovariance
    simp_rw [sum_filter]
    simp only [sum_product,equal,sameFrequency,determinant,sub_ne_zero,corr]
    exact interchange S F _
  rw [expand]
  have hz : momentZero F g ≤ 4*U := by
    simpa only [momentZero,g,envelope,SincFrequencyMoments.weight] using
      SincFrequencyMoments.signed_zero_moment F Upos (fun k hk => (freq k hk).1)
  have hh : momentHalf F g ≤ 6*(U*sqrt U) := by
    have abs_cast (k : ℤ) : (k.natAbs:ℝ) = |(k:ℝ)| := by
      rw [←Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs]
    simpa only [momentHalf,g,envelope,SincFrequencyMoments.weight,abs_cast] using
      SincFrequencyMoments.signed_half_moment F Upos (fun k hk => (freq k hk).1)
  have z0 : 0 ≤ momentZero F g := sum_nonneg g0
  have hh0 : 0 ≤ momentHalf F g := sum_nonneg (fun k hk => mul_nonneg (g0 k hk) (sqrt_nonneg _))
  have inv0 : 0 ≤ DeterminantCorrelation.inverseCost (2*P) (2*T) X := by
    unfold DeterminantCorrelation.inverseCost
    positivity
  have charge := add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul hz hh hh0 (by positivity))
      (by positivity : 0 ≤ 64*sqrt (X/(M*N))*rho^2))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z0 hz 2)
      (by positivity : 0 ≤ 4*DeterminantCorrelation.inverseCost (2*P) (2*T) X*rho)) (sqrt_nonneg N))
  calc
    _ ≤ 64*sqrt (X/(M*N))*rho^2*momentZero F g*momentHalf F g+
        4*DeterminantCorrelation.inverseCost (2*P) (2*T) X*rho*(momentZero F g)^2/sqrt N := by
      simpa only [M,N,Nat.cast_mul,Nat.cast_ofNat] using sums
    _ ≤ _ := by simpa only [mul_assoc] using charge

#print axioms off_covariance_bound

end
end OppermannP2.CompleteSincCorrelation
