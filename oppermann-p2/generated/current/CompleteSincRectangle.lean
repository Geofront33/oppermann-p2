import CompleteSincOff
import CompleteSincWindow

/-! One physical box theorem for a single odd tent rectangle. The diagonal,
the two non-equal-frequency costs, and the absolute tail share the exact
same truncated signed sum. -/

namespace OppermannP2.CompleteSincCorrelation

open Finset Real
open SincFourthGcdBudget (gcdMoment gcd_moment_physical)

noncomputable section

def diagonalSquare (P N : ℕ) (r Q : ℝ) : ℝ :=
  (2*(P:ℝ))^2/r*min (2.8*Q^3) (0.55+0.061*min (log N) (max 0 (log Q)))

def offSquare (P T : ℕ) (X r rho : ℝ) : ℝ :=
  let U := cutoff P (2*T) r
  let M : ℝ := 2*(P:ℝ)
  let N : ℝ := 2*(T:ℝ)
  64*sqrt (X/(M*N))*rho^2*(4*U)*(6*(U*sqrt U)) +
    4*DeterminantCorrelation.inverseCost (2*P) (2*T) X*rho*(4*U)^2/sqrt N

def tailPrice (I S : Finset ℕ) (r K : ℝ) : ℝ :=
  4*(∑ j ∈ I, oddCoordinate j)*(∑ d ∈ S, (d:ℝ))/(π^2*r^2*K)

theorem floor_cutoff_bounds {X r N : ℝ} (rp : 0 < r) (np : 0 < N)
    (space : 2 ≤ X/(16*r*N)) :
    let K := ⌊X/(16*r*N)⌋₊
    0 < K ∧ X/(32*r*N) ≤ (K:ℝ) ∧ 2*r*(K:ℝ)*N ≤ X/8 := by
  intro K
  let x := X/(16*r*N)
  have low : 2 ≤ x := space
  have x0 : 0 ≤ x := by linarith only [low]
  have floorHigh : (K:ℝ) ≤ x := Nat.floor_le x0
  have floorLow : x < (K:ℝ)+1 := Nat.lt_floor_add_one _
  have Kpos : 0 < K := by
    by_contra! nonpos
    have zero := Nat.eq_zero_of_le_zero nonpos
    norm_num [zero] at floorLow
    linarith only [floorLow,low]
  have round : x/2 ≤ (K:ℝ) := by linarith only [low,floorLow]
  refine ⟨Kpos,?_,?_⟩
  · convert round using 1
    unfold x
    ring
  · have bound := mul_le_mul_of_nonneg_right floorHigh (by positivity : 0 ≤ 16*r*N)
    unfold x at bound
    rw [div_mul_cancel₀ _ (by positivity : 16*r*N ≠ 0)] at bound
    nlinarith only [bound]

theorem rectangle_bound_of_moment {width A K P T : ℕ} {X L C E rho : ℝ}
    (I S : Finset ℕ) (a b : ℕ → ℂ) (stop : ℕ → ℕ)
    (wide : 2 ≤ width) (kp : 0 < K) (pp : 0 < P) (tp : 0 < T) (xp : 0 < X) (rho0 : 0 ≤ rho)
    (lp : 0 < L) (C0 : 0 ≤ C) (moment : gcdMoment S L ≤ C)
    (long : I ⊆ Ico P (2*P)) (short : ∀ d ∈ S, 2*T ≤ d ∧ d < 4*T ∧ Odd d)
    (fits : ∀ j ∈ I, ∀ d ∈ S, (2*j+1)*d ≤ A)
    (energy : (∑ j ∈ I, ‖a j/(oddCoordinate j:ℂ)‖^2) ≤ E)
    (longWeight : ∀ j ∈ I, ‖a j‖ ≤ 1) (shortWeight : ∀ d ∈ S, ‖b d‖ ≤ 1)
    (harmonic : (∑ d ∈ S, 1/(d:ℝ)) ≤ rho)
    (threshold : (8*(P:ℝ)/(halfRadius width:ℝ)*L)^3 ≤ 30)
    (rx : (halfRadius width:ℝ) ≤ X)
    (tl : X/4 ≤ ((A:ℝ)+halfRadius width)/2) (tu : ((A:ℝ)+halfRadius width)/2 ≤ X/2)
    (hcap : 2*(halfRadius width:ℝ)*(K:ℝ)*((2*T:ℕ):ℝ) ≤ X/8) :
    let r : ℝ := halfRadius width
    ‖gatedDiscrepancy width A I S a b stop‖ ≤ r*(sqrt (E*((2*(P:ℝ))^2/r*C))/2 +
      sqrt (E*offSquare P T X r rho)/2 + tailPrice I S r K) := by
  intro r
  let t := ((A:ℝ)+r)/2
  let G := Icc (-(K:ℤ)) (K:ℤ)
  let F := G.erase 0
  have rp : 0 < r := by
    unfold r
    exact_mod_cast (show 0 < halfRadius width by unfold halfRadius; omega)
  have freq (k : ℤ) (hk : k ∈ F) : k ≠ 0 ∧ |(k:ℝ)| ≤ (K:ℝ) := by
    obtain ⟨nonzero,lo,hi⟩ := mem_erase.mp hk |>.imp_right mem_Icc.mp
    exact ⟨nonzero,abs_le.mpr ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩⟩
  have off := off_covariance_bound S F (fun q => stop q.1) pp tp xp rho0 rp rx (Nat.cast_nonneg K) tl tu
    hcap short freq harmonic
  have positive (d : ℕ) (hd : d ∈ S) : 0 < d := by have := (short d hd).1; omega
  have truncated := gated_truncated_bound_of_moment I S F a b stop rp lp C0 threshold
    long positive (fun k hk => (freq k hk).1) moment energy shortWeight off
  have tail := gated_tail wide kp I S a b stop
    (fun d hd => ⟨positive d hd,(short d hd).2.2⟩) fits longWeight shortWeight
  let term (k : ℤ) : ℂ := ((r/2:ℝ):ℂ)*gatedMode t r I S a b stop k
  have zero : term 0 = 0 := by
    simp only [term,gatedMode,cellMode,SincSecondMode.normalizedMode,SincSecondMode.sincSquare]
    simp
  have zeroMem : 0 ∈ G := by simp [G]
  have same : (∑ k ∈ G, term k) = ∑ k ∈ F, term k := by
    rw [←sum_erase_add G term zeroMem,zero,add_zero]
  have joined : ‖gatedDiscrepancy width A I S a b stop‖ ≤
      ‖gatedDiscrepancy width A I S a b stop - ∑ k ∈ G, term k‖ + ‖∑ k ∈ F, term k‖ := by
    rw [←same]
    simpa using norm_add_le (gatedDiscrepancy width A I S a b stop - ∑ k ∈ G, term k) (∑ k ∈ G, term k)
  have tailScale : 4*(∑ j ∈ I, oddCoordinate j)*(∑ d ∈ S, (d:ℝ))/(π^2*r*K) = r*tailPrice I S r K := by
    unfold tailPrice
    field_simp [rp.ne']
  have tail' : ‖gatedDiscrepancy width A I S a b stop - ∑ k ∈ G, term k‖ ≤ r*tailPrice I S r K :=
    tail.trans_eq tailScale
  have trunc' : ‖∑ k ∈ F, term k‖ ≤ r*(sqrt (E*((2*(P:ℝ))^2/r*C))/2+
      sqrt (E*offSquare P T X r rho)/2) := truncated
  exact (joined.trans (add_le_add tail' trunc')).trans_eq (by ring)

theorem rectangle_bound {width A K P T : ℕ} {X L Q E rho : ℝ}
    (I S : Finset ℕ) (a b : ℕ → ℂ) (stop : ℕ → ℕ)
    (wide : 2 ≤ width) (kp : 0 < K) (pp : 0 < P) (tp : 0 < T) (xp : 0 < X) (rho0 : 0 ≤ rho)
    (size : 2 ≤ 2*T) (hL : 512 ≤ L) (qp : 0 < Q)
    (long : I ⊆ Ico P (2*P)) (short : ∀ d ∈ S, 2*T ≤ d ∧ d < 4*T ∧ Odd d)
    (fits : ∀ j ∈ I, ∀ d ∈ S, (2*j+1)*d ≤ A)
    (energy : (∑ j ∈ I, ‖a j/(oddCoordinate j:ℂ)‖^2) ≤ E)
    (longWeight : ∀ j ∈ I, ‖a j‖ ≤ 1) (shortWeight : ∀ d ∈ S, ‖b d‖ ≤ 1)
    (harmonic : (∑ d ∈ S, 1/(d:ℝ)) ≤ rho)
    (physical : ((2*T:ℕ):ℝ)/L = 4/(30:ℝ)^(1/3:ℝ)*Q)
    (threshold : (8*(P:ℝ)/(halfRadius width:ℝ)*L)^3 ≤ 30)
    (rx : (halfRadius width:ℝ) ≤ X)
    (tl : X/4 ≤ ((A:ℝ)+halfRadius width)/2) (tu : ((A:ℝ)+halfRadius width)/2 ≤ X/2)
    (hcap : 2*(halfRadius width:ℝ)*(K:ℝ)*((2*T:ℕ):ℝ) ≤ X/8) :
    let r : ℝ := halfRadius width
    ‖gatedDiscrepancy width A I S a b stop‖ ≤ r*(sqrt (E*diagonalSquare P (2*T) r Q)/2 +
      sqrt (E*offSquare P T X r rho)/2 + tailPrice I S r K) := by
  have ln : 0 ≤ log ((2*T:ℕ):ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ 2*T by omega))
  have inner : 0 ≤ min (log ((2*T:ℕ):ℝ)) (max 0 (log Q)) := le_min ln (le_max_left _ _)
  have short' (d : ℕ) (hd : d ∈ S) : 2*T ≤ d ∧ d < 2*(2*T) ∧ Odd d := by
    obtain ⟨lo,hi,odd⟩ := short d hd
    exact ⟨lo,by omega,odd⟩
  exact rectangle_bound_of_moment I S a b stop wide kp pp tp xp rho0 (by linarith only [hL])
    (le_min (by positivity) (by linarith only [inner]))
    (gcd_moment_physical S size (even_two_mul T) hL qp physical short')
    long short fits energy longWeight shortWeight harmonic threshold rx tl tu hcap

#print axioms floor_cutoff_bounds
#print axioms rectangle_bound
#print axioms rectangle_bound_of_moment

end
end OppermannP2.CompleteSincCorrelation
