import OppermannP2.Analytic.D9ComponentMoments
import OppermannP2.Analytic.BrunD6Budget

/-! The normalized D6 charge is linear in three directed moments of the
support density. The same moment sums can be used for every short axis. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget

noncomputable def d6MomentCharge (count : ℕ) (density₀ density₁ density₂ : ℕ → ℝ)
    (rho A B C a b c : ℝ) : ℝ :=
  sqrt rho * (A * componentMoment (range count) density₀ Nat.cast a+
    B * componentMoment (range count) density₁ Nat.cast b+
    C * componentMoment (range count) density₂ Nat.cast c)

theorem d6MomentCharge_sound {count : ℕ} (density₀ density₁ density₂ : ℕ → ℝ)
    {rho A B C a b c : ℝ} (loss : ℕ → ℝ) (pointwise : ∀ k<count, loss k ≤
      sqrt rho * (A * (density₀ k * momentDecay a k)+
        B * (density₁ k * momentDecay b k)+C * (density₂ k * momentDecay c k))) :
    (∑ k∈range count, loss k) ≤ d6MomentCharge count density₀ density₁ density₂ rho A B C a b c := by
  unfold d6MomentCharge componentMoment
  calc
    _ ≤ ∑ k∈range count, sqrt rho * (A * (density₀ k * momentDecay a k)+
          B * (density₁ k * momentDecay b k)+C * (density₂ k * momentDecay c k)) :=
      sum_le_sum fun k hk => pointwise k (mem_range.mp hk)
    _ = _ := by simp only [mul_add,sum_add_distrib,mul_sum]

theorem ordinary_d6_moment_run {n A t last a count : ℕ} (hn : 1999≤n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^a≤(n^2+2*n)^4) (fits : count≤last+1)
    (M : Finset ℕ) (B : ℕ→Finset ℕ) (w c : ℕ→ℝ)
    (mbox : M⊆Ico (2^t) (2*2^t)) (bbox : ∀ k<count, B k⊆Ico (2^(last-k)) (2*2^(last-k)))
    (mw : ∀ m∈M, |w m|≤1) (bc : ∀ k<count, ∀ d∈B k, |c d|≤1)
    (density : ℕ → ℝ) (rho : ℝ) (rho_nonneg : 0 ≤ rho)
    (density_nonneg : ∀ k<count, 0 ≤ density k)
    (mcount : (M.card:ℝ)≤rho*((2^t:ℕ):ℝ))
    (bcount : ∀ k<count, ((B k).card:ℝ)≤density k*((2^(last-k):ℕ):ℝ)) :
    (∑ k∈range count, |halfTentRectangle n A M (B k) w c|/sqrt ((n:ℝ)^2+2*n)) ≤
      d6MomentCharge count (sqrt ∘ density) density (fun k => density k^(3/4:ℝ)) rho
        (2.55*binaryPower ((diagonalNumerator last t last a:ℝ)/8))
        (6.60*binaryPower ((positiveNumerator last t last a:ℝ)/32))
        (27.82*binaryPower ((negativeNumerator last t last a:ℝ)/32)) (1/2) 1 1 := by
  apply d6MomentCharge_sound
  intro k hk
  have fee := BrunD6Budget.normalized hn hA height M (B k) w c mbox (bbox k hk) mw (bc k hk)
    (density_nonneg k hk) rho_nonneg mcount (bcount k hk)
  obtain ⟨d,p,q⟩ := ordinary_d6_component_decays (r:=last) (k:=k) (t:=t) (a:=a) (by omega)
  rw [mul_comm (density k) rho, sqrt_mul rho_nonneg,d,p,q] at fee
  apply fee.trans
  apply le_of_eq
  simp only [Function.comp_apply,mul_add]
  have square := mul_self_sqrt (density_nonneg k hk)
  have fourth : sqrt (density k) * density k^(1/4:ℝ) = density k^(3/4:ℝ) := by
    rw [sqrt_eq_rpow,←rpow_add_of_nonneg (density_nonneg k hk) (by norm_num) (by norm_num)]
    norm_num
  calc
    _ = sqrt rho * ((2.55*binaryPower ((diagonalNumerator last t last a:ℝ)/8)) *
        (sqrt (density k)*momentDecay (1/2) k)+
        (6.60*binaryPower ((positiveNumerator last t last a:ℝ)/32))*
          ((sqrt (density k)*sqrt (density k))*momentDecay 1 k)+
        (27.82*binaryPower ((negativeNumerator last t last a:ℝ)/32))*
          ((sqrt (density k)*density k^(1/4:ℝ))*momentDecay 1 k)) := by ring
    _ = _ := by rw [square,fourth]; ring

theorem prime_d6_moment_run {n A p last a count : ℕ} (hn : 1999≤n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^a≤(n^2+2*n)^4) (fits : count≤last+1)
    (M : ℕ→Finset ℕ) (B : Finset ℕ) (w c : ℕ→ℝ)
    (mbox : ∀ k<count, M k⊆Ico (2^(last-k)) (2*2^(last-k)))
    (bbox : B⊆Ico (2^p) (2*2^p)) (mw : ∀ k<count, ∀ m∈M k, |w m|≤1)
    (bc : ∀ d∈B, |c d|≤1) (density : ℕ → ℝ) (rho : ℝ) (rho_nonneg : 0 ≤ rho)
    (density_nonneg : ∀ k<count, 0 ≤ density k)
    (mcount : ∀ k<count, ((M k).card:ℝ)≤density k*((2^(last-k):ℕ):ℝ))
    (bcount : (B.card:ℝ)≤rho*((2^p:ℕ):ℝ)) :
    (∑ k∈range count, |halfTentRectangle n A (M k) B w c|/sqrt ((n:ℝ)^2+2*n)) ≤
      d6MomentCharge count (sqrt ∘ density) (sqrt ∘ density) (sqrt ∘ density) rho
        (2.55*binaryPower ((diagonalNumerator p last p a:ℝ)/8))
        (6.60*sqrt rho*binaryPower ((positiveNumerator p last p a:ℝ)/32))
        (27.82*rho^(1/4:ℝ)*binaryPower ((negativeNumerator p last p a:ℝ)/32)) 1 (1/2) 1 := by
  apply d6MomentCharge_sound
  intro k hk
  have fee := BrunD6Budget.normalized hn hA height (M k) B w c (mbox k hk) bbox (mw k hk) bc
    rho_nonneg (density_nonneg k hk) (mcount k hk) bcount
  obtain ⟨d,e,f⟩ := prime_component_decays (r:=last) (k:=k) (j:=p) (p:=p) (a:=a) (by omega)
  rw [sqrt_mul rho_nonneg,d,e,f] at fee
  apply fee.trans
  exact le_of_eq (by simp only [Function.comp_apply]; ring)

#print axioms d6MomentCharge_sound
#print axioms ordinary_d6_moment_run
#print axioms prime_d6_moment_run

end OppermannP2.D9CoarseProfile
