import OppermannP2.Analytic.D9ComponentMoments

/-! Apply the common density moments to actual D7 half-tent rectangles. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget BrunLag BrunRectangle

noncomputable def d7MomentCharge (count : ℕ) (density : ℕ → ℝ)
    (rho length A B C a b c eta : ℝ) : ℝ :=
  let moment := componentMoment (range count) (sqrt ∘ density) Nat.cast
  sqrt rho * length * sqrt (moment eta *
    (A^2*moment (2*a-eta)+B^2*moment (2*b-eta)+C^2*moment (2*c-eta)))

theorem d7MomentCharge_sound {count : ℕ} (density : ℕ → ℝ)
    {rho length A B C a b c eta : ℝ} (length_nonneg : 0 ≤ length)
    (loss : ℕ → ℝ) (pointwise : ∀ k<count, loss k ≤
      sqrt rho * length * (sqrt (density k) *
        sqrt ((A*momentDecay a k)^2+(B*momentDecay b k)^2+(C*momentDecay c k)^2))) :
    (∑ k∈range count, loss k) ≤ d7MomentCharge count density rho length A B C a b c eta := by
  unfold d7MomentCharge
  calc
    _ ≤ ∑ k∈range count, sqrt rho * length * (sqrt (density k) *
          sqrt ((A*momentDecay a k)^2+(B*momentDecay b k)^2+(C*momentDecay c k)^2)) :=
      sum_le_sum fun k hk => pointwise k (mem_range.mp hk)
    _ ≤ _ := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left
        (weighted_norm_bound (range count) (sqrt ∘ density) Nat.cast
          (fun k => sqrt_nonneg (density k)) A B C a b c eta)
        (mul_nonneg (sqrt_nonneg _) length_nonneg)

theorem ordinary_d7_moment_run {n A t last j a count : ℕ} (hn : 1999≤n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^a≤(n^2+2*n)^4)
    (fits : count≤last+1) (shortAxis : j≤last+1-count)
    (M : Finset ℕ) (B : ℕ→Finset ℕ) (w c : ℕ→ℝ)
    (mbox : M⊆Ico (2^t) (2*2^t)) (bbox : ∀ k<count, B k⊆Ico (2^(last-k)) (2*2^(last-k)))
    (mw : ∀ m∈M, |w m|≤1) (bc : ∀ k<count, ∀ d∈B k, |c d|≤1)
    (density : ℕ → ℝ) (rho eta : ℝ) (rho_nonneg : 0 ≤ rho)
    (density_nonneg : ∀ k<count, 0 ≤ density k)
    (mcount : (M.card:ℝ)≤rho*((2^t:ℕ):ℝ))
    (bcount : ∀ k<count, ((B k).card:ℝ)≤density k*((2^(last-k):ℕ):ℝ)) :
    (∑ k∈range count, |halfTentRectangle n A M (B k) w c|/sqrt ((n:ℝ)^2+2*n)) ≤
      d7MomentCharge count density rho (lengthFactor (last+1-count) j)
        (diagonalPart last t j a) (positivePart last t j a (4/15))
        (negativePart last t j a (4/3)) 1 (3/4) (5/4) eta := by
  apply d7MomentCharge_sound _ (sqrt_nonneg _)
  intro k hk
  have axis : j≤last-k := by omega
  have length : lengthFactor (last-k) j≤lengthFactor (last+1-count) j :=
    lengthFactor_le_run_start (by omega)
  have fee := halfTent_D7_quarter_score hn hA axis height M (B k) w c mbox (bbox k hk) mw (bc k hk)
    (density_nonneg k hk) rho_nonneg (by norm_num : (0:ℝ)≤4/15) (by norm_num : (0:ℝ)≤4/3)
    mcount (bcount k hk)
    (fun _ _ => (ordinary_lag_budgets (by positivity : 0<(2:ℕ)^j)).1)
    (fun _ _ => (ordinary_lag_budgets (by positivity : 0<(2:ℕ)^j)).2)
  obtain ⟨d,p,q⟩ := ordinary_component_decays (r:=last) (k:=k) (j:=j) (t:=t) (a:=a) (by omega)
  have dia : diagonalPart (last-k) t j a = diagonalPart last t j a*momentDecay 1 k := by
    unfold diagonalPart
    rw [d]
    ring
  have pos : positivePart (last-k) t j a (4/15) = positivePart last t j a (4/15)*momentDecay (3/4) k := by
    unfold positivePart
    rw [p]
    ring
  have neg : negativePart (last-k) t j a (4/3) = negativePart last t j a (4/3)*momentDecay (5/4) k := by
    unfold negativePart
    rw [q]
    ring
  rw [mul_comm (density k) rho, sqrt_mul rho_nonneg, dia,pos,neg] at fee
  apply fee.trans
  let norm := sqrt ((diagonalPart last t j a * momentDecay 1 k)^2+
    (positivePart last t j a (4/15) * momentDecay (3/4) k)^2+
    (negativePart last t j a (4/3) * momentDecay (5/4) k)^2)
  change sqrt rho * sqrt (density k) * (lengthFactor (last-k) j * norm) ≤
    sqrt rho * lengthFactor (last+1-count) j * (sqrt (density k) * norm)
  calc
    _ ≤ (sqrt rho * sqrt (density k)) * (lengthFactor (last+1-count) j * norm) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right length (sqrt_nonneg _)) (by positivity)
    _ = _ := by ring

theorem prime_d7_moment_run {n A p last j a count : ℕ} (hn : 1999≤n)
    (hA : A=n^2 ∨ A=n*(n+1)) (hp : 2≤p) (hj : 1≤j) (hjp : j≤p) (hmax : j≤4096)
    (height : (2:ℕ)^a≤(n^2+2*n)^4) (fits : count≤last+1)
    (M : ℕ→Finset ℕ) (B : Finset ℕ) (w c : ℕ→ℝ)
    (mbox : ∀ k<count, M k⊆Ico (2^(last-k)) (2*2^(last-k)))
    (bbox : B⊆Ico (2^p) (2*2^p)) (prime : ∀ q∈B,q.Prime)
    (mw : ∀ k<count, ∀ m∈M k, |w m|≤1) (bc : ∀ d∈B, |c d|≤1)
    (density : ℕ → ℝ) (rho eta : ℝ) (rho_nonneg : 0 ≤ rho)
    (density_nonneg : ∀ k<count, 0 ≤ density k)
    (mcount : ∀ k<count, ((M k).card:ℝ)≤density k*((2^(last-k):ℕ):ℝ))
    (bcount : (B.card:ℝ)≤rho*((2^p:ℕ):ℝ)) :
    let α : ℝ := originalPositive j
    let β : ℝ := min (4/3) ((2:ℝ)^(-(j:ℝ)/8)+1600/(207*(j:ℝ)))
    (∑ k∈range count, |halfTentRectangle n A (M k) B w c|/sqrt ((n:ℝ)^2+2*n)) ≤
      d7MomentCharge count density rho (lengthFactor p j) (diagonalPart p last j a)
        (positivePart p last j a α) (negativePart p last j a β) 1 (1/2) 1 eta := by
  intro α β
  have α_nonneg : 0≤α := by
    unfold α originalPositive
    push_cast
    exact le_min (by norm_num) (mul_nonneg (by norm_num) (le_min (by norm_num) (by positivity)))
  have β_nonneg : 0≤β := le_min (by norm_num) (by positivity)
  apply d7MomentCharge_sound _ (sqrt_nonneg _)
  intro k hk
  have fee := halfTent_D7_quarter_score hn hA hjp height (M k) B w c (mbox k hk) bbox (mw k hk) bc
    rho_nonneg (density_nonneg k hk) α_nonneg β_nonneg (mcount k hk) bcount
    (fun _ hu => (prime_lag_budgets hp hj hjp hmax bbox prime hu).1)
    (fun _ hu => (prime_lag_budgets hp hj hjp hmax bbox prime hu).2)
  obtain ⟨d,e,f⟩ := prime_component_decays (r:=last) (k:=k) (j:=j) (p:=p) (a:=a) (by omega)
  have dia : diagonalPart p (last-k) j a = diagonalPart p last j a*momentDecay 1 k := by
    unfold diagonalPart
    rw [d]
    ring
  have pos : positivePart p (last-k) j a α = positivePart p last j a α*momentDecay (1/2) k := by
    unfold positivePart
    rw [e]
    ring
  have neg : negativePart p (last-k) j a β = negativePart p last j a β*momentDecay 1 k := by
    unfold negativePart
    rw [f]
    ring
  rw [sqrt_mul rho_nonneg,dia,pos,neg] at fee
  apply fee.trans
  exact le_of_eq (by unfold lengthFactor; ring)

#print axioms d7MomentCharge_sound
#print axioms ordinary_d7_moment_run
#print axioms prime_d7_moment_run

end OppermannP2.D9CoarseProfile
