import OppermannP2.Analytic.DistinctProductMass
import OppermannP2.Analytic.HeadTail.HeadTailPairDensityAudit
import MarkedReciprocalEnergy

/-! The long-axis norm of squarefree products with all ordinary primes
in a single band is controlled by the band's factorial moments. -/

namespace OppermannP2.NarrowBandEnergy

open Finset Real

noncomputable section

def harmonic (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1/(p:ℝ)

def factorialMoment (P : Finset ℕ) (k : ℕ) : ℝ := harmonic P^k/(k.factorial:ℝ)

def layer (U : Finset ℕ) (rank : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  U.filter fun m => rank m=k

theorem factorialMoment_nonneg (P : Finset ℕ) (k : ℕ) : 0 ≤ factorialMoment P k := by
  unfold factorialMoment harmonic
  positivity

theorem factorialMoment_le {P : Finset ℕ} {u : ℝ} (mass : harmonic P ≤ u) (k : ℕ) :
    factorialMoment P k ≤ u^k/(k.factorial:ℝ) :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ (by unfold harmonic; positivity) mass k)
    (Nat.cast_nonneg _)

/-- All ranks beyond r consume a single factorial cost times exp u.
This bound applies to every finite set of feasible ranks. -/
theorem factorial_tail (R : Finset ℕ) {u : ℝ} (u0 : 0 ≤ u) (r : ℕ)
    (ranks : ∀ k∈R,r ≤ k) :
    (∑ k ∈ R,u^k/(k.factorial:ℝ)) ≤ (u^r/(r.factorial:ℝ))*exp u := by
  let T := R.image (fun k => k-r)
  have nonneg : ∀ j : ℕ,0 ≤ u^j/(j.factorial:ℝ) := fun j => by positivity
  have inject : Set.InjOn (fun k : ℕ => k-r) R := by
    intro k hk j hj eq
    change k-r=j-r at eq
    have a := ranks k hk
    have b := ranks j hj
    omega
  have cap (k : ℕ) (hk : k∈R) :
      u^k/(k.factorial:ℝ) ≤ (u^r/(r.factorial:ℝ))*(u^(k-r)/((k-r).factorial:ℝ)) := by
    have kr := ranks k hk
    have denom : (r.factorial:ℝ)*((k-r).factorial:ℝ) ≤ (k.factorial:ℝ) := by
      exact_mod_cast (Nat.le_of_dvd (Nat.factorial_pos k) (Nat.factorial_mul_factorial_dvd_factorial kr))
    refine (div_le_div_of_nonneg_left (pow_nonneg u0 k) (by positivity) denom).trans_eq ?_
    rw [←mul_div_mul_comm,←pow_add,Nat.add_sub_of_le kr]
  have finite : (∑ j∈T,u^j/(j.factorial:ℝ)) ≤ exp u := by
    let n := T.sup id+1
    have sub : T ⊆ range n := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hj))
    exact (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => nonneg j)).trans (sum_le_exp_of_nonneg u0 n)
  calc
    _ ≤ ∑ k∈R,(u^r/(r.factorial:ℝ))*(u^(k-r)/((k-r).factorial:ℝ)) := sum_le_sum cap
    _ = (u^r/(r.factorial:ℝ))*(∑ j∈T,u^j/(j.factorial:ℝ)) := by
      rw [←mul_sum,show T=R.image (fun k => k-r) by rfl,sum_image inject]
    _ ≤ _ := mul_le_mul_of_nonneg_left finite (nonneg r)

theorem band_tail (P R : Finset ℕ) {u : ℝ} (mass : harmonic P ≤ u) (r : ℕ)
    (ranks : ∀ k∈R,r≤k) :
    (∑ k∈R,factorialMoment P k) ≤ (u^r/(r.factorial:ℝ))*exp u :=
  (sum_le_sum (fun k _ => factorialMoment_le mass k)).trans
    (factorial_tail R ((by unfold harmonic; positivity : 0 ≤ harmonic P).trans mass) r ranks)

theorem priced_band_tail (P R : Finset ℕ) {u B : ℝ} (mass : harmonic P ≤ u)
    (price : ℕ → ℝ) (cap : ∀ k∈R,price k≤B) (B0 : 0 ≤ B) (r : ℕ) (ranks : ∀ k∈R,r≤k) :
    (∑ k∈R,price k*factorialMoment P k) ≤ B*((u^r/(r.factorial:ℝ))*exp u) := by
  calc
    _ ≤ ∑ k∈R,B*factorialMoment P k :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (cap k hk) (factorialMoment_nonneg P k)
    _ = B*(∑ k∈R,factorialMoment P k) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (band_tail P R mass r ranks) B0

/-- The harmonic moment of a subfamily of squarefree products of a
fixed rank injects into the unordered subsets of the band. -/
theorem harmonic_layer (P U : Finset ℕ) (k : ℕ)
    (squarefree : ∀ m ∈ U, Squarefree m)
    (factors : ∀ m ∈ U, m.primeFactors ⊆ P)
    (rank : ∀ m ∈ U, m.primeFactors.card=k) :
    (∑ m ∈ U,1/(m:ℝ)) ≤ factorialMoment P k := by
  have imageSub : U.image Nat.primeFactors ⊆ P.powersetCard k := by
    intro t ht
    obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
    exact mem_powersetCard.mpr ⟨factors m hm,rank m hm⟩
  have inj : Set.InjOn Nat.primeFactors U := by
    intro m hm n hn eq
    rw [← Nat.prod_primeFactors_of_squarefree (squarefree m hm),eq,
      Nat.prod_primeFactors_of_squarefree (squarefree n hn)]
  let term (S : Finset ℕ) := ∏ p ∈ S,(1:ℝ)/p
  have eq (m : ℕ) (hm : m ∈ U) : (1:ℝ)/(m:ℝ)=term m.primeFactors := by
    unfold term
    rw [prod_div_distrib,prod_const_one,←Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree (squarefree m hm)]
  calc
    _ = ∑ m ∈ U,term m.primeFactors := sum_congr rfl eq
    _ = ∑ S ∈ U.image Nat.primeFactors,term S := (sum_image inj).symm
    _ ≤ ∑ S ∈ P.powersetCard k,term S :=
      sum_le_sum_of_subset_of_nonneg imageSub (fun S _ _ => by unfold term; positivity)
    _ ≤ _ := DistinctProductMass.mass_le P (fun _ => by positivity) k

theorem log_upper_by_rank {P : Finset ℕ} {m : ℕ} {t : ℝ}
    (squarefree : Squarefree m) (factors : m.primeFactors ⊆ P)
    (upper : ∀ p ∈ P, log (p:ℝ) ≤ t) :
    log (m:ℝ) ≤ (m.primeFactors.card:ℝ)*t := by
  have nz (p : ℕ) (hp : p ∈ m.primeFactors) : (p:ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  calc
    log (m:ℝ) = log (∏ p∈m.primeFactors,(p:ℝ)) := by
      rw [←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree squarefree]
    _ = ∑ p ∈ m.primeFactors,log (p:ℝ) := log_prod nz
    _ ≤ ∑ _p ∈ m.primeFactors,t := sum_le_sum fun p hp => upper p (factors hp)
    _ = _ := by simp [nsmul_eq_mul]

theorem sum_by_rank (U R : Finset ℕ) (rank : ℕ → ℕ) (f : ℕ → ℝ)
    (ranks : ∀ m ∈ U,rank m∈R) :
    (∑ m ∈ U,f m) = ∑ k ∈ R,∑ m ∈ layer U rank k,f m :=
  (sum_fiberwise_of_maps_to ranks f).symm

/-- The normalized unmarked energy is at most four times the sum of the
fixed-rank moments. Only the feasible ranks are included. -/
theorem unmarked_energy (P U R : Finset ℕ) {M : ℝ}
    (size : ∀ m ∈ U, M ≤ (m:ℝ))
    (squarefree : ∀ m ∈ U, Squarefree m)
    (factors : ∀ m ∈ U, m.primeFactors ⊆ P)
    (ranks : ∀ m ∈ U,m.primeFactors.card∈R) :
    4*M*(∑ m∈U,1/(m:ℝ)^2) ≤ 4*∑ k∈R,factorialMoment P k := by
  have term (m) (hm : m ∈ U) : M*(1/(m:ℝ)^2) ≤ 1/(m:ℝ) := by
    have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (squarefree m hm).ne_zero)
    have scaled := mul_le_mul_of_nonneg_right (size m hm) (by positivity : 0 ≤ 1/(m:ℝ)^2)
    exact scaled.trans_eq (by field_simp)
  have m0 := sum_le_sum term
  rw [←mul_sum] at m0
  refine (show 4*M*(∑ m∈U,1/(m:ℝ)^2) ≤ 4*(∑ m∈U,1/(m:ℝ)) by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left m0 (by norm_num)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [sum_by_rank U R (fun m => m.primeFactors.card) _ ranks]
  apply sum_le_sum
  intro k _
  exact harmonic_layer P _ k
    (fun m hm => squarefree m (mem_filter.mp hm).1)
    (fun m hm => factors m (mem_filter.mp hm).1)
    (fun m hm => (mem_filter.mp hm).2)

/-- The prime energy cost on each marked rank uses only its minimum
logarithmic mark and its maximum mark coefficient. -/
theorem marked_energy (P U R : Finset ℕ) {M : ℝ} (mp : 0 < M)
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (tag : ℕ → ℕ) (weight : ℕ → ℝ)
    (C W : ℕ → ℝ) (Cbig : ∀ k∈R,100 ≤ C k)
    (support : ∀ m∈U,M ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*M ∧ (tag m).Prime ∧ tag m∣m)
    (squarefree : ∀ m∈U,Squarefree (m/tag m))
    (factors : ∀ m∈U,(m/tag m).primeFactors ⊆ P)
    (ranks : ∀ m∈U,(m/tag m).primeFactors.card∈R)
    (bounds : ∀ m∈U, let k := (m/tag m).primeFactors.card
      C k ≤ log (tag m:ℝ) ∧ |weight (tag m)| ≤ W k) :
    4*M*(∑ m∈U,(weight (tag m)/(m:ℝ))^2) ≤
      ∑ k∈R, (2.004*(W k)^2/C k)*factorialMoment P k := by
  let rank (m : ℕ) := (m/tag m).primeFactors.card
  rw [sum_by_rank U R rank _ ranks,mul_sum]
  apply sum_le_sum
  intro k hk
  let A := layer U rank k
  have props (m : ℕ) (hm : m∈A) :
      M ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*M ∧ (tag m).Prime ∧ tag m∣m ∧
        C k ≤ log (tag m:ℝ) ∧ |weight (tag m)| ≤ W k := by
    obtain ⟨hu,rr⟩ := mem_filter.mp hm
    obtain ⟨a,b,c,d⟩ := support m hu
    have bw : C (rank m) ≤ log (tag m:ℝ) ∧ |weight (tag m)| ≤ W (rank m) := bounds m hu
    rw [rr] at bw
    exact ⟨a,b,c,d,bw⟩
  have raw := MarkedReciprocalEnergy.bound mp (Cbig k hk) theta A tag weight props
  have band := harmonic_layer P (MarkedReciprocalEnergy.quotients A tag) k
    (fun m hm => by obtain ⟨p,hp,rfl⟩ := mem_image.mp hm; exact squarefree _ (mem_filter.mp hp).1)
    (fun m hm => by obtain ⟨p,hp,rfl⟩ := mem_image.mp hm; exact factors _ (mem_filter.mp hp).1)
    (fun m hm => by obtain ⟨p,hp,rfl⟩ := mem_image.mp hm; exact (mem_filter.mp hp).2)
  have Cpos : 0 ≤ C k := (by norm_num : (0:ℝ) ≤ 100).trans (Cbig k hk)
  exact raw.trans (mul_le_mul_of_nonneg_left band (by positivity))

#print axioms harmonic_layer
#print axioms unmarked_energy
#print axioms marked_energy
#print axioms factorial_tail

end
end OppermannP2.NarrowBandEnergy
