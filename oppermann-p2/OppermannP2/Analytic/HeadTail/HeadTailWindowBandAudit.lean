import OppermannP2.Analytic.HeadTail.HeadTailPairDensityAudit

/-! The short-axis top window pays the exact inclusive harmonic
endpoint and the interval length for multiples of each prime pair. -/
namespace OppermannP2.HeadTailWindowBand

open Finset Real
open HeadTailPairDensity (PairSupport)
open LegendreP2.DyadicPrimeMass (Theta4)
open LegendreP2.DusartReduction (D)
open LegendreP2
open OppermannP2.ExplicitPrimeEstimates (reciprocal_difference reciprocalRadius reciprocalRadius_antitone)
open private mass_inclusive integralRadius from OppermannP2.Analytic.ExplicitPrimeEstimates
open ScoreSieveCofactorDensity (card_le_cofactor_mass)

noncomputable section

def inclusiveMass (a b : ℝ) : ℝ :=
  (b-a)/a+151.3/(4*a^4)+181.56/a^5+exp (-a)

/-- The left endpoint costs one reciprocal only when it is an actual
integer in the set. Its exact size is then the left endpoint itself. -/
theorem mass_le_inclusive (theta : Theta4) (P : Finset ℕ) {a b : ℝ}
    (lo : 4 ≤ a) (ab : a ≤ b)
    (support : ∀ q∈P, q.Prime ∧ exp a ≤ (q:ℝ) ∧ (q:ℝ) ≤ exp b) :
    HeadTailPairDensity.mass P ≤ inclusiveMass a b := by
  let A := ⌊exp a⌋₊
  let B := ⌊exp b⌋₊
  have ap : 0 < a := by linarith only [lo]
  have bp := ap.trans_le ab
  have e2 : 2 ≤ exp a := by linarith only [add_one_le_exp a,lo]
  have al : (A:ℝ) ≤ exp a := Nat.floor_le (exp_pos a).le
  have eab : exp a ≤ exp b := exp_le_exp.mpr ab
  have bounds : HeadTailPairDensity.mass P ≤ Cutpoints.cumulative B-Cutpoints.cumulative A+exp (-a) := by
    by_cases ht : A∈P
    · have same : (A:ℝ)=exp a := al.antisymm (support A ht).2.1
      have npos : 0 < A := Nat.floor_pos.mpr (by linarith only [e2])
      have be := mass_inclusive P eab npos al support
      change HeadTailPairDensity.mass P ≤ Cutpoints.cumulative B-Cutpoints.cumulative A+(A:ℝ)⁻¹ at be
      simpa only [same,exp_neg] using be
    · let Q := (Ioc A B).filter Nat.Prime
      have sub : P⊆Q := by
        intro p hp
        have pv := support p hp
        exact mem_filter.mpr ⟨mem_Ioc.mpr
          ⟨lt_of_le_of_ne (Nat.floor_le_of_le pv.2.1) (fun he => ht (he ▸ hp)),
            Nat.le_floor pv.2.2⟩,pv.1⟩
      have qm : HeadTailPairDensity.mass Q=Cutpoints.cumulative B-Cutpoints.cumulative A := by
        have aux := PrimeMass.bin_eq (Nat.floor_mono eab)
        simpa only [HeadTailPairDensity.mass,Q,A,B,one_div] using aux
      exact ((sum_le_sum_of_subset_of_nonneg sub (f:=fun p : ℕ => (p:ℝ)⁻¹)
        (fun p _ _ => by positivity)).trans_eq qm).trans (le_add_of_nonneg_right (exp_pos _).le)
  have err := (abs_le.mp (reciprocal_difference theta e2
    (by simpa only [log_exp] using lo) eab)).2
  simp only [D,log_exp] at err
  have ratio : log b-log a ≤ (b-a)/a := by
    rw [←log_div bp.ne' ap.ne']
    convert log_le_sub_one_of_pos (div_pos bp ap) using 1
    field_simp [ap.ne']
  have rad : reciprocalRadius a = 151.3/(4*a^4)+181.56/a^5 := by
    unfold reciprocalRadius integralRadius
    ring
  unfold A B at bounds
  unfold inclusiveMass
  linarith only [bounds,err,ratio,rad]

private theorem card_half_open_real (S : Finset ℕ) {l u : ℝ} (lu : l ≤ u) (l0 : 0 ≤ l)
    (window : ∀ m∈S, l ≤ (m:ℝ) ∧ (m:ℝ) < u) : (S.card:ℝ) ≤ u-l+1 := by
  have sub : S⊆Ico ⌈l⌉₊ ⌈u⌉₊ := fun m hm =>
    mem_Ico.mpr ⟨Nat.ceil_le.mpr (window m hm).1,Nat.lt_ceil.mpr (window m hm).2⟩
  have cards := card_le_card sub
  rw [Nat.card_Ico] at cards
  have re : (S.card:ℝ) ≤ ((⌈u⌉₊-⌈l⌉₊:ℕ):ℝ) := by exact_mod_cast cards
  rw [Nat.cast_sub (Nat.ceil_mono lu)] at re
  linarith only [Nat.le_ceil l,Nat.ceil_lt_add_one (l0.trans lu),re]

/-- Each permitted unordered pair pays at most N/(pq)+1 when the
original interval starts at N. -/
theorem card_pair_length (S P : Finset ℕ) {N z : ℝ} (np : 0 < N) (z0 : 0 ≤ z)
    (range : ∀ m∈S, N ≤ (m:ℝ) ∧ (m:ℝ) < 2*N) (cover : PairSupport P S)
    (prime : ∀ p∈P,p.Prime)
    (products : ∀ p∈P,∀ q∈P,p≠q → (p:ℝ)*q ≤ N*z) :
    (S.card:ℝ) ≤ N*((1+z)/2)*HeadTailPairDensity.mass P^2 := by
  classical
  let Q := P.powersetCard 2
  have witness (m : ℕ) (hm : m∈S) : ∃ C∈Q,(∏ q∈C,q)∣m := by
    obtain ⟨p,hp,q,hq,ne,div⟩ := cover m hm
    refine ⟨{p,q},mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
    · simp [insert_subset,hp,hq]
    · simp [ne]
    · simpa [prod_insert,ne] using div
  let C (m : ℕ) := if h : m∈S then (witness m h).choose else ∅
  let f (m : ℕ) := m/(∏ q∈C m,q)
  let can (E : Finset ℕ) := (S.filter (fun m => C m=E)).image f
  have pick (m : ℕ) (hm : m∈S) : C m∈Q ∧ (∏ q∈C m,q)∣m := by
    simp only [C,dite_eq_left hm]
    exact (witness m hm).choose_spec
  have fac (m : ℕ) (hm : m∈S) : f m*(∏ q∈C m,q)=m :=
    Nat.div_mul_cancel (pick m hm).2
  have point (E : Finset ℕ) (he : E∈Q) :
      ((can E).card:ℝ) ≤ (N*(1+z))/((∏ q∈E,q : ℕ):ℝ) := by
    obtain ⟨sub,card⟩ := mem_powersetCard.mp he
    obtain ⟨p,q,ne,rfl⟩ := card_eq_two.mp card
    have pP := sub (by simp : p∈({p,q}:Finset ℕ))
    have qP := sub (by simp : q∈({p,q}:Finset ℕ))
    let d : ℝ := (∏ k∈({p,q}:Finset ℕ),k : ℕ)
    have dpq : d=(p:ℝ)*q := by simp [d,ne,prod_insert]
    have dpos : 0 < d := by rw [dpq]; exact mul_pos (Nat.cast_pos.mpr (prime p pP).pos) (Nat.cast_pos.mpr (prime q qP).pos)
    have dz : d ≤ N*z := by rw [dpq]; exact products p pP q qP ne
    have window (k : ℕ) (hk : k∈can {p,q}) : N/d ≤ (k:ℝ) ∧ (k:ℝ) < 2*N/d := by
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
      obtain ⟨hs,hE⟩ := mem_filter.mp hm
      have eq := fac m hs
      rw [hE] at eq
      have eqr : (f m:ℝ)*d=m := by unfold d; exact_mod_cast eq
      exact ⟨(div_le_iff₀ dpos).mpr (by rw [eqr]; exact (range m hs).1),
        (lt_div_iff₀ dpos).mpr (by rw [eqr]; exact (range m hs).2)⟩
    refine (card_half_open_real (can {p,q}) (by gcongr; linarith only [np])
      (div_nonneg np.le dpos.le) window).trans ?_
    have pz : 1 ≤ (N*z)/d := (le_div_iff₀ dpos).mpr (by simpa using dz)
    linarith only [pz,show 2*N/d-N/d+N*z/d=N*(1+z)/d by ring]
  have cg := card_le_cofactor_mass S Q f C can (N*(1+z))
    (fun m hm => (pick m hm).1) fac
    (fun m hm => mem_image.mpr ⟨m,mem_filter.mpr ⟨hm,rfl⟩,rfl⟩) point
  have moment := DistinctProductMass.mass_le P (f:=fun p : ℕ => (p:ℝ)⁻¹) (fun _ => by positivity) 2
  norm_num [Nat.factorial_succ] at moment
  exact cg.trans ((mul_le_mul_of_nonneg_left moment (show 0 ≤ N*(1+z) by positivity)).trans_eq (by unfold HeadTailPairDensity.mass; ring))

end

end OppermannP2.HeadTailWindowBand

#print axioms OppermannP2.HeadTailWindowBand.mass_le_inclusive
#print axioms OppermannP2.HeadTailWindowBand.card_pair_length
