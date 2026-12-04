import OppermannP2.Analytic.BrunLedger
import OppermannP2.Analytic.PrimeMass
import OppermannP2.Analytic.ExplicitPrimeEstimates
import OppermannP2.SieveMass
import LegendreP2.DyadicSquarefree

/-! Actual marked primes and sieve volume for the checked height-1837 row. -/

namespace OppermannP2.BrunMarkedAdapter

open Finset BrunBudget BrunLedger SievePointwise
open LegendreP2.DyadicPrimeMass
open scoped BigOperators ArithmeticFunction.Moebius

noncomputable section

/-- The actual marked primes in the selected dyadic bit. -/
def rowPrimes (n A : ℕ) : Finset ℕ :=
  (SieveMass.marks n A (boundary 742)).filter (fun p ↦ p ∈ Ico ((2:ℕ)^295) (2*2^295))

/-- The archive normalizes the physical mark by the cutoff score. -/
def rowMark (p : ℕ) : ℝ := max 0 ((3626:ℝ) - score p) / 3626

/-- Sieve volume in mass units of the floor-half tent. -/
def rowVolume (n : ℕ) : ℝ :=
  (halfRadius n:ℝ) * Volume.sieveVolume (boundary 742)

def moduliAt (D : Finset ℕ) (r : ℕ) : Finset ℕ :=
  D.filter (fun d ↦ d.log2 = r)

private theorem markCap_pos : (0:ℝ) < ((3626-max 742 (4*295))/3626:ℝ) := by norm_num

private theorem rowPrime_box (n A : ℕ) :
    rowPrimes n A ⊆ Ico (2^295) (2*2^295) :=
  fun _ hp ↦ (mem_filter.mp hp).2

private theorem rowPrime_prime {n A p : ℕ} (hp : p ∈ rowPrimes n A) : p.Prime :=
  (mem_filter.mp (mem_filter.mp hp).1).2.1

private theorem rowMark_bound {n A p : ℕ} (hp : p ∈ rowPrimes n A) :
    0 ≤ rowMark p ∧ rowMark p ≤ ((3626-max 742 (4*295))/3626:ℝ) := by
  have hlo := (mem_Ico.mp (rowPrime_box n A hp)).1
  have hs : (1180:ℝ) ≤ score p := by
    apply le_of_not_gt
    intro less
    have high := (score_lt_iff_pow_lt (v:=1180) (rowPrime_prime hp).pos).1 less
    have low := Nat.pow_le_pow_left hlo 4
    rw [← pow_mul, show (295:ℕ)*4=1180 by decide] at low
    exact (not_lt_of_ge low) high
  constructor
  · unfold rowMark
    exact div_nonneg (le_max_left _ _) (by norm_num)
  · unfold rowMark
    calc
      _ ≤ (2446:ℝ)/3626 := div_le_div_of_nonneg_right (max_le (by norm_num) (by linarith)) (by norm_num)
      _ = _ := by norm_num

private theorem prime_count (theta : Theta4) (n A : ℕ) :
    ((rowPrimes n A).card:ℝ) ≤ (1001/(690*295):ℝ)*((2^295:ℕ):ℝ) := by
  have incl : rowPrimes n A ⊆ ((Ico (2^295) (2*2^295)).filter Nat.Prime) :=
    fun p hp ↦ mem_filter.mpr ⟨rowPrime_box n A hp,rowPrime_prime hp⟩
  refine (Nat.cast_le.mpr (card_le_card incl)).trans ?_
  rw [Nat.cast_pow,Nat.cast_ofNat,show (1001/(690*295):ℝ) = 1.001/(0.69*295) by norm_num]
  exact dyadic_prime_density theta (by decide : 40≤295)

private theorem modulus_box {D : Finset ℕ} (nz : ∀ d ∈ D, 0 < d) (r : ℕ) :
    moduliAt D r ⊆ Ico (2^r) (2*2^r) := by
  intro d hd
  obtain ⟨hdD,he⟩ := mem_filter.mp hd
  have h := (Nat.log2_eq_iff (nz d hdD).ne').mp he
  rw [pow_succ, mul_comm] at h
  exact mem_Ico.mpr h

private theorem modulus_count {D : Finset ℕ}
    (sqf : ∀ d ∈ D, Squarefree d) {r : ℕ} (hr : 602 ≤ r) :
    ((moduliAt D r).card:ℝ) ≤ (623/1000:ℝ)*((2^r:ℕ):ℝ) := by
  have nz : ∀ d ∈ D, 0<d := fun d hd ↦ Nat.pos_of_ne_zero (sqf d hd).ne_zero
  have incl : moduliAt D r ⊆ ((Ico (2^r) (2*2^r)).filter Squarefree) :=
    fun d hd ↦ mem_filter.mpr ⟨modulus_box nz r hd,sqf d (mem_filter.mp hd).1⟩
  refine (Nat.cast_le.mpr (card_le_card incl)).trans ?_
  have size : 32768 ≤ (2:ℕ)^r :=
    (show 32768=(2:ℕ)^15 by decide) ▸
      (pow_le_pow_right₀ (by decide : 1≤(2:ℕ)) ((by decide : 15≤602).trans hr))
  rw [show (623/1000:ℝ) = 0.623 by norm_num]
  exact LegendreP2.DyadicSquarefree.squarefree_density size

private theorem rowVolume_pos {n : ℕ} (hn : 1999 ≤ n) : 0 < rowVolume n := by
  have radius : 0 < halfRadius n := by unfold halfRadius; omega
  exact mul_pos (Nat.cast_pos.mpr radius) (Volume.sieveVolume_pos _)

private theorem normalization (theta : Theta4) {n : ℕ} (hn : 1999 ≤ n) :
    Real.sqrt ((n:ℝ)^2+2*n) / rowVolume n ≤ (248*742/400:ℝ) := by
  have raw := ExplicitPrimeEstimates.half_normalization theta hn (by decide : 88≤742)
  dsimp only at raw
  have hp := rowVolume_pos hn
  apply (div_le_iff₀ hp).2
  change Real.sqrt ((n:ℝ)^2+2*n) ≤ (248*742/400:ℝ)*rowVolume n
  push_cast at raw
  have hEq : (248*742/400:ℝ)=(31:ℝ)/50*742 := by norm_num
  rw [hEq]
  exact raw

private theorem rescale_prime_axis (n A : ℕ) (D B : Finset ℕ) (coeffs κ : ℕ → ℝ) (W : ℝ)
    (hW : W ≠ 0) :
    halfTentRectangle n A D B coeffs κ =
      W*halfTentRectangle n A D B coeffs (fun p ↦ κ p/W) := by
  unfold halfTentRectangle
  simp only [mul_sum]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro p _
  field_simp [hW]

/-- The selected row's signed rectangle error with the actual normalized
mark weight. Both axis densities, the mark cap and the sieve volume
are derived. Only the already selected squarefree support and bounded
sieve coefficients remain inputs. -/
theorem row_error {n A : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (scoreLower : (2:ℕ)^7348 ≤ (n^2+2*n)^4)
    (D : Finset ℕ) (coeffs : ℕ → ℝ)
    (sqf : ∀ d ∈ D, Squarefree d) (limit : ∀ d ∈ D, d < (2:ℕ)^742)
    (coeff : ∀ d ∈ D, |coeffs d|≤1) :
    |halfTentRectangle n A D (rowPrimes n A) coeffs rowMark| ≤ value 16827125 * rowVolume n := by
  let B := rowPrimes n A
  let S := Real.sqrt ((n:ℝ)^2+2*n)
  let V := rowVolume n
  let W := ((3626-max 742 (4*295))/3626:ℝ)
  let c : ℕ → ℝ := fun p ↦ rowMark p/W
  let M := moduliAt D
  have Vp : 0<V := rowVolume_pos hn
  have Sp : 0<S := by
    dsimp [S]
    have hn' : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
    positivity
  have Wp : 0<W := markCap_pos
  have nz : ∀ d ∈ D, 0<d := fun d hd ↦ Nat.pos_of_ne_zero (sqf d hd).ne_zero
  have cb : ∀ p ∈ B, |c p| ≤ 1 := by
    intro p hp
    obtain ⟨nn,le⟩ := rowMark_bound hp
    dsimp only [c]
    rw [abs_of_nonneg (div_nonneg nn Wp.le),div_le_one Wp]
    exact le
  have covers : ∀ d∈D,d.log2∈range 742 :=
    fun d hd ↦ mem_range.mpr ((Nat.log2_lt (nz d hd).ne').mpr (limit d hd))
  have word := terminal1837_full_modulus_error_word hn hA scoreLower M B coeffs c
    (fun r _ ↦ modulus_box nz r) (rowPrime_box n A)
    (fun _ hp ↦ rowPrime_prime hp)
    (fun r _ d hd ↦ coeff d (mem_filter.mp hd).1) cb
    (fun r hr ↦ modulus_count sqf (mem_Icc.mp hr).1)
    (prime_count theta n A) (normR:=S/V) (weightR:=W)
    (div_nonneg Sp.le Vp.le) Wp.le (normalization theta hn) le_rfl
  have sumabs : |halfTentRectangle n A D B coeffs c| ≤
      ∑ r ∈ range 742, |halfTentRectangle n A (M r) B coeffs c| := by
    rw [←modulus_partition n A D B (range 742) coeffs c covers]
    exact abs_sum_le_sum_abs _ _
  have scaled : |halfTentRectangle n A D B coeffs rowMark| =
      W*|halfTentRectangle n A D B coeffs c| := by
    rw [rescale_prime_axis n A D B coeffs rowMark W Wp.ne',abs_mul,abs_of_nonneg Wp.le]
  have estimate : |halfTentRectangle n A D B coeffs rowMark|/V ≤ value 16827125 := by
    rw [scaled]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sumabs Wp.le) Vp.le).trans ?_
    rw [←Finset.sum_div] at word
    have hEq : (W*(∑ r ∈ range 742, |halfTentRectangle n A (M r) B coeffs c|))/V =
        W*(S/V)*((∑ r ∈ range 742, |halfTentRectangle n A (M r) B coeffs c|)/S) := by
      field_simp [Vp.ne',Sp.ne']
    rw [hEq]
    exact word
  exact (div_le_iff₀ Vp).mp estimate

/-- Actual sign of a selected squarefree divisor in the Rosser expansion. -/
def sieveSign (d : ℕ) : ℝ := ((μ d:ℤ):ℝ)

theorem sieveSign_abs_le (d : ℕ) : |sieveSign d| ≤ 1 := by
  unfold sieveSign
  rw [← Int.cast_abs]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))

/-- The same row error with the actual signed sieve-divisor coefficients. -/
theorem signed_row_error {n A : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (scoreLower : (2:ℕ)^7348 ≤ (n^2+2*n)^4)
    (D : Finset ℕ) (sqf : ∀ d ∈ D, Squarefree d) (limit : ∀ d ∈ D,d<(2:ℕ)^742) :
    |halfTentRectangle n A D (rowPrimes n A) sieveSign rowMark| ≤ value 16827125 * rowVolume n :=
  row_error theta hn hA scoreLower D sieveSign sqf limit (fun d _ ↦ sieveSign_abs_le d)

/-- The actual retained level in the archived level file for prime bit 295. -/
abbrev rowLevel : ℕ := 2976

private theorem reserve_cutoff {d k : ℕ}
    (reserve : (4*d)^4 < (2:ℕ)^(4*(k+2))) : d < (2:ℕ)^k := by
  apply lt_of_not_ge
  intro hd
  have h := Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hd) 4
  have eq : (4 * (2:ℕ)^k)^4 = (2:ℕ)^(4*(k+2)) := by
    rw [show (4:ℕ) = 2^(2:ℕ) by decide,←pow_add,←pow_mul,Nat.add_comm 2 k,
      Nat.mul_comm (k+2) (2^2)]
  exact (not_le_of_gt reserve) (eq.symm.trans_le h)

/-- The last Rosser reserve, in the format of the upstream support theorem,
places every retained modulus below the row's modulus cutoff. -/
theorem modulus_limit_of_rosser_reserve {d : ℕ}
    (reserve : (4*d)^4 < (2:ℕ)^rowLevel) : d < (2:ℕ)^742 := by
  apply reserve_cutoff
  rw [show (4:ℕ)*(742+2)=rowLevel by decide]
  exact reserve

private def divisorMass (n A l : ℕ) : ℝ :=
  ∑ m ∈ SieveMass.halfInterval n A, if l ∣ m then halfTent n A m else 0

private def upperCofactor (n A p : ℕ) (D : Finset ℕ) : ℝ :=
  ∑ d ∈ D, sieveSign d * divisorMass n A (d*p)

/-- The exact main term of the signed upper sieve in the selected marked
row. The coefficient model is the finite reciprocal sum over the retained
moduli. -/
def rowModel (n A : ℕ) (D : Finset ℕ) : ℝ :=
  (halfRadius n:ℝ) * (∑ d ∈ D, sieveSign d/(d:ℝ)) *
    ∑ p ∈ rowPrimes n A, rowMark p/(p:ℝ)

private theorem row_expansion (n A : ℕ) (D : Finset ℕ) :
    (∑ p ∈ rowPrimes n A, rowMark p * upperCofactor n A p D) =
      rowModel n A D + halfTentRectangle n A D (rowPrimes n A) sieveSign rowMark := by
  unfold rowModel upperCofactor halfTentRectangle
  simp only [mul_sum,Finset.sum_mul]
  rw [sum_comm]
  conv_rhs =>
    enter [1]
    rw [sum_comm]
  simp only [divisorMass,halfTentDivisorDiscrepancy,SieveMass.halfInterval]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro p _
  push_cast
  ring

/-- A signed selector known to be a pointwise upper sieve. -/
def CoversRough (D : Finset ℕ) (z : ℝ) : Prop := by
  classical
  exact ∀ k : ℕ, (if SieveMass.Rough z k then (1:ℝ) else 0) ≤
    ∑ d ∈ D, if d ∣ k then sieveSign d else 0

private theorem cofactor_upper (n A p : ℕ) {D : Finset ℕ} {z : ℝ}
    (covers : CoversRough D z) :
    SieveMass.cofactorMass n A p z ≤ upperCofactor n A p D := by
  classical
  unfold upperCofactor divisorMass SieveMass.cofactorMass SieveMass.Survives
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro m _
  by_cases divides : p ∣ m
  · have h := mul_le_mul_of_nonneg_right (covers (m/p))
      (show 0 ≤ halfTent n A m by exact le_max_left _ _)
    rw [sum_mul] at h
    simp only [ite_mul,Nat.dvd_div_iff_mul_dvd divides, zero_mul,one_mul] at h
    simp only [divides,true_and]
    have step (d : ℕ) : (if p*d ∣ m then sieveSign d * halfTent n A m else 0) =
        sieveSign d * (if d*p ∣ m then halfTent n A m else 0) := by
      rw [Nat.mul_comm p d]
      split <;> simp
    exact h.trans_eq (sum_congr rfl fun d _ ↦ step d)
  · simp only [divides,false_and,ite_false]
    have vanish (d : ℕ) : ¬ d*p ∣ m := fun h ↦ divides ((dvd_mul_left p d).trans h)
    simp [vanish]

/-- The actual marked cofactor mass at this archive cell is bounded by the
signed reciprocal model and the checked fixed-point word. The Rosser
support reserve and pointwise upper-sieve property are explicit inputs. -/
theorem marked_row_le_model_add_error {n A : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (scoreLower : (2:ℕ)^7348 ≤ (n^2+2*n)^4)
    (D : Finset ℕ) (sqf : ∀ d ∈ D, Squarefree d)
    (reserve : ∀ d ∈ D, d≠1 → (4*d)^4 < (2:ℕ)^rowLevel)
    (covers : CoversRough D (boundary 742)) :
    (∑ p ∈ rowPrimes n A, rowMark p * SieveMass.cofactorMass n A p (boundary 742)) ≤
      rowModel n A D + value 16827125 * rowVolume n := by
  have limit (d : ℕ) (hd : d∈D) : d < (2:ℕ)^742 := by
    by_cases h : d=1
    · subst d
      exact pow_lt_pow_right₀ (by decide : 1<(2:ℕ)) (by decide : 0<742)
    · exact modulus_limit_of_rosser_reserve (reserve d hd h)
  have err := signed_row_error theta hn hA scoreLower D sqf limit
  calc
    _ ≤ ∑ p ∈ rowPrimes n A, rowMark p * upperCofactor n A p D :=
      sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (cofactor_upper n A p covers) (rowMark_bound hp).1
    _ = _ := row_expansion n A D
    _ ≤ _ := add_le_add_right ((le_abs_self _).trans err) _

private theorem boundary_mul_four (k : ℕ) : boundary (4*k) = ((2^k:ℕ):ℝ) := by
  unfold boundary
  push_cast
  rw [show (4:ℝ)*(k:ℝ)/4=(k:ℝ) by ring, Real.rpow_natCast]

private theorem rowPrime_mass_box {n A : ℕ} : rowPrimes n A ⊆ block 1180 1184 := by
  intro p hp
  obtain ⟨lo,hi⟩ := mem_Ico.mp (rowPrime_box n A hp)
  refine (mem_block (by decide) (by decide)).mpr ⟨rowPrime_prime hp,?_,?_⟩
  · rw [show 1180=4*295 by decide,boundary_mul_four]
    exact_mod_cast lo
  · rw [show 1184=4*296 by decide,boundary_mul_four,pow_succ,mul_comm (2^295:ℕ) 2]
    exact_mod_cast hi

private theorem rowMark_log {p : ℕ} (hp : p ∈ block 1180 1184) :
    rowMark p = 1 - Real.log p / Real.log (boundary 3626) := by
  obtain ⟨prime,_,hi⟩ := (mem_block (by decide) (by decide)).mp hp
  have lp : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have h := Real.log_le_log (Nat.cast_pos.mpr prime.pos) hi.le
  rw [boundary_log] at h
  push_cast at h
  have logp : Real.log (p:ℝ)/Real.log 2 ≤ (1184:ℝ)/4 := (div_le_iff₀ lp).mpr h
  have score_le : score p≤3626 := by
    rw [score,Real.logb]
    linarith only [logp]
  rw [rowMark,max_eq_right (sub_nonneg.mpr score_le),score,Real.logb,boundary_log]
  push_cast
  field_simp [lp.ne']
  <;> ring

/-- The front program's exact integer weighted-prime upper bound on this
cell. The checked analytic estimate supplies a slightly smaller word. -/
theorem row_mark_mass_le (theta : Theta4) (n A : ℕ) :
    (∑ p ∈ rowPrimes n A, rowMark p/(p:ℝ)) ≤ value 20066850880 := by
  have mass := rounded_weighted theta (Q:=unit) (a:=1180) (b:=1184) (Y:=3626)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have compare : weightedUpper unit 1180 1184 3626 ≤ 20066850880 := by decide
  have ub : (unit:ℝ)*(∑ p∈block 1180 1184,(1-Real.log p/Real.log (boundary 3626))/p)
      ≤ (20066850880:ℝ) := mass.trans (by exact_mod_cast compare)
  classical
  have subset_sum : (∑ p ∈ rowPrimes n A, rowMark p/(p:ℝ)) ≤
      ∑ p∈block 1180 1184,(1-Real.log p/Real.log (boundary 3626))/p := by
    calc
      _ ≤ ∑ p ∈ block 1180 1184, rowMark p/(p:ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg rowPrime_mass_box
        intro p _ _
        unfold rowMark
        positivity
      _ = _ := sum_congr rfl fun p hp ↦ by rw [rowMark_log hp]
  apply subset_sum.trans
  unfold value
  apply (le_div_iff₀ (by positivity : 0<(unit:ℝ))).mpr
  rwa [mul_comm]


end

end OppermannP2.BrunMarkedAdapter
