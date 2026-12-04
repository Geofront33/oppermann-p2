import OppermannP2.Analytic.WeightedMarkedRectangle

/-! Direct density-sensitive D5 with the actual half radius and the
prime-axis linear weight. -/

namespace OppermannP2.WeightedMarkedD5

open Finset Real BrunBudget WeightedAxisNorms WeightedMarkedRectangle
open LegendreP2.DyadicPrimeMass (Theta4)
open private BrunBudget.score_to_sqrt BrunBudget.binaryPower_nat BrunBudget.binaryPower_sub from OppermannP2.Analytic.BrunBudgetGeometry
open private WeightedMarkedRectangle.prime_count_word from OppermannP2.Analytic.WeightedMarkedRectangle

noncomputable section

def exponentNumerator (a i r : ℕ) : ℤ := 8*((i:ℤ)+r)-a

def word (i rho lin quad : ℕ) : ℕ :=
  productWord (productWord (primeWord i) rho) (min lin (scaleWord quad 152 99))

private theorem direct_weight_bound {n A T P : ℕ} (hn : 1999 ≤ n)
    (tPos : 0<T) (pPos : 0<P) (D B : Finset ℕ) (c w : ℕ → ℝ)
    (dbox : D ⊆ Ico T (2*T)) (bbox : B ⊆ Ico P (2*P))
    (cd : ∀ d ∈ D, |c d| ≤ 1) (wb : ∀ p ∈ B, |w p| ≤ 1) :
    |halfTentRectangle n A D B c w| ≤ (D.card:ℝ)*B.card ∧
    |halfTentRectangle n A D B c w| ≤
      (D.card:ℝ)*((P:ℝ)*T/(halfRadius n:ℝ))*(∑ p ∈ B, highLin P p) := by
  have rad : (0:ℝ) < halfRadius n := Nat.cast_pos.mpr (by unfold halfRadius; omega)
  have pr : (0:ℝ) < P := Nat.cast_pos.mpr pPos
  have data (d p : ℕ) (hd : d ∈ D) (hp : p ∈ B) :
      |c d*w p*halfTentDivisorDiscrepancy n A (d*p)| ≤ 1 ∧
      |c d*w p*halfTentDivisorDiscrepancy n A (d*p)| ≤ (P:ℝ)*T/(halfRadius n:ℝ)*highLin P p := by
    have dposit := tPos.trans_le (mem_Ico.mp (dbox hd)).1
    have pposit := pPos.trans_le (mem_Ico.mp (bbox hp)).1
    have geom := halfTent_discrepancy_bound (n := n) (A := A) (by omega) (Nat.mul_pos dposit pposit)
    change |halfTentDivisorDiscrepancy n A (d*p)| ≤ min 1 (((d*p:ℕ):ℝ)/(4*(halfRadius n:ℝ))) at geom
    have norms : |c d| * |w p| ≤ 1 := by
      exact (mul_le_mul (cd d hd) (wb p hp) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    simp only [abs_mul]
    have transport := mul_le_of_le_one_left (abs_nonneg (halfTentDivisorDiscrepancy n A (d*p))) norms
    refine ⟨transport.trans (geom.trans (min_le_left _ _)),transport.trans (geom.trans ((min_le_right _ _).trans ?_))⟩
    rw [Nat.cast_mul]
    have dmax : (d:ℝ) ≤ 2*(T:ℝ) := by exact_mod_cast (mem_Ico.mp (dbox hd)).2.le
    calc
      _ ≤ 2*(T:ℝ)*p/(4*(halfRadius n:ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right dmax (Nat.cast_nonneg _)) (by positivity)
      _ = _ := by unfold highLin; field_simp [rad.ne',pr.ne']; ring
  have tri : |halfTentRectangle n A D B c w| ≤
      ∑ d ∈ D, ∑ p ∈ B, |c d*w p*halfTentDivisorDiscrepancy n A (d*p)| := by
    unfold halfTentRectangle
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d _ => abs_sum_le_sum_abs _ _)
  constructor
  · refine tri.trans ((sum_le_sum fun d hd => sum_le_sum fun p hp => (data d p hd hp).1).trans_eq ?_)
    simp
  · refine tri.trans ((sum_le_sum fun d hd => sum_le_sum fun p hp => (data d p hd hp).2).trans_eq ?_)
    simp only [←mul_sum,sum_const,nsmul_eq_mul]
    ring

theorem word_sound (theta : Theta4) {n A a i r rho lin quad : ℕ} (hn : 1999 ≤ n)
    (height : (2:ℕ)^a ≤ (n^2+2*n)^4) (hi : 47 ≤ i)
    (P D : Finset ℕ) (w c : ℕ → ℝ)
    (primeBox : P ⊆ Ico (2^i) (2*2^i)) (modBox : D ⊆ Ico (2^r) (2*2^r))
    (primes : ∀ p ∈ P,p.Prime) (hw : ∀ p ∈ P,|w p| ≤ 1) (hc : ∀ d ∈ D,|c d| ≤ 1)
    (count : (D.card:ℝ) ≤ value rho*((2^r:ℕ):ℝ))
    (linearPower : PowerWord (exponentNumerator a i r) 8 lin)
    (quadraticPower : PowerWord (exponentNumerator a i r) 4 quad) :
    |halfTentRectangle n A D P c w|/sqrt ((n:ℝ)^2+2*n) ≤ value (word i rho lin quad) := by
  let S := sqrt ((n:ℝ)^2+2*n)
  let U := binaryPower ((a:ℝ)/8)
  let T : ℝ := ((2^r:ℕ):ℝ)
  let B : ℝ := ((2^i:ℕ):ℝ)
  let R : ℝ := halfRadius n
  let α := value (primeWord i)
  let β := value rho
  have hnPos : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
  have SPos : 0<S := by dsimp [S]; positivity
  have UPos : 0<U := binaryPower_pos _
  have RU : U≤S := BrunBudget.score_to_sqrt n a height
  have RPos : 0<R := by dsimp [R,halfRadius]; exact Nat.cast_pos.mpr (by omega)
  have normalization : (99:ℝ)/200 * S ≤ R := by
    have exactR := halfRadius_lower hn
    have realBound : (999:ℝ)*((n:ℝ)+1) ≤ 2000*R := by
      dsimp [R]
      exact_mod_cast exactR
    have sqrtB : S≤(n:ℝ)+1 := by
      apply (sqrt_le_left (by positivity)).mpr
      nlinarith
    linarith only [realBound,sqrtB,hnPos]
  have den : (99:ℝ)/200*U^2 ≤ R*S := by
    have c := mul_le_mul_of_nonneg_left (mul_le_mul RU RU UPos.le SPos.le) (by norm_num : (0:ℝ)≤99/200)
    have d := mul_le_mul_of_nonneg_right normalization SPos.le
    nlinarith only [c,d]
  have L : B*T/U = binaryPower (((exponentNumerator a i r:ℤ):ℝ)/8) := by
    dsimp [B,T,U]
    rw [BrunBudget.binaryPower_nat,BrunBudget.binaryPower_nat]
    rw [show binaryPower (i:ℝ)*binaryPower (r:ℝ) = binaryPower ((i:ℝ)+r) by
      exact (Real.rpow_add (by norm_num) _ _).symm,←BrunBudget.binaryPower_sub]
    congr 1
    unfold exponentNumerator
    push_cast
    ring
  have Q : (B*T)^2/U^2 = binaryPower (((exponentNumerator a i r:ℤ):ℝ)/4) := by
    rw [←div_pow,L]
    unfold binaryPower
    rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    congr 1
    ring
  obtain ⟨simple,weighted⟩ := direct_weight_bound hn
    (by positivity : 0<(2:ℕ)^r) (by positivity : 0<(2:ℕ)^i) D P c w modBox primeBox hc hw
  have nnA : 0≤α := by dsimp [α,value]; positivity
  have nnB : 0≤β := by dsimp [β,value]; positivity
  have countP : (P.card:ℝ) ≤ α*B := WeightedMarkedRectangle.prime_count_word theta hi primeBox primes
  have linP : (∑ p ∈ P, highLin B p) ≤ 0.76*α*B := by
    have p := (prime_norms theta hi primeBox primes).2.2
    have frac : 1.001/(0.69*(i:ℝ)) ≤ α := by
      dsimp [α,primeWord]
      have eq : 1.001/(0.69*(i:ℝ)) = (1001:ℝ)/((690*i:ℕ):ℝ) := by push_cast; ring
      rw [eq]
      exact fractionWord_sound 1001 (690*i) (by omega)
    exact p.trans (by gcongr)
  let X := |halfTentRectangle n A D P c w|/S
  have linear : X ≤ α*β*value lin := by
    have h := simple.trans (mul_le_mul count countP (Nat.cast_nonneg _) (by positivity))
    calc
      _ ≤ (β*T*(α*B))/S := div_le_div_of_nonneg_right h SPos.le
      _ ≤ (β*T*(α*B))/U := div_le_div_of_nonneg_left (by positivity) UPos RU
      _ = α*β*(B*T/U) := by ring
      _ ≤ _ := by rw [L]; gcongr; exact powerWord_sound (by decide) linearPower
  have quadratic : X ≤ α*β*value (scaleWord quad 152 99) := by
    have h := weighted.trans (mul_le_mul (mul_le_mul_of_nonneg_right count (by positivity)) linP
      (sum_nonneg fun p hp=>div_nonneg (Nat.cast_nonneg _) (by positivity)) (by positivity))
    calc
      _ ≤ (β*T*(B*T/R)*(0.76*α*B))/S := div_le_div_of_nonneg_right h SPos.le
      _ = ((0.76:ℝ)*α*β*(B*T)^2)/(R*S) := by ring
      _ ≤ ((0.76:ℝ)*α*β*(B*T)^2)/(99/200*U^2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) den
      _ = α*β*((152/99:ℝ)*((B*T)^2/U^2)) := by ring
      _ ≤ _ := by
        rw [Q]
        gcongr
        exact (mul_le_mul_of_nonneg_left (powerWord_sound (by decide) quadraticPower) (by norm_num)).trans
          (scaleWord_sound quad 152 99 (by decide))
  unfold word
  have price : X ≤ α*β*value (min lin (scaleWord quad 152 99)) := by
    rcases le_total lin (scaleWord quad 152 99) with h | h
    · simpa only [min_eq_left h] using linear
    · simpa only [min_eq_right h] using quadratic
  exact price.trans ((mul_le_mul_of_nonneg_right (productWord_sound _ _) (by unfold value; positivity)).trans
    (productWord_sound _ _))

end
end OppermannP2.WeightedMarkedD5
