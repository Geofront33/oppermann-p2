import OppermannP2.Analytic.HighMarkedHarmonic
import OppermannP2.Analytic.BrunD6Budget
import OppermannP2.Analytic.BrunLedger

/-! The first marked block of the original high D9 choices. At these
heights the D6 bound works over the complete modulus prefix, even with
the trivial axis cardinality bounds. -/

namespace OppermannP2.HighMarkedFirstRectangle

open Finset Real BrunBudget HighMarkedRosser
open LegendreP2.DyadicPrimeMass (Theta4 boundary)
open HalfTable (halfTableVolume quarterPrefix)
open BrunMarkedAdapter (sieveSign)

noncomputable section

set_option maxRecDepth 15000
set_option exponentiation.threshold 2048

private abbrev first : Finset ℕ := FinePrimeMass.block (16*359) (16*360)
private abbrev allModuli : Finset ℕ := upperModuli 1436 6284
private def bin (r : ℕ) : Finset ℕ := allModuli.filter (fun d => d.log2 = r)

private theorem prime_box : first ⊆ Ico (2^359) (2*2^359) := by
  intro p hp
  have limits := (FinePrimeMass.mem_block (by decide : 16<16*359)
    (by decide : 16*359≤16*360)).mp hp
  have endpoint (k : ℕ) : FinePrimeMass.boundary (16*k) = (2:ℝ)^k := by
    rw [FinePrimeMass.boundary,←rpow_natCast]
    congr 1
    push_cast
    ring
  rw [endpoint,endpoint,show (2:ℝ)^360 = 2*2^359 by rw [show 360=359+1 by decide,pow_succ,mul_comm]] at limits
  exact mem_Ico.mpr ⟨by exact_mod_cast limits.2.1, by exact_mod_cast limits.2.2⟩

private theorem modulus_box (r : ℕ) : bin r ⊆ Ico (2^r) (2*2^r) := by
  intro d hd
  obtain ⟨inSupport,hr⟩ := mem_filter.mp hd
  have positive : 0<d := Nat.pos_of_ne_zero (squarefree inSupport).ne_zero
  rw [← hr]
  exact mem_Ico.mpr ⟨Nat.log2_self_le positive.ne', by simpa [pow_succ,mul_comm] using (@Nat.lt_log2_self d)⟩

private theorem covered (d : ℕ) (hd : d ∈ allModuli) : d.log2 ∈ Icc 0 1568 := by
  have cap : d < 2^1569 := modulus_limit (by decide : 9 ≤ 6284) hd
  have pos : 0<d := Nat.pos_of_ne_zero (squarefree hd).ne_zero
  have lower := Nat.log2_self_le pos.ne'
  have hlog := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (lower.trans_lt cap)
  exact mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩

private theorem abs_weight (p : ℕ) : |weight 7062 p| ≤ 1 := by
  unfold weight
  rw [abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (by norm_num)).mpr
  simp only [one_mul]
  apply max_le (by norm_num)
  have sp : 0 ≤ SievePointwise.score p := by
    by_cases h : p=0
    · simp [h,SievePointwise.score]
    · unfold SievePointwise.score
      exact mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num)
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))
  linarith

private theorem trivial_count {B : Finset ℕ} {r : ℕ}
    (box : B ⊆ Ico (2^r) (2*2^r)) : (B.card:ℝ) ≤ 1*((2^r:ℕ):ℝ) := by
  have cap := card_le_card box
  rw [Nat.card_Ico,show 2*2^r-2^r=(2:ℕ)^r by omega] at cap
  simpa only [one_mul] using (Nat.cast_le.mpr cap : (B.card:ℝ) ≤ ((2^r:ℕ):ℝ))

private theorem binary_cap {x dx k : ℝ} (e : x ≤ dx+k) :
    binaryPower x ≤ binaryPower dx * binaryPower k := by
  rw [binaryPower,binaryPower,binaryPower,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) e

private theorem binary_neg (k : ℕ) : binaryPower (-(k:ℝ)) = (1:ℝ)/2^k := by
  rw [binaryPower,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast,one_div]

private theorem one_cell {n A r : ℕ} (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (score : (2:ℕ)^14364 ≤ (n^2+2*n)^4) (hr : r ≤ 1568) :
    |halfTentRectangle n A (bin r) first sieveSign (weight 7062)| /
      sqrt ((n:ℝ)^2+2*n) ≤ (value 1/8)*binaryPower (((r:ℝ)-1568)/2) := by
  let δ := ((r:ℝ)-1568)/2
  have rc : (r:ℝ) ≤ 1568 := Nat.cast_le.mpr hr
  have a0 : (((diagonalNumerator 359 r 359 14364):ℤ):ℝ)/8 ≤ δ + (-(48:ℕ):ℝ) := by
    unfold δ diagonalNumerator
    push_cast
    linarith
  have a1 : (((positiveNumerator 359 r 359 14364):ℤ):ℝ)/32 ≤ δ + (-(60:ℕ):ℝ) := by
    unfold δ positiveNumerator
    push_cast
    linarith
  have a2 : (((negativeNumerator 359 r 359 14364):ℤ):ℝ)/32 ≤ δ + (-(60:ℕ):ℝ) := by
    unfold δ negativeNumerator
    push_cast
    linarith
  have raw := BrunD6Budget.normalized (a := 14364) hn hA score (bin r) first sieveSign
    (weight 7062) (modulus_box r) prime_box (fun d _ => BrunMarkedAdapter.sieveSign_abs_le d) (fun p _ => abs_weight p)
    (show 0 ≤ (1:ℝ) by norm_num) (show 0 ≤ (1:ℝ) by norm_num)
    (trivial_count (modulus_box r)) (trivial_count prime_box)
  simp only [mul_one, Real.sqrt_one, Real.one_rpow, one_mul] at raw
  refine raw.trans ((add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (binary_cap a0) (by norm_num : (0:ℝ)≤2.55))
    (mul_le_mul_of_nonneg_left (binary_cap a1) (by norm_num : (0:ℝ)≤6.60)))
    (mul_le_mul_of_nonneg_left (binary_cap a2) (by norm_num : (0:ℝ)≤27.82))).trans ?_)
  rw [binary_neg 48,binary_neg 60]
  change _ ≤ (value 1/8)*binaryPower δ
  calc
    _ = (2.55*((1:ℝ)/2^48)+(6.60+27.82)*(1/2^60))*binaryPower δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [value,unit]) (binaryPower_pos _).le

/-- The actual first analytic mark has spatial word at most 446 for
both halves at every high-pilot height starting at 3591. -/
theorem spatial (theta : Theta4) {n A : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^14364 ≤ (n^2+2*n)^4) :
    |halfTentRectangle n A allModuli first sieveSign (weight 7062)|
      ≤ value 446*halfTableVolume n 1436 := by
  let S := sqrt ((n:ℝ)^2+2*n)
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have sp : 0<S := Real.sqrt_pos.mpr (by positivity)
  have sum_rect := BrunLedger.modulus_partition n A allModuli first (Icc 0 1568) sieveSign (weight 7062) covered
  change (∑ r ∈ Icc 0 1568, halfTentRectangle n A (bin r) first sieveSign (weight 7062)) = _ at sum_rect
  have error : |halfTentRectangle n A allModuli first sieveSign (weight 7062)|/S ≤ (value 1)/2 := by
    rw [←sum_rect]
    calc
      _ ≤ (∑ r ∈ Icc 0 1568, |halfTentRectangle n A (bin r) first sieveSign (weight 7062)|)/S :=
        div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) sp.le
      _ ≤ (value 1/8)*∑ r ∈ Icc (0:ℕ) 1568, binaryPower (((r:ℝ)-1568)/2) := by
        rw [Finset.sum_div,Finset.mul_sum]
        exact sum_le_sum (fun r hr => one_cell hn hA score (mem_Icc.mp hr).2)
      _ ≤ _ := (mul_le_mul_of_nonneg_left
        (BrunLedger.geometric_modulus_sum (by decide : (0:ℕ) ≤ 1568))
        (by unfold value; positivity : 0 ≤ value 1 / 8)).trans_eq (by ring)
  have same : Volume.sievePrimes (boundary 1436) = quarterPrefix 1436 := by
    ext p
    exact Volume.mem_sievePrimes.trans HalfTable.mem_quarterPrefix.symm
  have norm := ExplicitPrimeEstimates.half_normalization theta hn (by decide : 88≤1436)
  change sqrt ((n^2+2*n:ℕ):ℝ) ≤ (31:ℝ)/50*1436*((halfRadius n:ℝ)*
    LegendreP2.BlockSieve.V (Volume.sievePrimes (boundary 1436))) at norm
  rw [same] at norm
  push_cast at norm
  change S ≤ (31:ℝ)/50*1436*halfTableVolume n 1436 at norm
  have vp : 0 ≤ halfTableVolume n 1436 := by
    unfold halfTableVolume
    exact mul_nonneg (Nat.cast_nonneg _) (LegendreP2.BlockSieve.V_pos
      (fun _ h => (HalfTable.mem_quarterPrefix.mp h).1)).le
  calc
    _ ≤ (value 1/2)*S := (div_le_iff₀ sp).mp error
    _ ≤ (value 1/2)*((31:ℝ)/50*1436*halfTableVolume n 1436) :=
      mul_le_mul_of_nonneg_left norm (by unfold value; positivity)
    _ ≤ _ := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num [value,unit]) vp

theorem first_mark (theta : Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    {n A : ℕ} (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (score : (2:ℕ)^14364 ≤ (n^2+2*n)^4) :
    (unit:ℝ)*(∑ p ∈ first, max 0 ((7062:ℝ)-SievePointwise.score p)*
      SieveMass.cofactorMass n A p (boundary 1436)) ≤
      (19662382141:ℝ)*7062*halfTableVolume n 1436 := by
  have h := HighMarkedHarmonic.one_mark theta root (n := n) (A := A) (i := 359) (spatial := 446)
    (by decide : 359 ∈ Ico 359 1745) (by
      rw [HighMarkedHarmonic.first_level]
      exact spatial theta hn hA score)
  rw [HighMarkedHarmonic.first_main] at h
  exact h

end
end OppermannP2.HighMarkedFirstRectangle
