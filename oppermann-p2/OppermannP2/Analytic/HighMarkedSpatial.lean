import OppermannP2.Analytic.HighMarkedModesSound

/-! Spatial charge for all high-pilot marked-prime blocks. -/

namespace OppermannP2.HighMarkedSpatial

open Finset Real BrunBudget HighMarkedRosser HighMarkedModes HighMarkedModesSound
open LegendreP2.DyadicPrimeMass (Theta4 boundary)
open HalfTable (halfTableVolume quarterPrefix)
open BrunMarkedAdapter (sieveSign sieveSign_abs_le)
open private HighMarkedFirstRectangle.abs_weight from OppermannP2.Analytic.HighMarkedFirstRectangle

noncomputable section

set_option Elab.async false
set_option exponentiation.threshold 16384
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private def mark (i : ℕ) := FinePrimeMass.block (16*i) (16*(i+1))
private def moduli (i : ℕ) := upperModuli 1436 (HighMarkedHarmonic.level i)
private def bin (i r : ℕ) := (moduli i).filter (fun d => d.log2 = r)

private theorem prime_box {i : ℕ} (hi : i ∈ Ico 359 1745) : mark i ⊆ Ico (2^i) (2*2^i) := by
  intro p hp
  obtain ⟨h,_⟩ := mem_Ico.mp hi
  obtain ⟨_,lo,up⟩ := (FinePrimeMass.mem_block (by omega : 16<16*i)
    (by omega : 16*i≤16*(i+1))).mp hp
  have endpoint (k : ℕ) : FinePrimeMass.boundary (16*k) = (2:ℝ)^k := by
    rw [FinePrimeMass.boundary,←rpow_natCast]
    congr 1
    push_cast
    ring
  rw [endpoint] at lo
  rw [endpoint,pow_succ,mul_comm] at up
  exact mem_Ico.mpr ⟨by exact_mod_cast lo, by exact_mod_cast up⟩

private theorem modulus_box (i r : ℕ) : bin i r ⊆ Ico (2^r) (2*2^r) := by
  intro d hd
  obtain ⟨support,hr⟩ := mem_filter.mp hd
  have pos := (HighMarkedRosser.squarefree support).ne_zero
  rw [← hr]
  exact mem_Ico.mpr ⟨Nat.log2_self_le pos, by simpa [pow_succ,mul_comm] using (@Nat.lt_log2_self d)⟩

private theorem covered {i : ℕ} (hi : i ∈ Ico 359 1745)
    (d : ℕ) (hd : d ∈ moduli i) : d.log2 ∈ Icc 0 (last i) := by
  have cap : d < 2^(last i+1) := HighMarkedRosser.modulus_limit (row_data hi).1 hd
  have low := Nat.log2_self_le (HighMarkedRosser.squarefree hd).ne_zero
  have hlog := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (low.trans_lt cap)
  exact mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩

private def cost (n A i r : ℕ) : ℝ :=
  |halfTentRectangle n A (bin i r) (mark i) sieveSign (weight 7062)|/sqrt ((n:ℝ)^2+2*n)

private theorem tail_cell {n A i r : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^14368 ≤ (n^2+2*n)^4)
    (hi : i ∈ Ico 359 1745) (hr : r ∈ Icc (first i) (last i)) :
    cost n A i r ≤ value 3072*binaryPower (((r:ℝ)-last i)/2) := by
  let δ := ((r:ℝ)-last i)/2
  obtain ⟨hfirst,hlast⟩ := mem_Icc.mp hr
  have widen : value 2048*binaryPower δ ≤ value 3072*binaryPower δ :=
    mul_le_mul_of_nonneg_right (by norm_num [value,unit]) (binaryPower_pos _).le
  rcases (row_data hi).2.2 with prim6 | mod6 | prim7 | mod7
  · exact (d6_cell hn hA score hlast (Or.inl ⟨rfl,rfl,rfl⟩) prim6
      (bin i r) (mark i) _ _ (modulus_box i r) (prime_box hi)
      (fun d _ => sieveSign_abs_le d) (fun p _ => HighMarkedFirstRectangle.abs_weight p)).trans widen
  · unfold cost
    rw [swap n A]
    exact (d6_cell hn hA score hlast (Or.inr ⟨rfl,rfl,rfl⟩) mod6
      (mark i) (bin i r) _ _ (prime_box hi) (modulus_box i r)
      (fun p _ => HighMarkedFirstRectangle.abs_weight p) (fun d _ => sieveSign_abs_le d)).trans widen
  · let b := shift i (last i)
    have cell : cost n A i r ≤ BrunLedger.price true i r b 14368 (4/15) (4/3) :=
      d7_cell hn hA score prim7.1 (bin i r) (mark i) _ _ (modulus_box i r) (prime_box hi)
        (fun d _ => sieveSign_abs_le d) (fun p _ => HighMarkedFirstRectangle.abs_weight p)
    have endPt : BrunLedger.price true i (last i) b 14368 (4/15) (4/3) ≤ value 2048 :=
      d7_endpoint prim7
    have decay := BrunLedger.price_decay true (i := i) (b := b) (a := 14368) hlast
      (by simp) (4/15) (4/3)
    simp only [ite_true,one_mul] at decay
    refine (cell.trans (decay.trans ?_)).trans widen
    exact (mul_le_mul_of_nonneg_left endPt (binaryPower_pos δ).le).trans_eq (mul_comm _ _)
  · let b := shift (last i) i
    have admissible : b ≤ r := mod7.2.1.trans hfirst
    have cell : cost n A i r ≤ BrunLedger.price false i r b 14368 (4/15) (4/3) := by
      unfold cost
      rw [swap n A]
      exact d7_cell hn hA score admissible (mark i) (bin i r) _ _ (prime_box hi) (modulus_box i r)
        (fun p _ => HighMarkedFirstRectangle.abs_weight p) (fun d _ => sieveSign_abs_le d)
    have endPt : BrunLedger.price false i (last i) b 14368 (4/15) (4/3) ≤ value 2048 :=
      d7_endpoint mod7
    have decay := BrunLedger.price_decay false (i := i) (b := b) (a := 14368) hlast
      (fun _ => admissible) (4/15) (4/3)
    change BrunLedger.price false i r b 14368 (4/15) (4/3) ≤
      (3/2:ℝ)*binaryPower δ*BrunLedger.price false i (last i) b 14368 (4/15) (4/3) at decay
    refine cell.trans (decay.trans ?_)
    refine (mul_le_mul_of_nonneg_left endPt (by unfold binaryPower; positivity)).trans_eq ?_
    unfold value
    ring

private theorem normalized {n A i : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^14368 ≤ (n^2+2*n)^4)
    (hi : i ∈ Ico 359 1745) :
    |halfTentRectangle n A (moduli i) (mark i) sieveSign (weight 7062)| /
      sqrt ((n:ℝ)^2+2*n) ≤ value 13704 := by
  let S := sqrt ((n:ℝ)^2+2*n)
  have part := BrunLedger.modulus_partition n A (moduli i) (mark i)
    (Icc 0 (last i)) sieveSign (weight 7062) (covered hi)
  change (∑ r ∈ Icc 0 (last i), halfTentRectangle n A (bin i r) (mark i) sieveSign (weight 7062)) = _ at part
  have hpref : ∑ r ∈ Ico 0 (first i), cost n A i r ≤ (first i:ℝ)*value 1 := by
    calc
      _ ≤ ∑ _r ∈ Ico 0 (first i), value 1 := by
        apply sum_le_sum
        intro r hr
        exact BrunLedger.early_modulus_cell hn (early (mem_Ico.mp hr).2) score
          (bin i r) (mark i) _ _ (modulus_box i r) (prime_box hi)
          (fun d _ => sieveSign_abs_le d) (fun p _ => HighMarkedFirstRectangle.abs_weight p)
      _ = _ := by simp
  have htail : ∑ r ∈ Icc (first i) (last i), cost n A i r ≤ value 3072*4 := by
    calc
      _ ≤ value 3072*(∑ r ∈ Icc (first i) (last i), binaryPower (((r:ℝ)-last i)/2)) := by
        rw [mul_sum]
        exact sum_le_sum (fun r hr => tail_cell hn hA score hi hr)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (BrunLedger.geometric_modulus_sum (row_data hi).2.1) (value_nonneg _)
  have all : Icc 0 (last i) = Ico 0 (last i+1) := by
    ext r
    simp only [mem_Icc,mem_Ico]
    omega
  have tail : Icc (first i) (last i) = Ico (first i) (last i+1) := by
    ext r
    simp only [mem_Icc,mem_Ico]
    omega
  have count : (first i:ℝ) ≤ 1416 := by exact_mod_cast first_cap hi
  rw [←part]
  calc
    _ ≤ (∑ r ∈ Icc 0 (last i), |halfTentRectangle n A (bin i r) (mark i) sieveSign (weight 7062)|)/S :=
      div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (sqrt_nonneg _)
    _ = ∑ r ∈ Icc 0 (last i), cost n A i r := by rw [Finset.sum_div]; rfl
    _ = (∑ r ∈ Ico 0 (first i), cost n A i r) + ∑ r ∈ Icc (first i) (last i), cost n A i r := by
      rw [all,tail]
      exact (Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by have := (row_data hi).2.1; omega)).symm
    _ ≤ (first i:ℝ)*value 1+value 3072*4 := add_le_add hpref htail
    _ ≤ value 13704 := by
      have h := mul_le_mul_of_nonneg_right count (value_nonneg 1)
      exact (add_le_add h (le_refl (value 3072*4))).trans (by norm_num [value,unit] :
        (1416:ℝ)*value 1+value 3072*4 ≤ value 13704)

/-- All actual prime blocks of the high pilot satisfy the same error word. -/
theorem spatial (theta : Theta4) {n A i : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^14368 ≤ (n^2+2*n)^4)
    (hi : i ∈ Ico 359 1745) :
    |halfTentRectangle n A (upperModuli 1436 (HighMarkedHarmonic.level i))
        (FinePrimeMass.block (16*i) (16*(i+1))) sieveSign (weight 7062)|
      ≤ value 12210264*halfTableVolume n 1436 := by
  let S := sqrt ((n:ℝ)^2+2*n)
  have sp : 0<S := by
    apply Real.sqrt_pos.mpr
    have : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    positivity
  have vp : 0 ≤ halfTableVolume n 1436 := by
    unfold halfTableVolume
    exact mul_nonneg (Nat.cast_nonneg _) (LegendreP2.BlockSieve.V_pos
      (fun _ h => (HalfTable.mem_quarterPrefix.mp h).1)).le
  have same : Volume.sievePrimes (boundary 1436) = quarterPrefix 1436 := by
    ext p
    exact Volume.mem_sievePrimes.trans HalfTable.mem_quarterPrefix.symm
  have norm0 := ExplicitPrimeEstimates.half_normalization theta hn (by decide : 88≤1436)
  change sqrt ((n^2+2*n:ℕ):ℝ) ≤ (31:ℝ)/50*1436*((halfRadius n:ℝ)*
    LegendreP2.BlockSieve.V (Volume.sievePrimes (boundary 1436))) at norm0
  rw [same] at norm0
  push_cast at norm0
  change S ≤ (31:ℝ)/50*1436*halfTableVolume n 1436 at norm0
  change |halfTentRectangle n A (moduli i) (mark i) sieveSign (weight 7062)| ≤ _
  calc
    _ ≤ value 13704*S := (div_le_iff₀ sp).mp (normalized (n:=n) (A:=A) (i:=i) hn hA score hi)
    _ ≤ value 13704*((31:ℝ)/50*1436*halfTableVolume n 1436) :=
      mul_le_mul_of_nonneg_left norm0 (value_nonneg _)
    _ ≤ _ := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num [value,unit] :
        value 13704*((31:ℝ)/50*1436) ≤ value 12210264) vp

/-- Summing the full marked ledger now requires only the harmonic replay. -/
theorem analytic_marks (theta : Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    {n A : ℕ} (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (score : (2:ℕ)^14368 ≤ (n^2+2*n)^4) :
    (unit:ℝ)*DyadicBandNoPairs.markMass n A 1436 6980 ≤
      ((16923425904+∑ i ∈ Ico 359 1745, HighMarkedHarmonic.mainWord i:ℕ):ℝ)*
        7062*halfTableVolume n 1436 := by
  have h := HighMarkedHarmonic.analytic_marks_of_spatial theta root (n:=n) (A:=A) (fun _ => 12210264)
    (fun _ hi => spatial theta hn hA score hi)
  let rows := Ico 359 1745
  let main := ∑ i ∈ rows, HighMarkedHarmonic.mainWord i
  have split : (∑ i ∈ rows, (HighMarkedHarmonic.mainWord i+12210264)) =
      main + ∑ _i ∈ rows, (12210264:ℕ) := Finset.sum_add_distrib
  have bill : (∑ _i ∈ rows, (12210264:ℕ)) = 16923425904 := uniform_bill
  have priced : (∑ i ∈ rows, (HighMarkedHarmonic.mainWord i+12210264)) = 16923425904+main :=
    split.trans ((congrArg (main+·) bill).trans (Nat.add_comm main _))
  exact h.trans_eq (congrArg (fun k : ℕ => (k:ℝ)*7062*halfTableVolume n 1436) priced)

end
end OppermannP2.HighMarkedSpatial
