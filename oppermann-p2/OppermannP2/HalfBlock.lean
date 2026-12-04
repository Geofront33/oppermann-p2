import LegendreP2.BlockSieve
import OppermannP2.SieveMass

/-! The D3 block update for the actual Oppermann tent. The weighted
Bonferroni proof is adapted from LegendreP2.BlockSieve (Apache-2.0). -/

namespace OppermannP2.HalfBlock
open Finset LegendreP2 LegendreP2.BlockSieve

noncomputable section

def raw (n left d : ℕ) (P : Finset ℕ) : ℝ := by
  classical
  exact ∑ m ∈ SieveMass.halfInterval n left, if Survives P d m then halfTent n left m else 0

def T (n left d : ℕ) (P : Finset ℕ) : ℝ :=
  (d : ℝ) / halfRadius n * raw n left d P

theorem raw_primesBelow (n left d : ℕ) (z : ℝ) :
    raw n left d (Nat.primesBelow ⌈z⌉₊) = SieveMass.cofactorMass n left d z := by
  classical
  have primeWindow (p : ℕ) : p ∈ Nat.primesBelow ⌈z⌉₊ ↔ p.Prime ∧ (p : ℝ) < z := by
    simp [Nat.primesBelow, Nat.lt_ceil, and_comm]
  have rough {m : ℕ} : BlockSieve.Rough (Nat.primesBelow ⌈z⌉₊) m ↔
      SieveMass.Rough z m := by
    constructor
    · intro h p pr div
      exact le_of_not_gt (fun lt => h p ((primeWindow p).mpr ⟨pr, lt⟩) div)
    · intro h p hp div
      obtain ⟨pr, lt⟩ := (primeWindow p).mp hp
      exact (not_le_of_gt lt) (h p pr div)
  unfold raw SieveMass.cofactorMass
  apply Finset.sum_congr rfl
  intro m _
  exact if_congr (and_congr_right' rough) rfl rfl

private theorem rough_divisor {P B S : Finset ℕ} (hPB : Disjoint P B)
    (hs : S ⊆ B) (hP : ∀ p ∈ P, p.Prime) (hB : ∀ p ∈ B, p.Prime) :
    Rough P (divisor S) := by
  intro p hp
  have hc : Nat.Coprime p (divisor S) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact (Nat.coprime_primes (hP _ hp) (hB _ (hs hq))).mpr
      (fun he => (Finset.disjoint_left.mp hPB hp) (he ▸ hs hq))
  exact (hP _ hp).coprime_iff_not_dvd.mp hc

/-- The i-th actual inclusion-exclusion layer issued by a whole prime block. -/
def layer (n left d : ℕ) (P B : Finset ℕ) (i : ℕ) :=
  ∑ S ∈ B.powersetCard i, raw n left (d * divisor S) P

theorem layer_eq_count (n left d i : ℕ) {P B : Finset ℕ} (hd : 0 < d) (hPB : Disjoint P B)
    (hP : ∀ p ∈ P, p.Prime) (hB : ∀ p ∈ B, p.Prime) :
    layer n left d P B i = ∑ m ∈ SieveMass.halfInterval n left,
      @ite ℝ (Survives P d m) (Classical.propDecidable _)
        (halfTent n left m * primeSubsetCount B (m/d) i) 0 := by
  classical
  unfold layer raw
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  have term (S : Finset ℕ) (hs : S ∈ B.powersetCard i) := by
    have sub := (Finset.mem_powersetCard.mp hs).1
    have pos : 0 < divisor S := Finset.prod_pos fun p hp => (hB p (sub hp)).pos
    exact survives_mul (m := m) hd pos hP (rough_divisor hPB sub hP hB)
  by_cases h : Survives P d m
  · simp only [ite_eq_left h, primeSubsetCount]
    rw [Finset.natCast_card_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hs
    have he := term S hs
    by_cases hc : divisor S ∣ m/d
    · have hg := he.mpr ⟨h,hc⟩
      change (if Survives P (d * divisor S) m then _ else _) = _ * (if divisor S ∣ m/d then _ else _)
      simp [hc,hg]
    · have hg : ¬Survives P (d*divisor S) m := fun hh => hc (he.mp hh).2
      change (if Survives P (d * divisor S) m then _ else _) = _ * (if divisor S ∣ m/d then _ else _)
      simp [hc,hg]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun S hs => ite_eq_right (fun h' => h ((term S hs).mp h').1)

private theorem no_dividing_prime (B : Finset ℕ) (k : ℕ) :
    (B.filter fun p => p ∣ k).card = 0 ↔ Rough B k := by
  classical
  simp [Rough, Finset.filter_eq_empty_iff]

private theorem rough_union {P B : Finset ℕ} {k : ℕ} :
    Rough (P∪B) k ↔ Rough P k ∧ Rough B k := by
  simp only [Rough, Finset.mem_union]
  aesop

/-- The manuscript's compensated, one-sided truncation for the actual
weighted interval. For an even cutoff this is an upper sieve; an odd
cutoff gives a lower sieve. K bounds actual divisors only. -/
theorem weighted_bonferroni (n left d j K : ℕ) {P B : Finset ℕ} (hd : 0 < d)
    (hPB : Disjoint P B) (hP : ∀ p ∈ P, p.Prime) (hB : ∀ p ∈ B, p.Prime)
    (hK : 0 < K)
    (hcap : ∀ m ∈ SieveMass.halfInterval n left, Survives P d m →
      (B.filter fun p => p ∣ m/d).card ≤ K) :
    ((j+1:ℕ):ℝ)/K * layer n left d P B (j+1) ≤
      (-1:ℝ)^j * ((∑ i ∈ Finset.range (j+1), (-1:ℝ)^i * layer n left d P B i) -
        raw n left d (P∪B)) := by
  classical
  simp_rw [layer_eq_count n left d _ hd hPB hP hB]
  unfold raw
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  by_cases hs : Survives P d m
  · have hu : Survives (P∪B) d m ↔ (B.filter fun p => p ∣ m/d).card = 0 := by
      rw [no_dividing_prime]
      exact ⟨fun h => (rough_union.mp h.2).2, fun h => ⟨hs.1,rough_union.mpr ⟨hs.2,h⟩⟩⟩
    simp only [ite_eq_left hs, hu]
    have h := primeSubsetCount_omitted_term B (m/d) j K hB hK (hcap m hm hs)
    have hw : 0 ≤ halfTent n left m :=
      le_max_left ..
    have h' := mul_le_mul_of_nonneg_left h hw
    have pull : ∀ i ∈ Finset.range (j+1),
        (-1:ℝ)^i * (halfTent n left m * primeSubsetCount B (m/d) i) =
        halfTent n left m * ((-1:ℝ)^i * primeSubsetCount B (m/d) i) := by
      intros; ring
    rw [Finset.sum_congr rfl pull, ← Finset.mul_sum]
    split_ifs at h' ⊢ <;> linarith only [h']
  · have hu : ¬Survives (P∪B) d m := fun h => hs ⟨h.1,(rough_union.mp h.2).1⟩
    simp [hs,hu]


private theorem signed_layer_bound (n left d i j : ℕ) {P B : Finset ℕ} {e : ℝ}
    (hB : ∀ p ∈ B, p.Prime)
    (old : ∀ U ∈ B.powersetCard i,
      (-1:ℝ)^j * (-1:ℝ)^i * (T n left (d*divisor U) P - V P) ≤ V P * e) :
    (-1:ℝ)^j * (-1:ℝ)^i * ((d:ℝ)/halfRadius n * layer n left d P B i - V P * coeff B i)
      ≤ V P * (coeff B i * e) := by
  classical
  unfold layer coeff
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro U hU
  have hD : 0 < divisor U := Finset.prod_pos fun p hp => (hB _ ((mem_powersetCard.mp hU).1 hp)).pos
  have hd' : (divisor U:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have ho := mul_le_mul_of_nonneg_right (old U hU) (inv_nonneg.mpr (Nat.cast_nonneg (divisor U) (α := ℝ)))
  simp only [T,Nat.cast_mul] at ho
  convert! ho using 1 <;> field_simp [hd']

private theorem weighted_update_algebra {j : ℕ} {t v w c : ℝ} {f a e : ℕ → ℝ} (hv : 0 ≤ v)
    (hc : 0 ≤ c)
    (hcount : c * f (j+1) ≤ (-1:ℝ)^j * ((∑ i ∈ range (j+1), (-1:ℝ)^i * f i) - t))
    (hmodel : (-1:ℝ)^j * ((∑ i ∈ range (j+1), (-1:ℝ)^i * a i) - w) ≤ a (j+1))
    (he : ∀ i ≤ j+1, (-1:ℝ)^j * (-1:ℝ)^i * (f i - v*a i) ≤ v*(a i*e i)) :
    (-1:ℝ)^j*(t-v*w) ≤ v*((∑ i ∈ range (j+1), a i*e i)+a (j+1)*(1-c+c*e (j+1))) := by
  have hsum := sum_le_sum (s := range (j+1)) (fun i hi => he i (by
    have := mem_range.mp hi; omega))
  have hrew : (∑ i ∈ range (j+1), (-1:ℝ)^j * (-1:ℝ)^i * (f i-v*a i)) =
      (-1:ℝ)^j*((∑ i ∈ range (j+1), (-1:ℝ)^i*f i) -
        v*(∑ i ∈ range (j+1), (-1:ℝ)^i*a i)) := by
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  rw [hrew, ← Finset.mul_sum] at hsum
  have hlast : (-1:ℝ)^j * (-1:ℝ)^(j+1) = -1 := by
    rw [pow_succ,← mul_assoc,← mul_pow]; norm_num
  have hend := he (j+1) le_rfl
  rw [hlast] at hend
  have hcomp := mul_le_mul_of_nonneg_left hend hc
  have hm := mul_le_mul_of_nonneg_left hmodel hv
  linarith only [hcount,hm,hsum,hcomp]

/-- One compensated update of the *actual* normalized two-sided error. The
direction alternates with j+i in the old table. Its independent-model term
uses no multiplicity cap. For c=0 this also gives every plain truncation. -/
theorem relative_block_update (n left d j K : ℕ) {P B : Finset ℕ} (e : ℕ → ℝ)
    (hd : 0 < d) (hPB : Disjoint P B) (hP : ∀ p ∈ P, p.Prime)
    (hB : ∀ p ∈ B, p.Prime) (hK : 0 < K)
    (hcap : ∀ m ∈ SieveMass.halfInterval n left, Survives P d m →
      (B.filter fun p => p ∣ m/d).card ≤ K)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ ((j+1:ℕ):ℝ)/K)
    (old : ∀ i ≤ j+1, ∀ U ∈ B.powersetCard i,
      (-1:ℝ)^j * (-1:ℝ)^i * (T n left (d * divisor U) P - V P) ≤ V P * e i) :
    (-1:ℝ)^j*(T n left d (P∪B)/V (P∪B)-1) ≤
      ((∑ i ∈ range (j+1), coeff B i*e i) + coeff B (j+1)*(1-c+c*e (j+1))) / V B := by
  classical
  have hnw (m : ℕ) : 0 ≤ halfTent n left m :=
    le_max_left ..
  have hraw (d' : ℕ) : 0 ≤ raw n left d' P :=
    Finset.sum_nonneg (fun m _ => by split_ifs <;> first | exact hnw m | exact le_rfl)
  have hl : 0 ≤ layer n left d P B (j+1) := Finset.sum_nonneg (fun _ _ => hraw _)
  have hmass := (mul_le_mul_of_nonneg_right hc' hl).trans
    (weighted_bonferroni n left d j K hd hPB hP hB hK hcap)
  have hdscale : 0 ≤ (d:ℝ)/halfRadius n := by positivity
  have hmass' := mul_le_mul_of_nonneg_left hmass hdscale
  have htrue : c*((d:ℝ)/halfRadius n*layer n left d P B (j+1)) ≤
      (-1:ℝ)^j*((∑ i ∈ range (j+1), (-1:ℝ)^i*((d:ℝ)/halfRadius n*layer n left d P B i)) - T n left d (P∪B)) := by
    have heq (i : ℕ) : (-1:ℝ)^i*((d:ℝ)/halfRadius n*layer n left d P B i) =
        ((d:ℝ)/halfRadius n)*((-1:ℝ)^i*layer n left d P B i) := by ring
    simp_rw [heq, ← Finset.mul_sum]
    unfold T
    linarith only [hmass']
  have h := weighted_update_algebra (v := V P) (w := V B) (V_pos hP).le hc htrue
    (model_truncation hB j).2 (fun i hi => signed_layer_bound n left d i j hB (old i hi))
  have hv : V (P∪B) = V P * V B := Finset.prod_union hPB
  have hp := V_pos hP
  have hb := V_pos hB
  rw [hv]
  calc
    _ = ((-1:ℝ)^j*(T n left d (P∪B) - V P*V B))/(V P*V B) := by
      field_simp [hp.ne',hb.ne']
    _ ≤ _ := div_le_div_of_nonneg_right h (mul_pos hp hb).le
    _ = _ := by field_simp [hp.ne',hb.ne']

/-- The D3 candidate, for a given upper enclosure of each elementary
reciprocal sum. Its old table must bound the indicated sign at every
child modulus. -/
theorem d3_candidate (n left d j : ℕ) {P B : Finset ℕ} (e upper : ℕ → ℝ)
    (hd : 0 < d) (dis : Disjoint P B) (pr : ∀ p ∈ P, p.Prime) (br : ∀ p ∈ B, p.Prime)
    {α : ℝ} (alphaOne : α < 1)
    (massBound : (∑ p ∈ B, (p : ℝ)⁻¹) ≤ α)
    (nonneg : ∀ i, 0 ≤ e i) (coeffBound : ∀ i, coeff B i ≤ upper i)
    (old : ∀ i ≤ j, ∀ U ∈ B.powersetCard i,
      (-1 : ℝ)^j * (-1 : ℝ)^i * (T n left (d * divisor U) P - V P) ≤ V P * e i) :
    (-1 : ℝ)^j * (T n left d (P ∪ B) / V (P ∪ B) - 1) ≤
      (upper (j + 1) + ∑ i ∈ range (j + 1), upper i * e i) / (1 - α) := by
  classical
  let nTerms := (d : ℝ) / halfRadius n
  let K := B.card + 1
  have cap (m : ℕ) (_ : m ∈ SieveMass.halfInterval n left) (_ : Survives P d m) :
      (B.filter fun p => p ∣ m / d).card ≤ K :=
    (Finset.card_filter_le ..).trans (Nat.le_succ _)
  have hK : 0 < K := by dsimp [K]; omega
  have ln : 0 ≤ layer n left d P B (j + 1) := by
    unfold layer raw
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by
      split_ifs
      · exact le_max_left _ _
      · rfl))
  have hActual := (mul_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg K)) ln).trans
    (weighted_bonferroni n left d j K hd dis pr br hK cap)
  have hActualScaled := mul_le_mul_of_nonneg_left hActual (show 0 ≤ nTerms by dsimp [nTerms]; positivity)
  have actual :
      0 ≤ (-1 : ℝ)^j * ((∑ i ∈ range (j + 1), (-1 : ℝ)^i * (nTerms * layer n left d P B i)) -
        T n left d (P ∪ B)) := by
    simp only [mul_zero] at hActualScaled
    have pull (i : ℕ) : (-1 : ℝ)^i * (nTerms * layer n left d P B i) =
        nTerms * ((-1 : ℝ)^i * layer n left d P B i) := by ring
    simp_rw [pull, ← Finset.mul_sum]
    unfold T
    dsimp only [nTerms] at hActualScaled ⊢
    linarith only [hActualScaled]
  have hsum := Finset.sum_le_sum (s := range (j + 1))
    (fun i hi => signed_layer_bound n left d i j br (old i (Nat.le_of_lt_succ (mem_range.mp hi))))
  have hsumId :
      (∑ i ∈ range (j + 1), (-1 : ℝ)^j * (-1 : ℝ)^i * (nTerms * layer n left d P B i - V P * coeff B i)) =
        (-1 : ℝ)^j * ((∑ i ∈ range (j + 1), (-1 : ℝ)^i * (nTerms * layer n left d P B i)) -
          V P * partialSum B j) := by
    simp only [partialSum, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  change _ ≤ _ at hsum
  rw [hsumId, ← Finset.mul_sum] at hsum
  have model := mul_le_mul_of_nonneg_left (model_truncation br j).2 (V_pos pr).le
  have combined :
      (-1 : ℝ)^j * (T n left d (P ∪ B) - V P * V B) ≤
        V P * (coeff B (j+1) + ∑ i ∈ range (j+1), coeff B i * e i) := by
    linarith only [actual, hsum, model]
  have coeffOne : coeff B 1 = ∑ p ∈ B, (p : ℝ)⁻¹ := by
    unfold coeff
    rw [Finset.powersetCard_one, Finset.sum_map]
    simp [divisor]
  have partialOne : partialSum B 1 = 1 - coeff B 1 := by
    simp [partialSum, Finset.sum_range_succ, coeff, divisor, sub_eq_add_neg]
  have positivity := (model_truncation br 1).1
  rw [partialOne, pow_one] at positivity
  have denom : 1 - α ≤ V B := by linarith only [positivity, coeffOne, massBound]
  have numer :
      coeff B (j + 1) + ∑ i ∈ range (j + 1), coeff B i * e i ≤
      upper (j + 1) + ∑ i ∈ range (j + 1), upper i * e i :=
    add_le_add (coeffBound _) (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
      (coeffBound i) (nonneg i)))
  have numerNonneg : 0 ≤ upper (j + 1) + ∑ i ∈ range (j + 1), upper i * e i := by
    have up (i : ℕ) : 0 ≤ upper i := le_trans (by unfold coeff; positivity) (coeffBound i)
    exact add_nonneg (up _) (Finset.sum_nonneg (fun i _ => mul_nonneg (up i) (nonneg i)))
  have vp := V_pos pr
  have vb := V_pos br
  have vProduct : V (P ∪ B) = V P * V B := Finset.prod_union dis
  rw [vProduct]
  calc
    _ = (-1 : ℝ)^j * (T n left d (P ∪ B) - V P * V B) / (V P * V B) := by
      field_simp [vp.ne', vb.ne']
    _ ≤ (V P * (coeff B (j + 1) + ∑ i ∈ range (j + 1), coeff B i * e i)) /
        (V P * V B) := div_le_div_of_nonneg_right combined (mul_pos vp vb).le
    _ = (coeff B (j + 1) + ∑ i ∈ range (j + 1), coeff B i * e i) / V B := by
      field_simp [vp.ne', vb.ne']
    _ ≤ (upper (j + 1) + ∑ i ∈ range (j + 1), upper i * e i) / V B :=
      div_le_div_of_nonneg_right numer vb.le
    _ ≤ _ := div_le_div_of_nonneg_left numerNonneg (sub_pos.mpr alphaOne) denom

end

end OppermannP2.HalfBlock
