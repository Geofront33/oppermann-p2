module

public import LegendreP2.Bonferroni
public import LegendreP2.WindowMass

@[expose] public section

namespace LegendreP2.BlockSieve

noncomputable section
open Finset

def Rough (P : Finset ℕ) (u : ℕ) : Prop := ∀ p ∈ P, ¬p ∣ u

def Survives (P : Finset ℕ) (d m : ℕ) : Prop := d ∣ m ∧ Rough P (m/d)

def raw (n d : ℕ) (P : Finset ℕ) : ℝ := by
  classical
  exact ∑ m ∈ WindowMass.interval n, if Survives P d m then WindowMass.weight n m else 0

def T (n d : ℕ) (P : Finset ℕ) : ℝ := (d:ℝ) / n * raw n d P

def V (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - (p:ℝ)⁻¹)

def divisor (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

private theorem rough_mul {P : Finset ℕ} {a u : ℕ} (ha : Rough P a)
    (hP : ∀ p ∈ P, p.Prime) : Rough P (a*u) ↔ Rough P u := by
  constructor
  · intro h p hp hu
    exact h p hp (dvd_mul_of_dvd_right hu _)
  · intro h p hp hv
    exact ((hP p hp).dvd_mul.mp hv).elim (ha p hp) (h p hp)

/-- Stripping a new divisor from the cofactor preserves roughness for the old block.
There is no coprimality condition between the original modulus d and either block. -/
theorem survives_mul {P : Finset ℕ} {d a m : ℕ} (hd : 0 < d) (ha : 0 < a)
    (hP : ∀ p ∈ P, p.Prime) (hnew : Rough P a) :
    Survives P (d*a) m ↔ Survives P d m ∧ a ∣ m/d := by
  by_cases h : d ∣ m
  · obtain ⟨k,rfl⟩ := h
    by_cases hk : a ∣ k
    · obtain ⟨u,rfl⟩ := hk
      have hc : d * (a*u) / (d*a) = u := by
        rw [← Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.mul_pos hd ha)]
      simp only [Survives, Nat.mul_div_cancel_left _ hd, hc, mul_dvd_mul_iff_left hd.ne',
        dvd_mul_right, true_and, and_true]
      exact (rough_mul hnew hP).symm
    · simp [Survives, Nat.mul_div_cancel_left _ hd, mul_dvd_mul_iff_left hd.ne', hk]
  · have h' : ¬d*a ∣ m := fun h' => h ((dvd_mul_right d a).trans h')
    simp [Survives,h,h']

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
def layer (n d : ℕ) (P B : Finset ℕ) (i : ℕ) :=
  ∑ S ∈ B.powersetCard i, raw n (d * divisor S) P

theorem layer_eq_count (n d i : ℕ) {P B : Finset ℕ} (hd : 0 < d) (hPB : Disjoint P B)
    (hP : ∀ p ∈ P, p.Prime) (hB : ∀ p ∈ B, p.Prime) :
    layer n d P B i = ∑ m ∈ WindowMass.interval n,
      @ite ℝ (Survives P d m) (Classical.propDecidable _)
        (WindowMass.weight n m * primeSubsetCount B (m/d) i) 0 := by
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
  · simp only [if_pos h, primeSubsetCount]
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
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun S hs => if_neg (fun h' => h ((term S hs).mp h').1)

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
theorem weighted_bonferroni (n d j K : ℕ) {P B : Finset ℕ} (hd : 0 < d)
    (hPB : Disjoint P B) (hP : ∀ p ∈ P, p.Prime) (hB : ∀ p ∈ B, p.Prime)
    (hK : 0 < K)
    (hcap : ∀ m ∈ WindowMass.interval n, Survives P d m →
      (B.filter fun p => p ∣ m/d).card ≤ K) :
    ((j+1:ℕ):ℝ)/K * layer n d P B (j+1) ≤
      (-1:ℝ)^j * ((∑ i ∈ Finset.range (j+1), (-1:ℝ)^i * layer n d P B i) -
        raw n d (P∪B)) := by
  classical
  simp_rw [layer_eq_count n d _ hd hPB hP hB]
  unfold raw
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  by_cases hs : Survives P d m
  · have hu : Survives (P∪B) d m ↔ (B.filter fun p => p ∣ m/d).card = 0 := by
      rw [no_dividing_prime]
      exact ⟨fun h => (rough_union.mp h.2).2, fun h => ⟨hs.1,rough_union.mpr ⟨hs.2,h⟩⟩⟩
    simp only [if_pos hs, hu]
    have h := primeSubsetCount_omitted_term B (m/d) j K hB hK (hcap m hm hs)
    have hw : 0 ≤ WindowMass.weight n m :=
      div_nonneg (le_max_left ..) (Nat.cast_nonneg n)
    have h' := mul_le_mul_of_nonneg_left h hw
    have pull : ∀ i ∈ Finset.range (j+1),
        (-1:ℝ)^i * (WindowMass.weight n m * primeSubsetCount B (m/d) i) =
        WindowMass.weight n m * ((-1:ℝ)^i * primeSubsetCount B (m/d) i) := by
      intros; ring
    rw [Finset.sum_congr rfl pull, ← Finset.mul_sum]
    split_ifs at h' ⊢ <;> linarith only [h']
  · have hu : ¬Survives (P∪B) d m := fun h => hs ⟨h.1,(rough_union.mp h.2).1⟩
    simp [hs,hu]


/-- The exact reciprocal elementary symmetric sum from one prime block. -/
def coeff (B : Finset ℕ) (i : ℕ) : ℝ :=
  ∑ S ∈ B.powersetCard i, ((divisor S : ℕ):ℝ)⁻¹

private theorem coeff_zero (B : Finset ℕ) : coeff B 0 = 1 := by simp [coeff,divisor]

theorem coeff_insert (B : Finset ℕ) (p i : ℕ) (hp : p ∉ B) :
    coeff (insert p B) (i+1) = coeff B (i+1) + (p:ℝ)⁻¹ * coeff B i := by
  have hout (j : ℕ) (S : Finset ℕ) (h : S ∈ B.powersetCard j) : p ∉ S :=
    fun h' => hp ((mem_powersetCard.mp h).1 h')
  unfold coeff
  rw [powersetCard_succ_insert hp, Finset.sum_union, Finset.sum_image, Finset.mul_sum]
  · congr 1
    apply sum_congr rfl
    intro S hs
    simp [divisor, Finset.prod_insert (hout i S hs), mul_comm]
  · intro S hS U hU he
    have h' := congrArg (fun T : Finset ℕ => erase T p) he
    simpa [Finset.erase_insert (hout i S hS), Finset.erase_insert (hout i U hU)] using h'
  · rw [Finset.disjoint_left]
    intro S hs him
    rcases Finset.mem_image.mp him with ⟨U,_,rfl⟩
    exact hout (i+1) _ hs (Finset.mem_insert_self ..)

def partialSum (B : Finset ℕ) (j : ℕ) :=
  ∑ i ∈ Finset.range (j+1), (-1:ℝ)^i * coeff B i

private theorem partial_zero (B : Finset ℕ) : partialSum B 0 = 1 := by simp [partialSum,coeff_zero]

private theorem partial_succ (B : Finset ℕ) (j : ℕ) :
    partialSum B (j+1) = partialSum B j + (-1:ℝ)^(j+1)*coeff B (j+1) := by
  exact Finset.sum_range_succ _ _

private theorem partial_insert (B : Finset ℕ) (p : ℕ) (hp : p ∉ B) (j : ℕ) :
    partialSum (insert p B) (j+1) = partialSum B (j+1) - (p:ℝ)⁻¹*partialSum B j := by
  induction j with
  | zero =>
    simp [partial_succ,partial_zero,coeff_insert B p _ hp,coeff_zero]
    ring
  | succ j ih =>
    rw [partial_succ _ (j+1), ih, coeff_insert B p _ hp, partial_succ B (j+1),
        partial_succ B j, pow_succ (-1:ℝ) (j+1)]
    ring

theorem V_pos {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) : 0 < V B := by
  apply Finset.prod_pos
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast (hB _ hp).one_lt
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h)

private theorem V_le_one {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) : V B ≤ 1 := by
  induction B using Finset.induction_on with
  | empty => simp [V]
  | @insert p B hp ih =>
    have h' : ∀ q ∈ B, q.Prime := fun q h => hB _ (Finset.mem_insert_of_mem h)
    rw [V,Finset.prod_insert hp]
    change (1-(p:ℝ)⁻¹)*V B ≤ 1
    exact (mul_le_of_le_one_left (V_pos h').le (sub_le_self _ (by positivity))).trans (ih h')

private def remainder (B : Finset ℕ) (j : ℕ) := (-1:ℝ)^j*(partialSum B j-V B)

private theorem remainder_nonneg {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) (j : ℕ) :
    0 ≤ remainder B j := by
  induction B using Finset.induction_on generalizing j with
  | empty =>
    have he (i : ℕ) : coeff ∅ (i+1) = 0 := by
      have he' : (∅ : Finset ℕ).powersetCard (i+1) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      simp [coeff, he']
    have hp (k : ℕ) : partialSum ∅ k = 1 := by
      induction k with
      | zero => exact partial_zero _
      | succ k ih => simp [partial_succ,ih,he]
    simp [remainder,hp,V]
  | @insert p B hp ih =>
    have h' : ∀ q ∈ B, q.Prime := fun q h => hB _ (Finset.mem_insert_of_mem h)
    cases j with
    | zero => simpa [remainder,partial_zero] using sub_nonneg.mpr (V_le_one hB)
    | succ j =>
      have eqn : remainder (insert p B) (j+1) = remainder B (j+1) + (p:ℝ)⁻¹*remainder B j := by
        simp only [remainder,partial_insert B p hp j,V,Finset.prod_insert hp,pow_succ]
        ring
      exact eqn ▸ add_nonneg (ih h' _) (mul_nonneg (by positivity) (ih h' _))

/-- The finite independent model has its own signed truncation bound. This uses
no restriction on the number of independently selected primes. -/
theorem model_truncation {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) (j : ℕ) :
    0 ≤ (-1:ℝ)^j*(partialSum B j - V B) ∧
    (-1:ℝ)^j*(partialSum B j - V B) ≤ coeff B (j+1) := by
  have hsq : (-1:ℝ)^j * (-1:ℝ)^j = 1 := by rw [← mul_pow]; norm_num
  have he : remainder B j + remainder B (j+1) = coeff B (j+1) := by
    simp only [remainder, partial_succ, pow_succ]
    linear_combination coeff B (j+1) * hsq
  exact ⟨remainder_nonneg hB j, by change remainder B j ≤ _; linarith only [he, remainder_nonneg hB (j+1)]⟩


private theorem signed_layer_bound (n d i j : ℕ) {P B : Finset ℕ} {e : ℝ}
    (hB : ∀ p ∈ B, p.Prime)
    (old : ∀ U ∈ B.powersetCard i,
      (-1:ℝ)^j * (-1:ℝ)^i * (T n (d*divisor U) P - V P) ≤ V P * e) :
    (-1:ℝ)^j * (-1:ℝ)^i * ((d:ℝ)/n * layer n d P B i - V P * coeff B i)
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
theorem relative_block_update (n d j K : ℕ) {P B : Finset ℕ} (e : ℕ → ℝ)
    (hd : 0 < d) (hPB : Disjoint P B) (hP : ∀ p ∈ P, p.Prime)
    (hB : ∀ p ∈ B, p.Prime) (hK : 0 < K)
    (hcap : ∀ m ∈ WindowMass.interval n, Survives P d m →
      (B.filter fun p => p ∣ m/d).card ≤ K)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ ((j+1:ℕ):ℝ)/K)
    (old : ∀ i ≤ j+1, ∀ U ∈ B.powersetCard i,
      (-1:ℝ)^j * (-1:ℝ)^i * (T n (d * divisor U) P - V P) ≤ V P * e i) :
    (-1:ℝ)^j*(T n d (P∪B)/V (P∪B)-1) ≤
      ((∑ i ∈ range (j+1), coeff B i*e i) + coeff B (j+1)*(1-c+c*e (j+1))) / V B := by
  classical
  have hnw (m : ℕ) : 0 ≤ WindowMass.weight n m :=
    div_nonneg (le_max_left ..) (Nat.cast_nonneg n)
  have hraw (d' : ℕ) : 0 ≤ raw n d' P :=
    Finset.sum_nonneg (fun m _ => by split_ifs <;> first | exact hnw m | exact le_rfl)
  have hl : 0 ≤ layer n d P B (j+1) := Finset.sum_nonneg (fun _ _ => hraw _)
  have hmass := (mul_le_mul_of_nonneg_right hc' hl).trans
    (weighted_bonferroni n d j K hd hPB hP hB hK hcap)
  have hdscale : 0 ≤ (d:ℝ)/n := by positivity
  have hmass' := mul_le_mul_of_nonneg_left hmass hdscale
  have htrue : c*((d:ℝ)/n*layer n d P B (j+1)) ≤
      (-1:ℝ)^j*((∑ i ∈ range (j+1), (-1:ℝ)^i*((d:ℝ)/n*layer n d P B i)) - T n d (P∪B)) := by
    have heq (i : ℕ) : (-1:ℝ)^i*((d:ℝ)/n*layer n d P B i) =
        ((d:ℝ)/n)*((-1:ℝ)^i*layer n d P B i) := by ring
    simp_rw [heq, ← Finset.mul_sum]
    unfold T
    linarith only [hmass']
  have h := weighted_update_algebra (v := V P) (w := V B) (V_pos hP).le hc htrue
    (model_truncation hB j).2 (fun i hi => signed_layer_bound n d i j hB (old i hi))
  have hv : V (P∪B) = V P * V B := Finset.prod_union hPB
  have hp := V_pos hP
  have hb := V_pos hB
  rw [hv]
  calc
    _ = ((-1:ℝ)^j*(T n d (P∪B) - V P*V B))/(V P*V B) := by
      field_simp [hp.ne',hb.ne']
    _ ≤ _ := div_le_div_of_nonneg_right h (mul_pos hp hb).le
    _ = _ := by field_simp [hp.ne',hb.ne']


/-- Quarter-bit scoring with the 14/15 lower slack, expressed using
integer powers so that there is no rounding of real logarithms. -/
def Scored (d s : ℕ) : Prop := 2^(14*s) ≤ d^60 ∧ d^4 ≤ 2^s

private theorem scored_mul {d a s v : ℕ} (hd : Scored d s) (ha : Scored a v) :
    Scored (d*a) (s+v) := by
  constructor
  · simpa only [Nat.mul_add, pow_add, mul_pow] using Nat.mul_le_mul hd.1 ha.1
  · simpa only [mul_pow, pow_add] using Nat.mul_le_mul hd.2 ha.2

private theorem scored_prime {p v : ℕ} (hv : 15 ≤ v)
    (h : 2^(v-1) ≤ p^4 ∧ p^4 ≤ 2^v) : Scored p v := by
  refine ⟨?_,h.2⟩
  calc
    _ ≤ (2:ℕ)^((v-1)*15) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^(v-1))^15 := pow_mul .. 
    _ ≤ (p^4)^15 := Nat.pow_le_pow_left h.1 _
    _ = _ := (pow_mul ..).symm

theorem scored_product (S : Finset ℕ) {v : ℕ}
    (h : ∀ p ∈ S, Scored p v) : Scored (divisor S) (S.card*v) := by
  induction S using Finset.induction_on with
  | empty => simp [divisor,Scored]
  | @insert p S hp ih =>
    have h' := ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    have hh := scored_mul (h p (Finset.mem_insert_self ..)) h'
    simpa [divisor,Finset.prod_insert hp,hp,add_mul,Nat.add_comm] using hh

/-- Different modulus scores can carry unrelated upper and lower estimates. -/
def State (n : ℕ) (P : Finset ℕ) (lower upper : ℕ → ℝ) : Prop :=
  ∀ d s : ℕ, 0 < d → Scored d s →
    -(lower s) ≤ T n d P / V P - 1 ∧ T n d P / V P - 1 ≤ upper s

def oldError (lower upper : ℕ → ℝ) (s v j i : ℕ) :=
  if Even (j+i) then upper (s+i*v) else lower (s+i*v)

def multiplicityCap (h s v : ℕ) := (60*(h+1)-14*s)/(15*(v-1))

/-- The scored update with a rounded elementary-symmetric majorant per
layer and a rounded upper bound on the inverse local sieve product. The
arithmetic tail can use either the plain or the compensated truncation. -/
theorem scored_block_update {n h d s v : ℕ} (j : ℕ) {P B : Finset ℕ}
    (hd : 0 < d) (hs : Scored d s) (hv : 15 ≤ v) (hx : n^2+2*n ≤ 2^(h+1))
    (hPB : Disjoint P B) (hP : ∀ p ∈ P, p.Prime) (hB : ∀ p ∈ B, p.Prime)
    (hscore : ∀ p ∈ B, 2^(v-1) ≤ p^4 ∧ p^4 ≤ 2^v)
    {lower upper A : ℕ → ℝ} {rho c : ℝ}
    (old : State n P lower upper) (hl : ∀ i, 0 ≤ lower i) (hu : ∀ i, 0 ≤ upper i)
    (hA : ∀ i ≤ j+1, coeff B i ≤ A i) (hρ : (V B)⁻¹ ≤ rho)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hcap : c ≤ ((j+1:ℕ):ℝ) / max 1 (multiplicityCap h s v)) :
    let e := oldError lower upper s v j
    (-1:ℝ)^j*(T n d (P∪B)/V (P∪B)-1) ≤
      rho*((∑ i ∈ range (j+1), A i*e i) + A (j+1)*min 1 (1-c+c*e (j+1))) := by
  classical
  let e := oldError lower upper s v j
  have he (i : ℕ) : 0 ≤ e i := by
    dsimp [e,oldError]; split <;> first | apply hl | apply hu
  have hpos (i : ℕ) : 0 ≤ coeff B i :=
    Finset.sum_nonneg fun U _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have cap (m : ℕ) (hm : m ∈ WindowMass.interval n) (hsurv : Survives P d m) :
      (B.filter fun p => p ∣ m/d).card ≤ max 1 (multiplicityCap h s v) := by
    obtain ⟨hml,hmu⟩ := Finset.mem_Ioo.mp hm
    have hmpos : 0 < m := by omega
    have hmX : m ≤ n^2+2*n := by nlinarith only [hmu]
    exact (primeBlock_card_score_bound B (m/d) d h s v
      (Nat.div_pos (Nat.le_of_dvd hmpos hsurv.1) hd) (by omega) hB
      (fun p hp => (hscore p hp).1) hs.1 (by simpa only [Nat.mul_div_cancel' hsurv.1] using hmX.trans hx)).trans (le_max_right ..)
  have prior (i : ℕ) (_hi : i ≤ j+1) (U : Finset ℕ) (hU : U ∈ B.powersetCard i) :
      (-1:ℝ)^j * (-1:ℝ)^i * (T n (d * divisor U) P - V P) ≤ V P * e i := by
    obtain ⟨hUB,hi'⟩ := mem_powersetCard.mp hU
    have hp' : 0 < divisor U := Finset.prod_pos fun p hp => (hB _ (hUB hp)).pos
    have hg := scored_product U (v := v) (fun p hp => scored_prime hv (hscore _ (hUB hp)))
    rw [hi'] at hg
    have ho := old _ _ (Nat.mul_pos hd hp') (scored_mul hs hg)
    have hvp := V_pos hP
    rw [div_sub_one hvp.ne'] at ho
    rw [← pow_add]
    by_cases heven : Even (j+i)
    · simp [e, oldError, heven,heven.neg_one_pow]
      simpa [mul_comm] using (div_le_iff₀ hvp).mp ho.2
    · simp [e,oldError,heven,(Nat.not_even_iff_odd.mp heven).neg_one_pow]
      have hh := (le_div_iff₀ hvp).mp ho.1
      linarith
  have hK : 0 < max 1 (multiplicityCap h s v) := lt_of_lt_of_le (by decide : 0<1) (le_max_left ..)
  have base (c' : ℝ) (h0 : 0 ≤ c') (hck : c' ≤ ((j+1:ℕ):ℝ) / max 1 (multiplicityCap h s v)) :=
    relative_block_update n d j _ e hd hPB hP hB hK cap h0 hck prior
  have h0 : (0:ℝ) ≤ ((j+1:ℕ):ℝ) / max 1 (multiplicityCap h s v) := by positivity
  have minbound : (-1:ℝ)^j * (T n d (P∪B)/V (P∪B)-1) ≤
      ((∑ i ∈ range (j+1), coeff B i*e i) + coeff B (j+1)*min 1 (1-c+c*e (j+1)))/V B := by
    rcases le_total 1 (1-c+c*e (j+1)) with hc'|hc'
    · simpa [min_eq_left hc'] using base 0 le_rfl h0
    · simpa [min_eq_right hc'] using base c hc hcap
  have hm : 0 ≤ min 1 (1-c+c*e (j+1)) := le_min zero_le_one (by
    linarith only [hc1,mul_nonneg hc (he (j+1))])
  have hsums := Finset.sum_le_sum (s := range (j+1)) (fun i hi =>
    mul_le_mul_of_nonneg_right (hA i (by have := mem_range.mp hi; omega)) (he i))
  have hfull := add_le_add hsums (mul_le_mul_of_nonneg_right (hA (j+1) le_rfl) hm)
  have sumpos := add_nonneg (Finset.sum_nonneg (s := range (j+1)) (fun i _ =>
    mul_nonneg (hpos i) (he i))) (mul_nonneg (hpos (j+1)) hm)
  refine minbound.trans ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul hρ hfull sumpos ((inv_nonneg.mpr (V_pos hB).le).trans hρ)

/-- With no primes removed, the initial discrepancy follows directly from
the exact triangular sum over divisors. -/
theorem empty_seed {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    |T n d ∅-1| ≤ (d:ℝ)/n * min 1 ((d:ℝ)/(4*n)) := by
  classical
  have hr : raw n d ∅ = latticeTent n d (-((n:ℝ)^2+n))/n := by
    simpa [raw,Survives,Rough] using WindowMass.divisor_mass (n := n) hd
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h := latticeTent_discrepancy (show 0 < (n:ℝ) by exact_mod_cast hn)
    (show 0 < (d:ℝ) by exact_mod_cast hd) (-((n:ℝ)^2+n))
  have heq : T n d ∅-1 = (d:ℝ)/n*(latticeTent n d (-((n:ℝ)^2+n))/n-(n:ℝ)/d) := by
    rw [T,hr]; field_simp
  rw [heq, abs_mul, abs_of_nonneg (show 0 ≤ (d:ℝ)/n by positivity)]
  exact mul_le_mul_of_nonneg_left h (by positivity)


private theorem layer_nonneg (n d : ℕ) (P B : Finset ℕ) (j : ℕ) : 0 ≤ layer n d P B j := by
  classical
  apply Finset.sum_nonneg
  intro U _
  exact Finset.sum_nonneg fun m _ => by
    split_ifs
    · exact div_nonneg (le_max_left ..) (Nat.cast_nonneg n)
    · exact le_rfl

/-- Finishing a finite prime block is exact for both senses of the sieve,
including the opposite cutoff parity used by the program. -/
theorem full_block (n d j : ℕ) {P B : Finset ℕ} (hd : 0 < d) (hPB : Disjoint P B)
    (hP : ∀ p ∈ P, p.Prime) (hB : ∀ p ∈ B, p.Prime) (hj : B.card ≤ j) :
    raw n d (P∪B) = ∑ i ∈ range (j+1), (-1:ℝ)^i*layer n d P B i := by
  classical
  let K := B.card+1
  have hK : 0 < K := by dsimp [K]; omega
  have bound (i : ℕ) : 0 ≤ (-1:ℝ)^i *
      ((∑ t ∈ range (i+1), (-1:ℝ)^t*layer n d P B t) - raw n d (P∪B)) :=
    (mul_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg K)) (layer_nonneg ..)).trans
      (weighted_bonferroni n d i K hd hPB hP hB hK (fun m _ _ => by
        exact (Finset.card_filter_le ..).trans (Nat.le_succ _)))
  have hzero : layer n d P B (j+1) = 0 := by
    simp [layer, Finset.powersetCard_eq_empty.mpr (show B.card < j+1 by omega)]
  have h' := bound (j+1)
  rw [sum_range_succ, hzero, mul_zero, add_zero, pow_succ] at h'
  have hs : (-1:ℝ)^j * ((∑ t ∈ range (j+1), (-1:ℝ)^t * layer n d P B t) - raw n d (P∪B)) = 0 :=
    le_antisymm (by linarith only [h']) (bound j)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left (pow_ne_zero _ (by norm_num)))).symm

/-- An exact one-prime update for the true normalized divisibility mass. -/
theorem insert_prime (n d p : ℕ) {P : Finset ℕ} (hd : 0 < d) (hp : p.Prime) (hf : p ∉ P)
    (hP : ∀ q ∈ P, q.Prime) :
    T n d (insert p P) = T n d P - T n (d*p) P / p := by
  classical
  have h := full_block n d 1 (B := {p}) hd (Finset.disjoint_singleton_right.mpr hf) hP
    (by simpa using hp) (by simp)
  have h' : raw n d (insert p P) = raw n d P - raw n (d*p) P := by
    simpa [Finset.sum_range_succ,layer,divisor,powersetCard_one,sub_eq_add_neg,add_comm] using h
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [T,h']
  simp only [T,Nat.cast_mul]
  field_simp [hp']

/-- An unconditional discrepancy envelope for the initial wheel, obtained
by exact inclusion-exclusion on its actual primes and the triangular bound. -/
theorem wheel_quadratic {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    |T n d P - V P| ≤ ((d:ℝ)/n)^2/4 * ∏ p ∈ P, (1+(p:ℝ)) := by
  classical
  induction P using Finset.induction_on generalizing d with
  | empty =>
    simp only [V,Finset.prod_empty,mul_one]
    refine (empty_seed hn hd).trans ?_
    calc
      _ ≤ (d:ℝ)/n*((d:ℝ)/(4*n)) := by gcongr; exact min_le_right .. 
      _ = _ := by ring
  | @insert p P hf ih =>
    have hp : p.Prime := hP _ (Finset.mem_insert_self ..)
    have hP' : ∀ q ∈ P, q.Prime := fun q h => hP _ (Finset.mem_insert_of_mem h)
    have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hV : V (insert p P) = (1-(p:ℝ)⁻¹)*V P := Finset.prod_insert hf
    have heq : T n d (insert p P)-V (insert p P) =
        (T n d P - V P) - (T n (d*p) P-V P)/p := by
      rw [insert_prime n d p hd hp hf hP',hV]; ring
    rw [heq,Finset.prod_insert hf]
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)]
    apply (add_le_add (ih hd hP')
      (div_le_div_of_nonneg_right (ih (Nat.mul_pos hd hp.pos) hP') (Nat.cast_nonneg p))).trans
    push_cast; apply le_of_eq
    field_simp [hp']

/-- The wheel at the start of the scored recursion. All factors and its
Mertens product have been evaluated exactly. -/
theorem wheel_2310 {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    |T n d {2,3,5,7,11} / (480/2310) - 1| ≤ (d/n : ℝ)^2 * 8316 := by
  let P : Finset ℕ := {2,3,5,7,11}
  have hp : ∀ p ∈ P, Nat.Prime p := by decide +kernel
  have hv : V P = 480/2310 := by norm_num [P,V]
  have h := wheel_quadratic hn hd P hp
  have he : (∏ p ∈ P, (1+(p:ℝ))) = 6912 := by norm_num [P]
  rw [hv,he] at h
  change |T n d P / (480/2310) - 1| ≤ _
  rw [div_sub_one (by norm_num),abs_div,abs_of_pos (show (0:ℝ) < 480/2310 by norm_num),div_le_iff₀ (by norm_num)]
  linarith only [h]

end
end LegendreP2.BlockSieve
