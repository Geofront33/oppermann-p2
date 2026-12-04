module

public import LegendreP2.Bonferroni

@[expose] public section

namespace LegendreP2.Joint

/-- The zero/one/many state. For an old empty block set u=1,c=0.
For a singleton of weight c set u=0; for two or more set u=c=0. -/
def value (u c a : ℝ) := u*a+c

def afterBlock (u c a b : ℝ) : ℕ → ℝ
  | 0 => value u c a
  | 1 => u*b
  | _+2 => 0

def truncation (K j : ℕ) (u c a b : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (j+1), (-1:ℝ)^i * K.choose i * value u c (a-i*b)

private theorem signed_choose (k j : ℕ) :
    (∑ i ∈ Finset.range (j+1), (-1:ℝ)^i * (k+1).choose i) = (-1:ℝ)^j * k.choose j := by
  exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := k) (m := j))

private def prevChoose (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => k.choose j

private theorem signed_first_moment (k j : ℕ) :
    (∑ i ∈ Finset.range (j+1), (-1:ℝ)^i * (k+2).choose i * i) =
      (-1:ℝ)^j * (k+2:ℕ) * prevChoose k j := by
  cases j with
  | zero => simp [prevChoose]
  | succ j =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero, prevChoose]
    have shift (i : ℕ) : (-1:ℝ)^(i+1) * ((k+2).choose (i+1) : ℝ) * (i+1:ℕ) =
        - (k+2:ℕ) * ((-1:ℝ)^i * (k+1).choose i) := by
      have hc : ((k+2:ℕ):ℝ) * (k+1).choose i = ((k+2).choose (i+1):ℝ) * (i+1:ℕ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq (k+1) i
      rw [mul_assoc, ← hc, pow_succ]; ring
    simp_rw [shift]
    rw [← Finset.mul_sum, signed_choose, pow_succ]
    ring

private theorem moment_le (k j : ℕ) :
    (k+2)*prevChoose k j ≤ (j+1)*(k+1).choose j := by
  cases j with
  | zero => simp [prevChoose]
  | succ j =>
    change (k+2)*k.choose j ≤ (j+2)*(k+1).choose (j+1)
    have eq := Nat.add_one_mul_choose_eq k j
    have h : k.choose j ≤ (k+1).choose (j+1) := by
      rw [Nat.choose_succ_succ]; omega
    nlinarith

/-- For any nonempty added block the signed truncation surplus bounds the
    next residual weight, even when that residual is negative. -/
private theorem surplus {K : ℕ} (hK : 0 < K) (j : ℕ) (u c a b : ℝ)
    (hu : 0 ≤ u) (hb : 0 ≤ b) :
    ((K-1).choose j:ℝ) * value u c (a-(j+1:ℕ)*b) ≤
      (-1:ℝ)^j * (truncation K j u c a b - afterBlock u c a b K) := by
  cases K with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      cases j with
      | zero => simp [truncation, afterBlock, value]; ring_nf; rfl
      | succ j =>
        have rest (i : ℕ) : (1:ℕ).choose (i+2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [truncation, afterBlock, Finset.sum_range_succ', rest, value]
        ring_nf; exact le_rfl
    | succ k =>
      change ((k+1).choose j:ℝ) * value u c (a-(j+1:ℕ)*b) ≤
        (-1:ℝ)^j * (truncation (k+2) j u c a b - 0)
      have eval : truncation (k+2) j u c a b =
          (value u c a) * ((-1:ℝ)^j * (k+1).choose j) -
          (u*b) * ((-1:ℝ)^j * (k+2:ℕ) * prevChoose k j) := by
        rw [← signed_choose, ← signed_first_moment, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _; unfold value; ring
      have hs : (-1:ℝ)^j * (-1:ℝ)^j = 1 := by rw [← mul_pow]; norm_num
      have hm : (u*b) * (((k+2:ℕ):ℝ) * prevChoose k j) ≤
          (u*b) * (((j+1:ℕ):ℝ) * (k+1).choose j) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast moment_le k j) (mul_nonneg hu hb)
      rw [eval]
      unfold value at *
      linear_combination hm - (u*a+c) * (↑((k+1).choose j) : ℝ) * (hs)
          + (u*b) * (↑(k+2 : ℕ) : ℝ) * (prevChoose k j : ℝ) * hs

/-- The finite-multiplicity correction used in the first volume, including
    old blocks with a negative residual, and the boundary K=0. -/
theorem compensated_upper {K M : ℕ} (j : ℕ) (hM : 0 < M) (hKM : K ≤ M)
    (u c a b : ℝ) (hu : 0 ≤ u) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    let r := ((j+1:ℕ):ℝ)/M
    let a' := a-(j+1:ℕ)*b
    (-1:ℝ)^j * afterBlock u c a b K ≤ (-1:ℝ)^j * truncation K j u c a b +
      (K.choose (j+1):ℝ) * (-r*value u c a' + (1-r)*max 0 (-a')*u) := by
  dsimp only
  cases K with
  | zero =>
    simp [truncation, afterBlock, Finset.sum_range_succ']
  | succ k =>
    let l : ℝ := (j+1:ℕ)
    let r : ℝ := l/M
    let residual := a-l*b
    let C : ℝ := (k+1).choose (j+1)
    let A : ℝ := k.choose j
    have hAC : A ≤ C := by
      dsimp [A,C]; exact_mod_cast (by rw [Nat.choose_succ_succ]; omega : k.choose j ≤ (k+1).choose (j+1))
    have hRA : r*C ≤ A := by
      have hM' : (0:ℝ) < M := by exact_mod_cast hM
      change l/M*C ≤ A
      rw [div_mul_eq_mul_div, div_le_iff₀ hM']
      have e : l*C = (k+1:ℕ)*A := by
        dsimp [l,C,A]; rw [mul_comm]; exact_mod_cast (Nat.add_one_mul_choose_eq k j).symm
      rw [e, mul_comm A]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hKM) (Nat.cast_nonneg _)
    have hpos : 0 ≤ value u c residual + u*max 0 (-residual) := by
      unfold value
      have hx := mul_nonneg hu (show 0 ≤ residual + max 0 (-residual) by
        linarith [le_max_right 0 (-residual)])
      linarith
    have h₁ := mul_nonneg (sub_nonneg.mpr hRA) hpos
    have h₂ := mul_nonneg (sub_nonneg.mpr hAC) (mul_nonneg hu (le_max_left 0 (-residual)))
    have h := surplus (Nat.succ_pos k) j u c a b hu hb
    change A*value u c residual ≤ _ at h
    change _ ≤ _ + C*(-r*value u c residual + (1-r)*max 0 (-residual)*u)
    linarith only [h, h₁, h₂]

/-- Dividing primes from the already processed blocks, for one actual integer. -/
def hits (P : Finset ℕ) (m : ℕ) := P.filter (fun p => p ∣ m)

def emptyWeight (S : Finset ℕ) : ℝ := if S.card = 0 then 1 else 0
def singleWeight (S : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  if S.card = 1 then ∑ p ∈ S, w p else 0

noncomputable def actual (P : Finset ℕ) (w : ℕ → ℝ) (m : ℕ) (a : ℝ) : ℝ :=
  value (emptyWeight (hits P m)) (singleWeight (hits P m) w) a

private theorem update {P B : Finset ℕ} (hdis : Disjoint P B) (m : ℕ) (w : ℕ → ℝ)
    (a b : ℝ) (hb : ∀ p ∈ B, w p = b) :
    actual (P ∪ B) w m a =
      afterBlock (emptyWeight (hits P m)) (singleWeight (hits P m) w) a b (hits B m).card := by
  let U := hits P m
  let S := hits B m
  have hd : Disjoint U S := hdis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hv : hits (P ∪ B) m = U ∪ S := Finset.filter_union _ _ _
  have hs : (∑ p ∈ S, w p) = (S.card : ℝ)*b := by
    calc
      _ = ∑ _i ∈ S, b := Finset.sum_congr rfl fun i h => hb i (Finset.mem_filter.mp h).1
      _ = _ := by simp
  unfold actual
  rw [hv]
  change value (emptyWeight (U ∪ S)) (singleWeight (U ∪ S) w) a =
    afterBlock (emptyWeight U) (singleWeight U w) a b S.card
  unfold emptyWeight singleWeight
  rw [Finset.card_union_of_disjoint hd, Finset.sum_union hd, hs]
  cases hk : S.card with
  | zero => simp [afterBlock]
  | succ k =>
    cases k with
    | zero =>
      by_cases he : U.card = 0
      · have := Finset.card_eq_zero.mp he
        simp [this, afterBlock, value]
      · simp [he, afterBlock, value]
    | succ k =>
      have he : U.card + (k+1+1) ≠ 1 := by omega
      have hf : U.card + (k+1+1) ≠ 0 := by omega
      simp only [afterBlock, value, if_neg he, if_neg hf, zero_mul, zero_add]

/-- The signed, compensated truncation for the actual F(a,P) of the manuscript.
Its coefficients count genuine subsets of dividing primes. -/
theorem actual_compensated {P B : Finset ℕ} (hdis : Disjoint P B) (m : ℕ)
    (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) (a b : ℝ) (hb : 0 ≤ b)
    (hscore : ∀ p ∈ B, w p = b) (hprime : ∀ p ∈ B, p.Prime)
    (M j : ℕ) (hM : 0 < M) (hK : (hits B m).card ≤ M) :
    let r := ((j+1:ℕ):ℝ)/M
    let a' := a-(j+1:ℕ)*b
    (-1:ℝ)^j * actual (P ∪ B) w m a ≤
      (-1:ℝ)^j * (∑ i ∈ Finset.range (j+1),
        (-1:ℝ)^i * primeSubsetCount B m i * actual P w m (a-i*b)) +
      primeSubsetCount B m (j+1) * (-r*actual P w m a' +
        (1-r)*max 0 (-a')*(if (hits P m).card = 0 then 1 else 0)) := by
  have hu : 0 ≤ emptyWeight (hits P m) := by unfold emptyWeight; split <;> norm_num
  have hc : 0 ≤ singleWeight (hits P m) w := by
    unfold singleWeight; split
    · exact Finset.sum_nonneg fun i hi => hw i (Finset.mem_filter.mp hi).1
    · rfl
  rw [update hdis m w a b hscore]
  simp only [primeSubsetCount_eq_choose B m _ hprime]
  exact compensated_upper j hM hK _ _ a b hu hc hb

end LegendreP2.Joint
