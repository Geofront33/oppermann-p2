import CompactDiagonalGeometry1077
import MarkedReciprocalEnergy
import PrimeReciprocalSquare77
import SmoothHarmonicProfile

/-! A single executable, rounded recurrence for the 32-mesh smooth
profiles. Its proof is independent of the threshold and of the
physical area and quotient partitions that query the profile. -/

namespace OppermannP2.SmoothProfileRecurrence

open Finset Real
open LegendreP2.DyadicPrimeMass (Theta4)

structure Parameters where
  exponent : ℕ
  extra : ℕ
  numerator : ℕ
  denominator : ℕ

def scale : ℕ := 100000000000000

def last : ℕ := 384

private def rounded (x d : ℕ) : ℕ := (x+d-1)/d

private theorem rounded_cover (x : ℕ) {d : ℕ} (dp : 0 < d) :
    x ≤ rounded x d*d := by
  unfold rounded
  have split := Nat.div_add_mod' (x+d-1) d
  have remainder := Nat.mod_lt (x+d-1) dp
  omega

private theorem rounded_le {x d k : ℕ} (dp : 0 < d) (bound : x ≤ k*d) :
    rounded x d ≤ k := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul dp).mpr
  rw [Nat.succ_mul]
  omega

private theorem rounded_denom {x d e : ℕ} (dp : 0 < d) (de : d ≤ e) :
    rounded x e ≤ rounded x d :=
  rounded_le (dp.trans_le de) ((rounded_cover x dp).trans (Nat.mul_le_mul_left _ de))

private def power (p : Parameters) (j : ℕ) : ℕ := 2^(p.exponent*j/32)

private def initial (p : Parameters) (j : ℕ) : ℕ :=
  scale+rounded (scale*p.extra) (power p j)

private theorem initial_antitone (p : Parameters) : Antitone (initial p) := by
  intro i j order
  have exponents : p.exponent*i/32 ≤ p.exponent*j/32 :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ order)
  have powers : power p i ≤ power p j :=
    Nat.pow_le_pow_right (by decide) exponents
  unfold initial
  exact Nat.add_le_add_left (rounded_denom (by unfold power; positivity) powers) _

private def appendWord (p : Parameters) (A : Array ℕ) (j : ℕ) : ℕ :=
  if j ≤ 32 then initial p j else
    min A[j-1]! (rounded (p.denominator*(∑ i ∈ range 32, A[j-32+i]!) +
      32*p.numerator*A[j-32]!) (p.denominator*j))

def words (p : Parameters) : ℕ → Array ℕ
  | 0 => #[]
  | j+1 =>
    let A := words p j
    A.push (appendWord p A j)

private def value (p : Parameters) (j : ℕ) : ℕ := appendWord p (words p j) j

private theorem words_size (p : Parameters) (n : ℕ) : (words p n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [words, Array.size_push, ih]

theorem words_get (p : Parameters) {n j : ℕ} (hj : j < n) :
    (words p n)[j]! = value p j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases lastWord : j = n
    · subst j
      rw [words, getElem!_pos _ _ (by simp only [Array.size_push, words_size]; omega)]
      simpa only [value, words_size] using
        (Array.getElem_push_eq (xs := words p n) (x := appendWord p (words p n) n))
    · have lt : j < n := by omega
      rw [words, getElem!_pos _ _ (by simp only [Array.size_push, words_size]; omega),
        Array.getElem_push_lt (by simpa only [words_size] using lt)]
      exact (getElem!_pos _ _ (by simpa only [words_size] using lt)).symm.trans (ih lt)

private theorem value_small (p : Parameters) {j : ℕ} (hj : j ≤ 32) :
    value p j = initial p j := by simp only [value, appendWord, ite_eq_left hj]

private theorem value_large (p : Parameters) {j : ℕ} (hj : 32 < j) :
    value p j =
      min (value p (j-1))
        (rounded (p.denominator*(∑ i ∈ range 32, value p (j-32+i)) +
          32*p.numerator*value p (j-32)) (p.denominator*j)) := by
  have total : (∑ i ∈ range 32, (words p j)[j-32+i]!) =
      ∑ i ∈ range 32, value p (j-32+i) := by
    apply sum_congr rfl
    intro i hi
    exact words_get p (by have := mem_range.mp hi; omega)
  unfold value at ⊢
  rw [appendWord, ite_eq_right (not_le.mpr hj)]
  change min (words p j)[j-1]! (rounded _ _) = _
  rw [total, words_get p (show j-1 < j by omega), words_get p (show j-32 < j by omega)]
  rfl

private theorem value_antitone (p : Parameters) : Antitone (value p) := by
  apply antitone_nat_of_succ_le
  intro j
  by_cases small : j+1 ≤ 32
  · rw [value_small p small, value_small p (by omega : j ≤ 32)]
    exact initial_antitone p (by omega)
  · rw [value_large p (by omega : 32 < j+1), Nat.add_sub_cancel]
    exact min_le_left _ _

noncomputable def profile (p : Parameters) (j : ℕ) : ℝ :=
  (value p (min j last) : ℝ)/scale

/-- The whole fixed mesh can be computed once and queried repeatedly. -/
theorem profile_eq_words (p : Parameters) (j : ℕ) :
    profile p j = ((words p (last+1))[min j last]! : ℝ)/scale := by
  rw [profile, words_get p (Nat.lt_succ_of_le (min_le_right _ _))]

theorem profile_nonneg (p : Parameters) : 0 ≤ profile p :=
  fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem profile_antitone (p : Parameters) : Antitone (profile p) :=
  fun i j order => div_le_div_of_nonneg_right
    (by exact_mod_cast value_antitone p (min_le_min order le_rfl)) (Nat.cast_nonneg _)

private theorem untruncated (p : Parameters) {j : ℕ} (hj : j ≤ last) :
    profile p j = (value p j : ℝ)/scale := by simp only [profile, min_eq_left hj]

private theorem initial_bound (p : Parameters) {j : ℕ} (hj : j ≤ 32) :
    1+(p.extra : ℝ)/(power p j : ℝ) ≤ profile p j := by
  have sp : (0 : ℝ) < scale := by norm_num [scale]
  have hp : 0 < power p j := by unfold power; positivity
  have hpr : (0 : ℝ) < power p j := by exact_mod_cast hp
  have cover := rounded_cover (scale*p.extra) hp
  have widened : (p.extra : ℝ)*scale ≤ (rounded (scale*p.extra) (power p j) : ℝ)*power p j := by
    rw [mul_comm]
    exact_mod_cast cover
  rw [untruncated p (hj.trans (by decide)), value_small p hj, initial, Nat.cast_add,
    add_div, div_self sp.ne']
  exact add_le_add le_rfl ((div_le_div_iff₀ hpr sp).mpr widened)

noncomputable def error (p : Parameters) : ℝ := (p.numerator : ℝ)/p.denominator

/-- The rounded array satisfies the same one-prime removal inequality
as the analytical smooth profiles, for every positive denominator. -/
theorem recurrence (p : Parameters) (dpos : 0 < p.denominator) {j : ℕ} (hj : 32 < j) :
    min (profile p (j-1)) (((∑ i ∈ range 32, profile p (j-32+i))/32+
      error p*profile p (j-32))/((j : ℝ)/32)) ≤ profile p j := by
  by_cases top : j ≤ last
  · have at_prev : j-1 ≤ last := by omega
    have at_base : j-32 ≤ last := by omega
    have sum_eq : (∑ i ∈ range 32, profile p (j-32+i)) =
        (∑ i ∈ range 32, (value p (j-32+i) : ℝ))/scale := by
      rw [sum_div]
      apply sum_congr rfl
      intro i hi
      exact untruncated p (by have := mem_range.mp hi; omega)
    let total := ∑ i ∈ range 32, value p (j-32+i)
    let a := value p (j-32)
    let c := rounded (p.denominator*total+32*p.numerator*a) (p.denominator*j)
    have sp : (0 : ℝ) < scale := by norm_num [scale]
    have d : (0 : ℝ) < p.denominator := by exact_mod_cast dpos
    have jr : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have c_ok := rounded_cover (p.denominator*total+32*p.numerator*a)
      (Nat.mul_pos dpos (by omega : 0 < j))
    have cover : (p.denominator : ℝ)*total+32*(p.numerator : ℝ)*a ≤
        (c : ℝ)*((p.denominator : ℝ)*j) := by exact_mod_cast c_ok
    have next : (((total : ℝ)/scale/32+(p.numerator : ℝ)/p.denominator*((a : ℝ)/scale))/
        ((j : ℝ)/32)) ≤ (c : ℝ)/scale := by
      have ratio := (div_le_iff₀ (mul_pos d jr)).mpr cover
      calc
        _ = ((p.denominator : ℝ)*total+32*(p.numerator : ℝ)*a)/
            ((p.denominator : ℝ)*j)/scale := by field_simp [sp.ne', d.ne', jr.ne']
        _ ≤ _ := div_le_div_of_nonneg_right ratio sp.le
    rw [untruncated p top, value_large p hj, Nat.cast_min, ← min_div_div_right sp.le,
      untruncated p at_prev, untruncated p at_base, sum_eq]
    exact min_le_min le_rfl (by simpa only [total, a, c, error, Nat.cast_sum] using next)
  · have saturated : last ≤ j-1 := by omega
    exact (min_le_left _ _).trans_eq (by
      simp only [profile, min_eq_right saturated, min_eq_right (by omega : last ≤ j)])

theorem harmonic_bound {P : Finset ℕ} {T : ℝ} (p : Parameters) (dpos : 0 < p.denominator)
    (tp : 1 < T) (primes : ∀ q ∈ P, q.Prime ∧ (q : ℝ) ≤ T)
    (tail : SmoothReciprocalEnergy.PrimeTailBound P T (error p)) (j : ℕ) :
    SmoothHarmonicProfile.IntervalBound P T 32 j (profile p j) := by
  apply SmoothHarmonicProfile.interval_bound_profile tp (by decide) primes tail
    (profile p) (profile_nonneg p) (profile_antitone p) _ (fun _ h => recurrence p dpos h)
  intro k hk
  exact (le_add_of_nonneg_right (by positivity)).trans (initial_bound p hk)

theorem square_bound {P : Finset ℕ} {T : ℝ} (p : Parameters) (dpos : 0 < p.denominator)
    (extra : 4 ≤ p.extra) (tp : 1 < T) (ht : (2 : ℝ)^p.exponent ≤ T)
    (primes : ∀ q ∈ P, q.Prime ∧ (q : ℝ) ≤ T)
    (tail : SmoothReciprocalEnergy.PrimeTailBound P T (error p)) (j : ℕ) :
    SmoothReciprocalEnergy.BoxBound P T 32 j (profile p j) := by
  apply SmoothReciprocalEnergy.box_bound_profile tp (by decide) primes tail
    (profile p) (profile_nonneg p) (profile_antitone p) _ (fun _ h => recurrence p dpos h)
  intro k hk
  have htlog := log_le_log (by positivity : 0 < (2 : ℝ)^p.exponent) ht
  rw [log_pow] at htlog
  have exponent_le : ((p.exponent*k/32 : ℕ) : ℝ) ≤ (p.exponent : ℝ)*((k : ℝ)/32) := by
    have h : ((p.exponent*k/32 : ℕ) : ℝ)*32 ≤ (p.exponent : ℝ)*k := by
      exact_mod_cast Nat.div_mul_le_self (p.exponent*k) 32
    linarith only [h]
  have power_log : ((p.exponent*k/32 : ℕ) : ℝ)*log 2 ≤ (k : ℝ)/32*log T := calc
    _ ≤ ((p.exponent : ℝ)*((k : ℝ)/32))*log 2 :=
      mul_le_mul_of_nonneg_right exponent_le (log_nonneg (by norm_num))
    _ = ((k : ℝ)/32)*((p.exponent : ℝ)*log 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htlog (by positivity)
  have power_exp : (power p k : ℝ) = exp (((p.exponent*k/32 : ℕ) : ℝ)*log 2) := by
    rw [exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
    simp only [power, Nat.cast_pow, Nat.cast_ofNat]
  have inv_le : exp (-((k : ℝ)/32*log T)) ≤ 1/(power p k : ℝ) := by
    rw [power_exp, exp_neg, one_div]
    exact inv_anti₀ (exp_pos _) (exp_le_exp.mpr power_log)
  have extra' : (4 : ℝ) ≤ p.extra := by exact_mod_cast extra
  refine le_trans ?_ (initial_bound p hk)
  rw [← mul_one_div (p.extra : ℝ) (power p k : ℝ)]
  exact add_le_add le_rfl (mul_le_mul extra' inv_le (by positivity) (by positivity))

def harmonic47 : Parameters := ⟨47, 0, 12, 1000⟩

def square47 : Parameters := ⟨47, 4, 12, 1000⟩

theorem harmonic_at47 {T : ℝ} (ht : (2 : ℝ)^47 ≤ T) (P : Finset ℕ)
    (support : ∀ q ∈ P, q.Prime ∧ Odd q ∧ (q : ℝ) ≤ T) (j : ℕ) :
    SmoothHarmonicProfile.IntervalBound P T 32 j (profile harmonic47 j) :=
  harmonic_bound harmonic47 (by decide) ((by norm_num : (1 : ℝ) < 2^47).trans_le ht)
    (fun q hq => ⟨(support q hq).1, (support q hq).2.2⟩)
    (by convert CompactDiagonalGeometry1077.prime_tail_47 ht P support using 2; norm_num [error, harmonic47]) j

theorem square_at47 {T : ℝ} (ht : (2 : ℝ)^47 ≤ T) (P : Finset ℕ)
    (support : ∀ q ∈ P, q.Prime ∧ Odd q ∧ (q : ℝ) ≤ T) (j : ℕ) :
    SmoothReciprocalEnergy.BoxBound P T 32 j (profile square47 j) :=
  square_bound square47 (by decide) (by decide) ((by norm_num : (1 : ℝ) < 2^47).trans_le ht) ht
    (fun q hq => ⟨(support q hq).1, (support q hq).2.2⟩)
    (by convert CompactDiagonalGeometry1077.prime_tail_47 ht P support using 2; norm_num [error, square47]) j

def harmonic1077 : Parameters := ⟨47, 0, 1127, 100000⟩

def square1077 : Parameters := ⟨47, 4, 1127, 100000⟩

theorem prime_tail_at1077 {T : ℝ} (tp : 1 < T)
    (lower : 0.044*(1077*0.6931471803 : ℝ) ≤ log T) (P : Finset ℕ)
    (support : ∀ q ∈ P, q.Prime ∧ Odd q ∧ (q : ℝ) ≤ T) :
    SmoothReciprocalEnergy.PrimeTailBound P T 0.01127 := by
  have eps : 0.37/log T ≤ (0.01127 : ℝ) := (div_le_iff₀ (log_pos tp)).mpr (by
    have scale := mul_le_mul_of_nonneg_left lower (by norm_num : (0 : ℝ) ≤ 0.01127)
    norm_num at scale
    linarith only [scale])
  exact fun u hu => (SmoothPrimeTail.prime_tail_bound tp P support u hu).trans
    (add_le_add le_rfl eps)

theorem harmonic_at1077 {T : ℝ} (tp : 1 < T)
    (lower : 0.044*(1077*0.6931471803 : ℝ) ≤ log T) (P : Finset ℕ)
    (support : ∀ q ∈ P, q.Prime ∧ Odd q ∧ (q : ℝ) ≤ T) (j : ℕ) :
    SmoothHarmonicProfile.IntervalBound P T 32 j (profile harmonic1077 j) :=
  harmonic_bound harmonic1077 (by decide) tp
    (fun q hq => ⟨(support q hq).1, (support q hq).2.2⟩)
    (by convert prime_tail_at1077 tp lower P support using 2; norm_num [error, harmonic1077]) j

theorem square_at1077 {T : ℝ} (ht : (2 : ℝ)^47 ≤ T)
    (lower : 0.044*(1077*0.6931471803 : ℝ) ≤ log T) (P : Finset ℕ)
    (support : ∀ q ∈ P, q.Prime ∧ Odd q ∧ (q : ℝ) ≤ T) (j : ℕ) :
    SmoothReciprocalEnergy.BoxBound P T 32 j (profile square1077 j) := by
  have tp := (by norm_num : (1 : ℝ) < 2^47).trans_le ht
  exact @square_bound P T square1077 (by decide) (by decide) tp ht
    (fun q hq => ⟨(support q hq).1, (support q hq).2.2⟩)
    (by convert prime_tail_at1077 tp lower P support using 2; norm_num [error, square1077]) j

private theorem marked_fibre {A : Finset ℕ} {a : ℕ} {M C w : ℝ} (mp : 0 < M)
    (hc : 77 ≤ C) (theta : Theta4) (tag : ℕ → ℕ) (weight : ℕ → ℝ)
    (support : ∀ m ∈ A, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2*M ∧
      (tag m).Prime ∧ tag m ∣ m ∧ C ≤ log (tag m) ∧ |weight (tag m)| ≤ w)
    (ap : 0 < (a : ℝ)) :
    4*M*(∑ m ∈ A.filter (fun m => m/tag m = a), (weight (tag m)/(m : ℝ))^2) ≤
      (2.004*w^2/C)*(1/(a : ℝ)) := by
  let B := A.filter (fun m => m/tag m = a)
  let tags := B.image tag
  have cp : 0 < C := by linarith only [hc]
  have product (m : ℕ) (hm : m ∈ B) : (tag m : ℝ)*(a : ℝ) = m := by
    obtain ⟨inside, eq⟩ := mem_filter.mp hm
    have nat : tag m*a = m := by
      rw [← eq, Nat.mul_div_cancel' (support m inside).2.2.2.1]
    exact_mod_cast nat
  have inj : Set.InjOn tag (↑B : Set ℕ) := by
    intro m hm l hl eq
    have rEq : (m : ℝ) = l := by rw [← product m hm, ← product l hl, eq]
    exact_mod_cast rEq
  have rangeTag (p : ℕ) (hp : p ∈ tags) :
      p.Prime ∧ M/(a : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*(M/(a : ℝ)) ∧ C ≤ log p := by
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hp
    obtain ⟨lo, hi, prime, _, logBound, _⟩ := support m (mem_filter.mp hm).1
    refine ⟨prime, (div_le_iff₀ ap).mpr (by rw [product m hm]; exact lo), ?_, logBound⟩
    rw [← mul_div_assoc]
    exact (le_div_iff₀ ap).mpr (by rw [product m hm]; exact hi)
  have prime := PrimeReciprocalSquare77.sum_le (div_pos mp ap) hc theta tags rangeTag
  have point (m : ℕ) (hm : m ∈ B) :
      (weight (tag m)/(m : ℝ))^2 ≤ (w^2/(a : ℝ)^2)*(1/(tag m : ℝ)^2) := by
    have weightLe := (support m (mem_filter.mp hm).1).2.2.2.2.2
    have square : weight (tag m)^2 ≤ w^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) weightLe _
    rw [div_pow]
    refine (div_le_div_of_nonneg_right square (sq_nonneg _)).trans_eq ?_
    rw [← product m hm, mul_pow]
    ring
  change 4*M*(∑ m ∈ B, (weight (tag m)/(m : ℝ))^2) ≤ _
  calc
    _ ≤ 4*M*(∑ m ∈ B, (w^2/(a : ℝ)^2)*(1/(tag m : ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum point) (by positivity)
    _ = 4*M*((w^2/(a : ℝ)^2)*(∑ p ∈ tags, 1/(p : ℝ)^2)) := by
      apply congrArg (fun q : ℝ => 4*M*q)
      rw [sum_image inj, mul_sum]
    _ ≤ 4*M*((w^2/(a : ℝ)^2)*(0.501/((M/a)*C))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left prime (by positivity)) (by positivity)
    _ = _ := by field_simp [mp.ne', ap.ne', cp.ne']; ring

/-- With the prime reciprocal square bound starting at log height 77,
the original physical marked weights retain the same leading constant.
The quotient profile can be chosen at any verified threshold. -/
theorem marked_bound_of_profile {P A : Finset ℕ} {M C w a b T B : ℝ} {bins j : ℕ}
    (mp : 0 < M) (hc : 77 ≤ C) (theta : Theta4) (tag : ℕ → ℕ) (weight : ℕ → ℝ)
    (support : ∀ m ∈ A, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2*M ∧
      (tag m).Prime ∧ tag m ∣ m ∧ C ≤ log (tag m) ∧ |weight (tag m)| ≤ w)
    (ha : 0 < a) (hab : a ≤ b) (lower : (j : ℝ)/bins*log T ≤ log a)
    (quotient_support : SmoothHarmonicProfile.Supported P (MarkedReciprocalEnergy.quotients A tag) a b)
    (harmonic : SmoothHarmonicProfile.IntervalBound P T bins j B) :
    4*M*(∑ m ∈ A, (weight (tag m)/(m : ℝ))^2) ≤
      (2.004*w^2/C)*(B*SmoothHarmonicProfile.normalizedWidth a b) := by
  let quotients := MarkedReciprocalEnergy.quotients A tag
  have inside (m : ℕ) (hm : m ∈ A) : m/tag m ∈ quotients :=
    mem_image_of_mem _ hm
  have width_pos : 0 < SmoothHarmonicProfile.normalizedWidth a b := by
    unfold SmoothHarmonicProfile.normalizedWidth
    linarith only [log_le_log ha hab]
  have mass : (∑ q ∈ quotients, 1/(q : ℝ)) ≤ B*SmoothHarmonicProfile.normalizedWidth a b :=
    (div_le_iff₀ width_pos).mp (harmonic ha hab lower quotient_support)
  have cp : 0 < C := by linarith only [hc]
  calc
    _ ≤ (2.004*w^2/C)*(∑ q ∈ quotients, 1/(q : ℝ)) := by
      rw [← sum_fiberwise_of_maps_to (t := quotients) inside
        (fun m => (weight (tag m)/(m : ℝ))^2), mul_sum, mul_sum]
      apply sum_le_sum
      intro q hq
      have positive := (quotient_support q hq).1
      exact marked_fibre mp hc theta tag weight support (ha.trans_le positive)
    _ ≤ _ := mul_le_mul_of_nonneg_left mass (by positivity)

end OppermannP2.SmoothProfileRecurrence
