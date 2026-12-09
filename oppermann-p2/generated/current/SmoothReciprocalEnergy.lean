import OppermannP2.Analytic.ScoreSieveCoprime
import OppermannP2.Analytic.HeadTail.ScoreSieveOddReciprocalMomentExperiment
import Mathlib.Algebra.Order.Chebyshev

/-! Reciprocals squared in a real box have the same prime-removal
weights as ordinary harmonic mass after normalization by the box size. -/

namespace OppermannP2.SmoothReciprocalEnergy

open Finset Real
open ScoreSieveCoprime (dividedAxis sum_dividedAxis)
open scoped Classical

noncomputable section

def energy (A : Finset ℕ) (M : ℝ) : ℝ := 4*M*∑ m ∈ A, (1/(m:ℝ)^2)

/-- Quotient boxes can start at a real point. Round up to an even base
and pay at most one omitted odd integer before using the even-box sum. -/
theorem energy_le_one_add {A : Finset ℕ} {M : ℝ} (mp : 0 < M)
    (support : ∀ a ∈ A, M ≤ (a:ℝ) ∧ (a:ℝ) < 2*M ∧ Odd a) :
    energy A M ≤ 1+4/M := by
  let E : ℕ := 2*⌈M/2⌉₊
  let below := A.filter (fun a => a < E)
  let above := A.filter (fun a => E ≤ a)
  have rounded : M ≤ (E:ℝ) := by
    have cle := Nat.le_ceil (M/2)
    dsimp [E]
    push_cast
    linarith only [cle]
  have close : (E:ℝ) < M+2 := by
    have next := Nat.ceil_lt_add_one (show 0 ≤ M/2 by positivity)
    dsimp [E]
    push_cast
    linarith only [next]
  have ep : 0 < E := Nat.cast_pos.mp (mp.trans_le rounded)
  have even : Even E := by exact ⟨⌈M/2⌉₊,by unfold E; omega⟩
  have small : below.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨haA,haE⟩ := mem_filter.mp ha
    obtain ⟨hbA,hbE⟩ := mem_filter.mp hb
    have abs_a : (a:ℝ) < M+2 := (Nat.cast_lt.mpr haE).trans close
    have abs_b : (b:ℝ) < M+2 := (Nat.cast_lt.mpr hbE).trans close
    obtain ⟨ra,_,aodd⟩ := support a haA
    obtain ⟨rb,_,bodd⟩ := support b hbA
    have ab : (a:ℝ) < b+2 := by linarith only [abs_a,rb]
    have ba : (b:ℝ) < a+2 := by linarith only [abs_b,ra]
    have ab' : a < b+2 := by exact_mod_cast ab
    have ba' : b < a+2 := by exact_mod_cast ba
    obtain ⟨i,hi⟩ := aodd
    obtain ⟨j,hj⟩ := bodd
    omega
  have first : (∑ a ∈ below, 1/(a:ℝ)^2) ≤ 1/M^2 := by
    calc
      _ ≤ ∑ _ ∈ below, 1/M^2 := by
        apply sum_le_sum
        intro a ha
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (pow_le_pow_left₀ mp.le (support a (mem_filter.mp ha).1).1 2)
      _ = (below.card:ℝ)*(1/M^2) := by simp
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (show (below.card:ℝ) ≤ 1 by exact_mod_cast small) (by positivity : 0 ≤ 1/M^2)
  have second : (∑ a ∈ above, 1/(a:ℝ)^2) ≤ 1/(4*M) := by
    have region (a : ℕ) (ha : a ∈ above) : E ≤ a ∧ a < 2*E ∧ Odd a := by
      obtain ⟨mem,low⟩ := mem_filter.mp ha
      obtain ⟨_,up,odd⟩ := support a mem
      exact ⟨low,by exact_mod_cast up.trans_le (mul_le_mul_of_nonneg_left rounded (by norm_num)),odd⟩
    exact (ScoreSieveOddReciprocalMomentExperiment.odd_square_reciprocal_sum above ep even region).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left rounded (by norm_num)))
  have split : (∑ a ∈ below, 1/(a:ℝ)^2)+(∑ a ∈ above, 1/(a:ℝ)^2) = ∑ a ∈ A, 1/(a:ℝ)^2 := by
    simpa only [below,above,not_lt] using sum_filter_add_sum_filter_not A (fun a => a < E) (fun a => 1/(a:ℝ)^2)
  unfold energy
  rw [← split]
  calc
    _ ≤ 4*M*(1/M^2+1/(4*M)) := mul_le_mul_of_nonneg_left (add_le_add first second) (by positivity)
    _ = _ := by field_simp [mp.ne']; ring

variable {A P : Finset ℕ}

/-- Expand a squarefree logarithm and remove the chosen prime. This
identity works for both reciprocal weights. -/
theorem logarithm_split (weight : ℕ → ℝ)
    (squarefree : ∀ m ∈ A, Squarefree m) (support : ∀ m ∈ A, m.primeFactors ⊆ P)
    (primes : ∀ p ∈ P, p.Prime) :
    (∑ m ∈ A, log m*weight m) =
      ∑ p ∈ P, ∑ m ∈ dividedAxis A p, log p*weight (p*m) := by
  calc
    _ = ∑ m ∈ A, ∑ p ∈ P, if p ∣ m then log p*weight m else 0 := by
      apply sum_congr rfl
      intro m hm
      have divFilter : P.filter (fun p => p ∣ m) = m.primeFactors := by
        ext p
        exact ⟨fun h => Nat.mem_primeFactors.mpr
          ⟨primes p (mem_filter.mp h).1,(mem_filter.mp h).2,(squarefree m hm).ne_zero⟩,
          fun h => mem_filter.mpr ⟨support m hm h,(Nat.mem_primeFactors.mp h).2.1⟩⟩
      rw [← sum_filter,divFilter,← sum_mul,← log_prod
        (fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero),
        ← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree (squarefree m hm)]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [← sum_filter]
      exact (sum_dividedAxis A (e := p) (fun m => log p * weight m)).symm

theorem logarithmic_moment (M : ℝ)
    (squarefree : ∀ m ∈ A, Squarefree m) (support : ∀ m ∈ A, m.primeFactors ⊆ P)
    (primes : ∀ p ∈ P, p.Prime) :
    4*M*(∑ m ∈ A, log m/(m:ℝ)^2) =
      ∑ p ∈ P, (log p/p)*energy (dividedAxis A p) (M/p) := by
  have weighted : (∑ m ∈ A, log m/(m:ℝ)^2) = ∑ m ∈ A, log m*(1/(m:ℝ)^2) := by
    exact sum_congr rfl (fun _ _ => (mul_one_div _ _).symm)
  rw [weighted]
  rw [logarithm_split (fun m => 1/(m:ℝ)^2) squarefree support primes, mul_sum]
  apply sum_congr rfl
  intro p hp
  unfold energy
  rw [← mul_assoc (log p/p),mul_sum,mul_sum]
  apply sum_congr rfl
  intro q hq
  have pp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (primes p hp).ne_zero
  have qp : (q:ℝ) ≠ 0 := by
    intro zero
    have qzero : q = 0 := Nat.cast_eq_zero.mp zero
    have mzero := (ScoreSieveCoprime.mem_dividedAxis (primes p hp).pos).mp hq
    rw [qzero,mul_zero] at mzero
    exact (squarefree 0 mzero).ne_zero rfl
  push_cast
  field_simp

theorem removal_bound {A P : Finset ℕ} {M s T : ℝ}
    (mp : 0 ≤ M) (sp : 0 < s) (tp : 1 < T) (size : ∀ m ∈ A, s*log T ≤ log m)
    (squarefree : ∀ m ∈ A, Squarefree m) (support : ∀ m ∈ A, m.primeFactors ⊆ P)
    (primes : ∀ p ∈ P, p.Prime) :
    energy A M ≤ (∑ p ∈ P, (log p/(p*log T))*energy (dividedAxis A p) (M/p))/s := by
  have positive : 0 < s*log T := mul_pos sp (log_pos tp)
  have logBound := logarithmic_moment M squarefree support primes
  have lower : (s*log T)*energy A M ≤ 4*M*(∑ m ∈ A, log m/(m:ℝ)^2) := by
    unfold energy
    rw [← mul_assoc, mul_comm (s * log T), mul_assoc, mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_le_sum (fun m hm => by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (size m hm) (sq_nonneg _))) (by positivity)
  apply (le_div_iff₀ sp).mpr
  have cap := lower.trans_eq logBound
  have rewritten : (∑ p ∈ P, (log p/(p*log T))*energy (dividedAxis A p) (M/p))*log T =
      ∑ p ∈ P, (log p/p)*energy (dividedAxis A p) (M/p) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro p hp
    field_simp [(log_pos tp).ne']
  apply le_of_mul_le_mul_right _ (log_pos tp)
  rw [rewritten]
  linarith only [cap]

/-- The error in the cumulative prime mass is paid once, at the largest
profile value. Each bin may have a different individual mass. -/
theorem binned_mass_bound {P : Finset ℕ} {bins : ℕ} {epsilon : ℝ}
    (positive : 0 < bins) (index : ℕ → ℕ) (mass profile : ℕ → ℝ)
    (inside : ∀ p ∈ P, index p < bins)
    (cumulative : ∀ k ≤ bins, (∑ p ∈ P.filter (fun p => index p < k), mass p) ≤ (k:ℝ)/bins+epsilon)
    (nn : 0 ≤ profile) (decreases : AntitoneOn profile (Set.Iio bins)) :
    (∑ p ∈ P, mass p*profile (index p)) ≤
      (∑ i ∈ range bins,profile i)/bins+epsilon*profile 0 := by
  let weight i := ∑ p ∈ P.filter (fun p => index p = i), mass p
  let uniform (i : ℕ) : ℝ := 1/bins+(if i = 0 then epsilon else 0)
  have fibre {k : ℕ} : (∑ i ∈ range k, weight i) = ∑ p ∈ P.filter (fun p => index p < k),mass p := by
    rw [← sum_fiberwise_of_maps_to (t:=range k)
      (fun p hp => mem_range.mpr (mem_filter.mp hp).2) mass]
    apply sum_congr rfl
    intro i hi
    apply sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [mem_filter]
    exact ⟨fun ⟨pP,eq⟩ => ⟨⟨pP,eq ▸ mem_range.mp hi⟩,eq⟩,fun ⟨⟨pP,_⟩,eq⟩ => ⟨pP,eq⟩⟩
  have before (k : ℕ) (hk : k ≤ bins) : (∑ i ∈ range k,weight i) ≤ ∑ i ∈ range k,uniform i := by
    by_cases zero : k = 0
    · simp [zero]
    · have includes : 0 ∈ range k := mem_range.mpr (Nat.pos_of_ne_zero zero)
      rw [fibre]
      unfold uniform
      rw [sum_add_distrib,sum_ite_eq',ite_eq_left includes]
      simpa only [sum_const,card_range,nsmul_eq_mul,mul_one_div] using cumulative k hk
  have grouped : (∑ p ∈ P,mass p*profile (index p)) = ∑ i ∈ range bins,weight i*profile i := by
    rw [← sum_fiberwise_of_maps_to (t:=range bins) (fun p hp => mem_range.mpr (inside p hp))]
    apply sum_congr rfl
    intro i _
    unfold weight
    rw [sum_mul]
    exact sum_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2])
  rw [grouped]
  refine (sum_mul_le_sum_mul_of_sum_range_le before nn decreases).trans_eq ?_
  unfold uniform
  simp only [add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',mem_range,positive,ite_true]
  rw [← mul_sum]
  ring

def Supported (P A : Finset ℕ) (M : ℝ) : Prop :=
  ∀ a ∈ A, M ≤ (a:ℝ) ∧ (a:ℝ) < 2*M ∧ Odd a ∧ Squarefree a ∧ a.primeFactors ⊆ P

private theorem supported_quotient {P A : Finset ℕ} {M : ℝ} {p : ℕ} (pp : p.Prime)
    (support : Supported P A M) : Supported P (dividedAxis A p) (M/p) := by
  intro a ha
  obtain ⟨low,high,odd,squarefree,inside⟩ := support (p*a)
    ((ScoreSieveCoprime.mem_dividedAxis pp.pos).mp ha)
  have pos : (0:ℝ) < p := by exact_mod_cast pp.pos
  have divides : a ∣ p*a := dvd_mul_left _ _
  push_cast at low high
  refine ⟨(div_le_iff₀ pos).mpr (by simpa only [mul_comm] using low),?_,
    (Nat.odd_mul.mp odd).2,squarefree.squarefree_of_dvd divides,
    (Nat.primeFactors_mono divides squarefree.ne_zero).trans inside⟩
  rw [← mul_div_assoc]
  exact (lt_div_iff₀ pos).mpr (by simpa only [mul_comm] using high)

def BoxBound (P : Finset ℕ) (T : ℝ) (bins j : ℕ) (bound : ℝ) : Prop :=
  ∀ {M : ℝ} {A : Finset ℕ}, 0 < M → (j:ℝ)/bins*log T ≤ log M →
    Supported P A M → energy A M ≤ bound

theorem initial_box_bound (P : Finset ℕ) (T : ℝ) (bins j : ℕ) :
    BoxBound P T bins j (1+4*exp (-((j:ℝ)/bins*log T))) := by
  intro M A mp low support
  have geometric : exp ((j:ℝ)/bins*log T) ≤ M := by
    simpa only [exp_log mp] using exp_le_exp.mpr low
  refine (energy_le_one_add mp (fun a ha => ⟨(support a ha).1,(support a ha).2.1,(support a ha).2.2.1⟩)).trans ?_
  rw [exp_neg]
  exact add_le_add le_rfl (by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (exp_pos _) geometric) (by norm_num))

def primeMass (T : ℝ) (p : ℕ) : ℝ := log p/((p:ℝ)*log T)

def PrimeTailBound (P : Finset ℕ) (T epsilon : ℝ) : Prop :=
  ∀ u ∈ Set.Icc (0:ℝ) 1, (∑ p ∈ P.filter (fun p : ℕ => u ≤ log p/log T),primeMass T p) ≤ 1-u+epsilon

/-- Bound a one-prime removal sum on a fixed mesh. The input may be any
quotient cost that is bounded by the profile at the shifted mesh point. -/
theorem quotient_profile_bound {P : Finset ℕ} {T epsilon : ℝ} {bins offset : ℕ}
    (tp : 1 < T) (np : 0 < bins) (primes : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ T)
    (tail : PrimeTailBound P T epsilon) (profile : ℕ → ℝ) (nn : 0 ≤ profile)
    (decreases : Antitone profile) (cost : ℕ → ℝ)
    (point : ∀ p ∈ P, ∀ i < bins,
      (i:ℝ)/bins ≤ 1-log p/log T → cost p ≤ profile (offset+i)) :
    (∑ p ∈ P,primeMass T p*cost p) ≤
      (∑ i ∈ range bins,profile (offset+i))/bins+epsilon*profile offset := by
  have bp : (0:ℝ) < bins := by exact_mod_cast np
  have lp := log_pos tp
  let v (p : ℕ) := log p/log T
  let index (p : ℕ) := min ⌊(bins:ℝ)*(1-v p)⌋₊ (bins-1)
  have score (p : ℕ) (hp : p ∈ P) : 0 ≤ v p ∧ v p ≤ 1 := by
    have p1 : (1:ℝ) ≤ p := by exact_mod_cast (primes p hp).1.one_lt.le
    refine ⟨div_nonneg (log_nonneg p1) lp.le, (div_le_one lp).mpr ?_⟩
    exact log_le_log (zero_lt_one.trans_le p1) (primes p hp).2
  have indexBound (p : ℕ) : index p < bins := (min_le_right ..).trans_lt (by omega)
  have lowerBin (p : ℕ) (hp : p ∈ P) : (index p:ℝ)/bins ≤ 1-v p := by
    apply (div_le_iff₀ bp).mpr
    rw [mul_comm]
    refine (Nat.cast_le.mpr (min_le_left ..)).trans ?_
    exact Nat.floor_le (mul_nonneg bp.le (sub_nonneg.mpr (score p hp).2))
  have mass0 (p : ℕ) (hp : p ∈ P) : 0 ≤ primeMass T p := by
    have p1 : (1:ℝ) ≤ p := by exact_mod_cast (primes p hp).1.one_lt.le
    exact div_nonneg (log_nonneg p1) (by positivity)
  have cumulative (k : ℕ) (hk : k ≤ bins) :
      (∑ p ∈ P.filter (fun p => index p < k),primeMass T p) ≤ (k:ℝ)/bins+epsilon := by
    have part : (k:ℝ)/bins ≤ 1 := (div_le_one bp).mpr (by exact_mod_cast hk)
    have sub : P.filter (fun p => index p < k) ⊆ P.filter (fun p => 1-(k:ℝ)/bins ≤ v p) := by
      intro p hp
      obtain ⟨mem,small⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨mem,?_⟩
      by_cases all : k = bins
      · subst k
        rw [div_self bp.ne',sub_self]
        exact (score p mem).1
      · have floorSmall : ⌊(bins:ℝ)*(1-v p)⌋₊ < k := by
          unfold index at small
          omega
        have le := (Nat.floor_lt (mul_nonneg bp.le (sub_nonneg.mpr (score p mem).2))).mp floorSmall
        have step : 1-v p < (k:ℝ)/bins := (lt_div_iff₀ bp).mpr (by simpa only [mul_comm] using le)
        linarith only [step]
    have volume : 1-(k:ℝ)/bins ∈ Set.Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr part,sub_le_self _ (by positivity)⟩
    refine (sum_le_sum_of_subset_of_nonneg sub (fun p hp _ => mass0 p (mem_filter.mp hp).1)).trans ?_
    have estimate := tail (1-(k:ℝ)/bins) volume
    rw [show 1-(1-(k:ℝ)/bins)+epsilon = (k:ℝ)/bins+epsilon by ring] at estimate
    exact estimate
  refine (sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left
    (point p hp (index p) (indexBound p) (lowerBin p hp)) (mass0 p hp))).trans ?_
  exact binned_mass_bound np index (primeMass T) (fun i => profile (offset+i))
    (fun p _ => indexBound p) cumulative (fun i => nn (offset+i))
    (fun _ _ _ _ order => decreases (Nat.add_le_add_left order _))

/-- One mesh step of the smooth reciprocal-energy bound. The same prime
tail hypothesis controls every step and every real lower box endpoint. -/
theorem box_bound_step {P : Finset ℕ} {T epsilon : ℝ} {bins j : ℕ} (tp : 1 < T)
    (np : 0 < bins) (large : bins < j)
    (primes : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ T) (tail : PrimeTailBound P T epsilon)
    (profile : ℕ → ℝ) (nn : 0 ≤ profile) (decreases : Antitone profile)
    (previous : ∀ k < j, BoxBound P T bins k (profile k)) :
    BoxBound P T bins j (((∑ i ∈ range bins, profile (j-bins+i))/bins+
      epsilon*profile (j-bins))/((j:ℝ)/bins)) := by
  intro M A mp lower support
  have bp : (0:ℝ) < bins := by exact_mod_cast np
  have lp := log_pos tp
  have term (p : ℕ) (hp : p ∈ P) (i : ℕ) (hi : i < bins)
      (position : (i:ℝ)/bins ≤ 1-log p/log T) :
      energy (dividedAxis A p) (M/p) ≤ profile (j-bins+i) := by
    have pp : (0:ℝ) < p := by exact_mod_cast (primes p hp).1.pos
    apply previous (j-bins+i) (by omega) (div_pos mp pp) _
      (supported_quotient (primes p hp).1 support)
    rw [log_div mp.ne' pp.ne']
    have bound := mul_le_mul_of_nonneg_right position lp.le
    have eval : (1-log p/log T)*log T = log T-log p := by
      rw [sub_mul,one_mul,div_mul_cancel₀ _ lp.ne']
    rw [eval] at bound
    rw [Nat.cast_add,Nat.cast_sub (by omega : bins ≤ j)]
    have normalized : ((j:ℝ)-bins+i)/bins*log T =
        (j:ℝ)/bins*log T-log T+(i:ℝ)/bins*log T := by field_simp [bp.ne']
    rw [normalized]
    linarith only [lower,bound]
  have jp : 0 < j := np.trans large
  have start := removal_bound (s:=(j:ℝ)/bins) mp.le (by positivity : 0 < (j:ℝ)/bins) tp
    (fun a ha => lower.trans (log_le_log mp (support a ha).1))
    (fun a ha => (support a ha).2.2.2.1) (fun a ha => (support a ha).2.2.2.2)
    (fun p hp => (primes p hp).1)
  refine start.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact quotient_profile_bound tp np primes tail profile nn decreases
    (fun p => energy (dividedAxis A p) (M/p)) term

/-- All heights of the smoothness parameter use one inductive profile.
Taking the minimum with the preceding bound keeps the table monotone. -/
theorem box_bound_profile {P : Finset ℕ} {T epsilon : ℝ} {bins : ℕ}
    (tp : 1 < T) (np : 0 < bins) (primes : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ T)
    (tail : PrimeTailBound P T epsilon) (profile : ℕ → ℝ) (nn : 0 ≤ profile) (decreases : Antitone profile)
    (initial : ∀ k ≤ bins, 1+4*exp (-((k:ℝ)/bins*log T)) ≤ profile k)
    (next : ∀ j, bins < j → min (profile (j-1)) (((∑ i ∈ range bins,profile (j-bins+i))/bins+
      epsilon*profile (j-bins))/((j:ℝ)/bins)) ≤ profile j) (j : ℕ) :
    BoxBound P T bins j (profile j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro M A mp lower support
    by_cases small : j ≤ bins
    · exact (initial_box_bound P T bins j mp lower support).trans (initial j small)
    · have big : bins < j := Nat.lt_of_not_ge small
      have jpos : 0 < j := np.trans big
      refine (le_min ?_ ?_).trans (next j big)
      · apply ih (j-1) (by omega) mp _ support
        refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) (log_pos tp).le).trans lower
        exact_mod_cast Nat.sub_le j 1
      · exact box_bound_step tp np big primes tail profile nn decreases ih mp lower support

#print axioms logarithm_split
#print axioms logarithmic_moment
#print axioms removal_bound
#print axioms energy_le_one_add
#print axioms binned_mass_bound
#print axioms quotient_profile_bound
#print axioms box_bound_profile

end
end OppermannP2.SmoothReciprocalEnergy
