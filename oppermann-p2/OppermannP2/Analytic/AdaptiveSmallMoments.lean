import OppermannP2.Analytic.AdaptiveMoments

/-! Fixed-point conversion of exact finite prime arithmetic into deficit mass words. -/

namespace OppermannP2.AdaptiveSmallMoments

open Finset Real LegendreP2 AdaptiveWords AdaptiveCoefficients AdaptiveMoments
open DyadicRosserSchedule DyadicBlockMachine Rosser.Groups
open scoped Classical

noncomputable section

private def ceilRoot (n : ℕ) : ℕ := if n = 0 then 0 else (n-1).sqrt+1

private theorem ceilRoot_sound (n : ℕ) : n ≤ (ceilRoot n)^2 := by
  by_cases hz : n=0
  · simp [ceilRoot,hz]
  · have lt := Nat.lt_succ_sqrt' (n-1)
    unfold ceilRoot
    rw [ite_eq_right hz]
    change n ≤ (Nat.succ ((n-1).sqrt))^2
    omega

/-- The fixed-point conversion of the exact p or p³ sum in a finite score bucket. -/
def finiteWord (v : ℕ) (strong : Bool) (numerator : ℕ) : ℕ :=
  if strong then Elementary.up (unit*numerator) (2^v) else
    let base := Elementary.up (unit*numerator) (2^(v/2))
    if v%2=0 then base else ceilRoot (Elementary.up (base^2) 2)

private theorem weighted_eq {v : ℕ} (hv : 0 < v) (strong : Bool) {p : ℕ} (hp : p ∈ bucket v) :
    weight strong p = (p:ℝ)^(degree strong-1)/(2:ℝ)^((degree strong:ℝ)*v/4) := by
  obtain ⟨prime,score⟩ := (in_bucket hv).mp hp
  have one : 1 ≤ degree strong := by cases strong <;> decide
  unfold weight
  rw [DeficitSupport.primeWeight_eq_power prime.pos one,score]

/-- An exact finite prime moment, or an integer upper bound on it, supplies
both directed mass words in the finite branch of the adaptive compiler. -/
theorem finiteWord_sound {v : ℕ} (hv : 0 < v) (strong : Bool) {N : ℕ}
    (budget : ∑ p ∈ bucket v, p^(degree strong-1) ≤ N) :
    (∑ p ∈ bucket v, weight strong p) ≤ value (finiteWord v strong N) := by
  have cert : (∑ p ∈ bucket v, (p:ℝ)^(degree strong-1)) ≤ (N:ℝ) := by exact_mod_cast budget
  have qpos : (0:ℝ) < unit := by norm_num [unit]
  have ceil (e : ℕ) : (unit:ℝ)*N/(2:ℝ)^e ≤ Elementary.up (unit*N) (2^e) := by
    have c := coeff_up (unit*N) (2^e) (Nat.pow_pos (by decide))
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,unit] using c
  have sumEq := sum_congr (s₁:=bucket v) rfl (fun p hp => weighted_eq hv strong hp)
  rw [sumEq,←sum_div]
  apply (le_div_iff₀ qpos).mpr
  have wp : (0:ℝ) ≤ (2:ℝ)^((degree strong:ℝ)*v/4) := by positivity
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right cert wp) qpos.le).trans
  rw [div_mul_eq_mul_div,mul_comm (N:ℝ)]
  cases strong with
  | true =>
    have same : (degree true:ℝ)*v/4 = v := by norm_num [degree]
    rw [same,rpow_natCast]
    exact ceil v
  | false =>
    let base := Elementary.up (unit*N) (2^(v/2))
    have same : (degree false:ℝ)*v/4 = (v:ℝ)/2 := by norm_num [degree]; ring
    have parts : (v:ℝ)/2 = (↑(v/2:ℕ):ℝ)+(↑(v%2:ℕ):ℝ)/2 := by
      have h := Nat.div_add_mod v 2
      exact (by exact_mod_cast h : (2:ℝ)*((v/2:ℕ):ℝ)+((v%2:ℕ):ℝ)=v) ▸ (by ring)
    rw [same,parts,rpow_add (by norm_num : (0:ℝ)<2),rpow_natCast, ← div_div]
    unfold finiteWord
    simp only [Bool.false_eq_true,ite_false]
    by_cases h : v%2=0
    · rw [ite_eq_left h,h,Nat.cast_zero,zero_div,rpow_zero,div_one]
      exact ceil (v/2)
    · rw [ite_eq_right h,show v%2=1 by omega,Nat.cast_one]
      apply (div_le_div_of_nonneg_right (ceil (v/2)) (by positivity)).trans
      let rt := (2:ℝ)^(1/2:ℝ)
      have rp : 0 < rt := by unfold rt; positivity
      have rf : rt^2=2 := by
        unfold rt
        rw [←rpow_natCast,←rpow_mul (by norm_num : (0:ℝ)≤2)]
        norm_num
      have upper : (base:ℝ)^2/2 ≤ ((ceilRoot (Elementary.up (base^2) 2):ℕ):ℝ)^2 := by
        have round := coeff_up (base^2) 2 (by decide)
        have sq := ceilRoot_sound (Elementary.up (base^2) 2)
        simpa only [Nat.cast_pow,Nat.cast_ofNat] using round.trans (Nat.cast_le.mpr sq : (_:ℝ) ≤ _)
      apply (pow_le_pow_iff_left₀ (div_nonneg (Nat.cast_nonneg _) rp.le) (Nat.cast_nonneg _) (by decide : 2≠0)).mp
      change ((base:ℝ)/rt)^2 ≤ ((ceilRoot (Elementary.up (base^2) 2):ℕ):ℝ)^2
      rwa [div_pow,rf]

/-- The exact moment of the small prime bank, computable directly from the
already checked list of prime values up to score 40. -/
def smallMoment (v : ℕ) (strong : Bool) : ℕ :=
  ∑ p ∈ (smallGroup v).toFinset, p^(degree strong-1)

private theorem smallMoment_eq {v : ℕ} (hv : v ≤ 40) (strong : Bool) :
    (∑ p ∈ bucket v, p^(degree strong-1)) = smallMoment v strong := by
  rw [smallMoment,small_set hv,bucket,ite_eq_left hv]

/-- Exact finite moments require no external prime estimate at scores 1 through 40. -/
theorem smallMass_sound {v : ℕ} (hv : 0 < v) (hi : v ≤ 40) (strong : Bool) :
    (∑ p ∈ bucket v, weight strong p) ≤ value (finiteWord v strong (smallMoment v strong)) :=
  finiteWord_sound hv strong ((smallMoment_eq hi strong).le)

private def fourthFloor (x : ℕ) := x.sqrt.sqrt

private theorem le_fourthFloor {p x : ℕ} : p ≤ fourthFloor x ↔ p^4 ≤ x := by
  rw [fourthFloor,Nat.le_sqrt',Nat.le_sqrt',←pow_mul]

/-- The larger finite buckets can be evaluated on the actual fourth-root
interval, without enumerating primes up to the formal `2^v` cutoff. -/
def finitePrimes (v : ℕ) : Finset ℕ :=
  (Ioc (fourthFloor (2^(v-1)-1)) (fourthFloor (2^v-1))).filter Nat.Prime

theorem finitePrimes_eq {v : ℕ} (hv : 40 < v) : finitePrimes v = bucket v := by
  ext p
  rw [finitePrimes,mem_filter,mem_Ioc,bucket,ite_eq_right (by omega : ¬v≤40),mem_block]
  rw [←not_le,le_fourthFloor,le_fourthFloor]
  have a : 0 < (2:ℕ)^(v-1) := by positivity
  have b : 0 < (2:ℕ)^v := by positivity
  rw [Nat.le_sub_one_iff_lt a, Nat.le_sub_one_iff_lt b, not_lt]
  tauto

/-- The actual p or p³ sum for a finite bank block; its computation
uses exclusion of the two adjacent fourth-power boundaries. -/
def finiteMoment (v : ℕ) (strong : Bool) : ℕ :=
  ∑ p ∈ finitePrimes v, p^(degree strong-1)

/-- The exact finite-block word bounds the physical deficit mass. -/
theorem finiteMass_sound {v : ℕ} (hv : 40 < v) (strong : Bool) :
    (∑ p ∈ bucket v, weight strong p) ≤ value (finiteWord v strong (finiteMoment v strong)) := by
  apply finiteWord_sound (by omega) strong
  rw [finiteMoment,finitePrimes_eq hv]

private def score41Primes : List ℕ :=
  [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097,
   1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193,
   1201, 1213, 1217]

private def score41Bits : ℕ := 13339033509803023079704809305964297484830679189037512688256

private theorem score41_mask : (CompletePrimes.bits >>> 1024)%2^194 = score41Bits := rfl

private theorem score41_mask_cells (i : Fin 194) :
    score41Bits.testBit i.val = true ↔ 1024+i.val ∈ score41Primes := by
  have all : ∀ j : Fin 194, score41Bits.testBit j.val = true ↔ 1024+j.val ∈ score41Primes := by
    decide +kernel
  exact all i

private theorem score41_set : finitePrimes 41 = score41Primes.toFinset := by
  have hlo : fourthFloor ((2:ℕ)^(41-1)-1)=1023 := by decide +kernel
  have hhi : fourthFloor ((2:ℕ)^41-1)=1217 := by decide +kernel
  have listRange : score41Primes.all (fun p => decide (1024 ≤ p ∧ p < 1218)) = true := by decide +kernel
  ext p
  simp only [finitePrimes,hlo,hhi,mem_filter,mem_Ioc,List.mem_toFinset]
  by_cases range : 1024 ≤ p ∧ p < 1218
  · have eq : 1024+(p-1024)=p := by omega
    have idx : p-1024 < 194 := by omega
    have spec := score41_mask_cells ⟨p-1024,idx⟩
    have bit : score41Bits.testBit (p-1024) = CompletePrimes.bits.testBit p := by
      rw [←score41_mask,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,eq]
      simp only [idx,decide_true,Bool.true_and]
    change score41Bits.testBit (p-1024) = true ↔ 1024+(p-1024) ∈ score41Primes at spec
    rw [bit,eq,CompletePrimes.bits_spec (range.2.trans (by decide))] at spec
    exact ⟨fun h => spec.mp h.2, fun h => ⟨⟨by omega,by omega⟩,spec.mpr h⟩⟩
  · constructor
    · intro h
      exact (range (by omega)).elim
    · intro h
      have val := (List.all_eq_true.mp listRange) p h
      exact (range (of_decide_eq_true val)).elim

/-- Exact finite moments and their directed conversion at the first bank score. -/
theorem score41_words :
    finiteMoment 41 false = 30175 ∧ finiteMoment 41 true = 37989539911 ∧
    finiteWord 41 false 30175 = 5727593130424 ∧
    finiteWord 41 true 37989539911 = 4862661108608 := by
  unfold finiteMoment
  rw [score41_set]
  decide +kernel

/-- The three regimes of the archived mass generator, with explicit prime
moments at finite scores and the directed analytic bound afterwards. -/
def archiveMass (v : ℕ) (strong : Bool) : ℕ :=
  if v ≤ 40 then finiteWord v strong (smallMoment v strong)
  else if v ≤ 88 then finiteWord v strong (finiteMoment v strong)
  else massWord (v-1) strong

theorem archiveMass_sound (root : ExplicitPrimeEstimates.ThetaRoot) {v : ℕ}
    (hv : 0 < v) (hi : v ≤ 248) (strong : Bool) :
    (∑ p ∈ bucket v, weight strong p) ≤ value (archiveMass v strong) := by
  unfold archiveMass
  split_ifs with small finite
  · exact smallMass_sound hv small strong
  · exact finiteMass_sound (by omega) strong
  · have e : v-1+1 = v := by omega
    have h := weighted_mass root (k:=v-1) (by omega) (by omega) strong
    rwa [e] at h

/-- Both archived coefficient vectors on all physical buckets needed for
the first D9 row and through the last Büthe score. -/
theorem archiveCoefficients_sound (root : ExplicitPrimeEstimates.ThetaRoot) {v i : ℕ}
    (hv : 0 < v) (hi : v ≤ 248) (strong : Bool) (order : i ≤ 18) :
    AdaptiveSupport.totalWeight (weight strong) ((bucket v).powersetCard i) ≤
      value (weighted (packet v) (archiveMass v strong) i) :=
  weighted_sound (packet_sound root hi) _
    (fun p hp => weight_nonneg_le strong ((in_bucket hv).mp hp).1)
    (archiveMass_sound root hv hi strong) order

end
end OppermannP2.AdaptiveSmallMoments
