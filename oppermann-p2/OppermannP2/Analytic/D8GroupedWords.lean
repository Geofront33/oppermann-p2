import OppermannP2.Analytic.D8GroupedSpatial
import OppermannP2.Analytic.D8IntegerMoments
import OppermannP2.Analytic.AdaptivePairD6Words

/-! Fixed-point arithmetic for the common D8 moment groups. -/

namespace OppermannP2.D8GroupedWords

open Finset Real BrunBudget
open D8GroupedSpatial (densityMoment primeFactor primeFactor_nonneg enlarged)
open AdaptivePairD6Rectangle (density)
open AdaptivePairD6Words (powers modes primeWord)
open private mode_bound from OppermannP2.Analytic.AdaptivePairD6Words
open private upperRoot_spec from OppermannP2.Analytic.BrunBudget

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 900000

private theorem word_nonneg (w : ℕ) : 0 ≤ value w := by unfold value; positivity

private theorem value_add (w v : ℕ) : value (w+v)=value w+value v := by
  unfold value
  rw [Nat.cast_add,add_div]

private theorem value_sum {ι : Type*} (I : Finset ι) (w : ι → ℕ) :
    value (∑ i ∈ I, w i) = ∑ i ∈ I, value (w i) := by unfold value; rw [Nat.cast_sum,sum_div]

theorem primeWord_sound (p : ℕ) (hp : 0 < p) : density p ≤ value (primeWord p) := by
  unfold density primeWord
  rw [show (1.001:ℝ)/(0.69*p)=1001/(690*p) by ring]
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using fractionWord_sound 1001 (690*p) (by positivity)

/-- The common upper word for a squared density on the lower or upper
product bit. -/
def laneWord (p q : ℕ) (eta : ℕ → ℕ) (i : ℕ) : ℕ :=
  productWord (primeWord p) (if i=0 then primeWord q else
    if Odd i then productWord (primeWord q) (eta ((i+1)/2)) else
      scaleWord (productWord (primeWord q) (eta (i/2))) 1 2)

theorem laneWord_sound (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (eta : ℕ → ℕ) (i : ℕ) :
    (if i = 0 then D8GroupedSpatial.lane p q (fun j => value (eta j)) 0
      else if Odd i then D8GroupedSpatial.lane p q (fun j => value (eta j)) ((i+1)/2)
      else D8GroupedSpatial.lane p q (fun j => value (eta j)) (i/2)/2) ≤ value (laneWord p q eta i) := by
  have qn : 0 ≤ density q := (by unfold density; positivity)
  have bound (u : ℝ) (un : 0 ≤ u) (w : ℕ) (c : u ≤ value w) :
      density p*u ≤ value (productWord (primeWord p) w) :=
    (mul_le_mul (primeWord_sound p hp) c un (word_nonneg _)).trans (productWord_sound ..)
  have core (j : ℕ) : density q*value (eta j) ≤ value (productWord (primeWord q) (eta j)) :=
    (mul_le_mul_of_nonneg_right (primeWord_sound q hq) (word_nonneg _)).trans (productWord_sound ..)
  unfold laneWord
  by_cases h : i=0
  · simp only [h,ite_true,D8GroupedSpatial.lane]
    exact bound _ qn _ (primeWord_sound q hq)
  · simp only [h,ite_false]
    by_cases parity : Odd i
    · have pos : (i+1)/2 ≠ 0 := by obtain ⟨t,oddEq⟩ := parity; omega
      simp only [parity,ite_true,D8GroupedSpatial.lane,ite_eq_right pos]
      exact bound _ (mul_nonneg qn (word_nonneg _)) _ (core _)
    · have pos : i/2 ≠ 0 := by
        intro f
        have eq : i=1 := by omega
        exact parity (by rw [eq]; decide)
      simp only [parity,ite_false,D8GroupedSpatial.lane,ite_eq_right pos]
      rw [show density p*(density q*value (eta (i/2)))/2 =
        density p*(density q*value (eta (i/2))/2) by ring]
      refine bound _ (div_nonneg (mul_nonneg qn (word_nonneg _)) (by norm_num)) _ ?_
      refine (div_le_div_of_nonneg_right (core (i/2)) (by norm_num : (0:ℝ)≤2)).trans ?_
      simpa only [Nat.cast_one,Nat.cast_ofNat,one_div,one_mul,mul_comm,div_eq_mul_inv] using
        scaleWord_sound (productWord (primeWord q) (eta (i/2))) 1 2 (by decide)

/-- The three powers and the two density roots depend only on the
left prime bit, the common product bit, and the height. -/
def factorWord (a p T : ℕ) : ℕ := modes (powers p T a) (primeWord p) 77 62 71

theorem factorWord_sound (a p T : ℕ) (hp : 0 < p) : primeFactor a p T ≤ value (factorWord a p T) := by
  have cap := primeWord_sound p hp
  have dn : 0 ≤ density p := by unfold density; positivity
  have r := sqrt_le_sqrt cap
  have t := Real.rpow_le_rpow dn cap (by norm_num : (0:ℝ)≤1/4)
  have d₁ := (binaryPower_pos ((positiveNumerator p T p a:ℝ)/32)).le
  have d₂ := (binaryPower_pos ((negativeNumerator p T p a:ℝ)/32)).le
  refine (le_trans ?_ (mode_bound (p:=p) (t:=T) (a:=a) (r:=primeWord p) (d:=77) (h:=62) (l:=71)))
  push_cast
  unfold primeFactor AdaptivePairD6Prices.diag AdaptivePairD6Prices.pos AdaptivePairD6Prices.neg
  have h₁ := mul_le_mul_of_nonneg_right r (mul_nonneg (by norm_num : (0:ℝ) ≤ 6.60*0.62) d₁)
  have h₂ := mul_le_mul_of_nonneg_right t (mul_nonneg (by norm_num : (0:ℝ) ≤ 27.82*0.71) d₂)
  linarith only [h₁,h₂]

/-- The group weight advances by the same amount on every column. -/
def weightedRootWord {ι : Type*} (I : Finset ι) (w U : ι → ℕ) (increment : ℕ) : ℕ :=
  let total := ∑ i ∈ I, w i
  let weighted := ∑ i ∈ I, w i*U i
  let plain := ∑ i ∈ I, U i
  let intercept := D8IntegerMoments.intercept unit total weighted
  if 0 < intercept then
    intercept+1+increment*D8IntegerMoments.slope unit total I.card weighted plain
  else upperRoot (unit*(total+I.card*increment)*(weighted+plain*increment))

theorem weightedRootWord_sound {ι : Type*} (I : Finset ι) (w U : ι → ℕ) (increment : ℕ)
    (u : ι → ℝ) (caps : ∀ i ∈ I, u i ≤ value (U i)) :
    densityMoment I (fun i => (w i:ℝ)+increment) u ≤ value (weightedRootWord I w U increment) := by
  let total := ∑ i ∈ I, w i
  let weighted := ∑ i ∈ I, w i*U i
  let plain := ∑ i ∈ I, U i
  let W := (total:ℝ)+I.card*increment
  let S := (weighted:ℝ)+plain*increment
  have wsum : (∑ i ∈ I, ((w i:ℝ)+increment)) = W := by
    simp [W,total,Nat.cast_sum,sum_add_distrib,nsmul_eq_mul]
  have usum : (∑ i ∈ I, ((w i:ℝ)+increment)*u i) ≤ S/unit := by
    calc
      _ ≤ ∑ i ∈ I, ((w i:ℝ)+increment)*value (U i) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (caps i hi) (by positivity)
      _ = (∑ i ∈ I, ((w i:ℝ)+increment)*U i)/unit := by
        rw [sum_div]
        exact sum_congr rfl (fun i _ => by unfold value; ring)
      _ = S/unit := by
        congr 1
        unfold S weighted plain
        push_cast
        simp only [add_mul,sum_add_distrib,← mul_sum]
        ring
  have Upos : 0 < (unit:ℝ) := by norm_num [unit]
  have move : sqrt W*sqrt (S/unit) = sqrt ((unit:ℝ)*W*S)/unit := by
    rw [show (unit:ℝ)*W*S = (unit:ℝ)^2*(W*(S/unit)) by field_simp,
      sqrt_mul (by positivity : (0:ℝ) ≤ (unit:ℝ)^2), sqrt_sq Upos.le,
      sqrt_mul (by unfold W; positivity : 0 ≤ W)]
    field_simp
  unfold densityMoment
  rw [wsum]
  refine (mul_le_mul_of_nonneg_left (sqrt_le_sqrt usum) (sqrt_nonneg _)).trans ?_
  rw [move]
  unfold weightedRootWord value
  change sqrt ((unit:ℝ)*W*S)/unit ≤
    (if 0 < D8IntegerMoments.intercept unit total weighted then
      D8IntegerMoments.intercept unit total weighted+1+
        increment*D8IntegerMoments.slope unit total I.card weighted plain
    else upperRoot (unit*(total+I.card*increment)*(weighted+plain*increment)):ℕ)/ (unit:ℝ)
  apply div_le_div_of_nonneg_right _ Upos.le
  split_ifs with live
  · have h := D8IntegerMoments.root_le (x:=(increment:ℝ)) (count:=I.card) (plain:=plain) live (by positivity)
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    rw [show (unit:ℝ)*W*S = (↑unit*↑total+↑unit*↑I.card*↑increment)*(↑weighted+↑plain*↑increment) by
      unfold W S; ring]
    linarith only [h]
  · have hi : (unit*(total+I.card*increment)*(weighted+plain*increment):ℕ) ≤
        (upperRoot (unit*(total+I.card*increment)*(weighted+plain*increment)))^2 :=
      upperRoot_spec _
    have cast : (unit:ℝ)*W*S ≤ (upperRoot (unit*(total+I.card*increment)*(weighted+plain*increment)):ℝ)^2 := by
      unfold W S
      exact_mod_cast hi
    exact Real.sqrt_le_iff.mpr ⟨by positivity, cast⟩

/-- All fixed-point rounding of one group, using supplied bounds for
its 31 weighted square root inputs. -/
def debitWord (a Z p T : ℕ) (root : ℕ → ℕ) : ℕ :=
  let bulk := scaleWord (scaleWord (productWord (root 0) (factorWord a p (T-15))) 867 1000) 7 2
  let tail := fun k => scaleWord (productWord (root (2*k-1)) (factorWord a p (T-k)) +
    productWord (root (2*k)) (factorWord a p (T-k+1))) 62424 100000
  productWord (fractionWord (62*Z) 100) (bulk + ∑ k ∈ Icc 1 15, tail k)

theorem debitWord_sound (a Z p T : ℕ) (hp : 0 < p) (u : ℕ → ℝ) (root : ℕ → ℕ)
    (un : ∀ i, 0 ≤ u i) (bounds : ∀ i, u i ≤ value (root i)) :
    ((62*(Z:ℝ)/100)*enlarged a p T u) ≤ value (debitWord a Z p T root) := by
  have f (i t : ℕ) : primeFactor a p t*u i ≤ value (productWord (root i) (factorWord a p t)) := by
    rw [mul_comm]
    exact (mul_le_mul (bounds i) (factorWord_sound a p t hp) (primeFactor_nonneg a p t)
      (word_nonneg _)).trans (productWord_sound ..)
  have s (w c d : ℕ) (hd : 0 < d) {x : ℝ} (h : x ≤ value w) :
      ((c:ℝ)/d)*x ≤ value (scaleWord w c d) :=
    (mul_le_mul_of_nonneg_left h (by positivity)).trans (scaleWord_sound w c d hd)
  have bulk := s _ 7 2 (by decide) (s _ 867 1000 (by decide) (f 0 (T-15)))
  have tails (k : ℕ) := s (productWord (root (2*k-1)) (factorWord a p (T-k)) +
      productWord (root (2*k)) (factorWord a p (T-k+1))) 62424 100000 (by decide)
    ((add_le_add (f (2*k-1) (T-k)) (f (2*k) (T-k+1))).trans_eq (value_add ..).symm)
  unfold debitWord enlarged
  apply LE.le.trans _ (productWord_sound _ _)
  apply mul_le_mul
  · exact_mod_cast fractionWord_sound (62*Z) 100 (by decide)
  · rw [value_add,value_sum,mul_sum]
    refine add_le_add ?_ (sum_le_sum fun k hk => ?_)
    · norm_num at bulk ⊢
      linarith only [bulk]
    · have each := tails k
      norm_num at each ⊢
      exact each
  · have pre := primeFactor_nonneg a p (T-15)
    have tail := sum_nonneg (s:=Icc 1 15) (f:=fun k => primeFactor a p (T-k)*u (2*k-1) +
      primeFactor a p (T-k+1)*u (2*k)) fun k _ =>
        add_nonneg (mul_nonneg (primeFactor_nonneg ..) (un _)) (mul_nonneg (primeFactor_nonneg ..) (un _))
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) pre) (un 0))
      (mul_nonneg (by norm_num) tail)
  · exact word_nonneg _

#print axioms factorWord_sound
#print axioms laneWord_sound
#print axioms weightedRootWord_sound
#print axioms debitWord_sound

end
end OppermannP2.D8GroupedWords
