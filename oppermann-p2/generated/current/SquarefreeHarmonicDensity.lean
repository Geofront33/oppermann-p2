import SmoothOddHarmonic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Squarefree

/-! Count the odd residue classes left by three prime squares, then use
Abel summation to bound the harmonic mass in any real interval. -/

namespace OppermannP2.SquarefreeHarmonicDensity

open Finset Real MeasureTheory
open scoped Classical Interval

noncomputable section

private def quotientInterval (d : ℤ) (a b : ℝ) : Finset ℤ :=
  Icc ⌈(a / d - 1) / 2⌉ ⌊(b / d - 1) / 2⌋

private def oddMultiples (d : ℤ) (a b : ℝ) : Finset ℤ :=
  (quotientInterval d a b).image (fun j => d * (2 * j + 1))

private theorem mem_oddMultiples {d n : ℤ} {a b : ℝ}
    (dp : 0 < d) (odd : Odd d) :
    n ∈ oddMultiples d a b ↔ a ≤ (n : ℝ) ∧ (n : ℝ) ≤ b ∧ Odd n ∧ d ∣ n := by
  have dR : (0:ℝ) < d := by exact_mod_cast dp
  have bounds (j : ℤ) :
      j ∈ quotientInterval d a b ↔ a ≤ ((d * (2*j+1) : ℤ) : ℝ) ∧
        ((d * (2*j+1) : ℤ) : ℝ) ≤ b := by
    unfold quotientInterval
    rw [mem_Icc,Int.ceil_le,Int.le_floor]
    push_cast
    rw [mul_comm (d:ℝ),← div_le_iff₀ dR,← le_div_iff₀ dR]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨lo,hi⟩ := (bounds j).mp hj
    exact ⟨lo,hi,Int.odd_mul.mpr ⟨odd,⟨j,by ring⟩⟩,dvd_mul_right _ _⟩
  · rintro ⟨lo,hi,on,⟨m,rfl⟩⟩
    obtain ⟨j,mj⟩ := (Int.odd_mul.mp on).2
    rw [mj] at lo hi ⊢
    exact mem_image.mpr ⟨j,(bounds j).mpr ⟨lo,hi⟩,rfl⟩

private theorem lattice_count {a b : ℝ} (ab : a ≤ b) :
    b-a-1 ≤ ((Icc ⌈a⌉ ⌊b⌋ : Finset ℤ).card:ℝ) ∧
      ((Icc ⌈a⌉ ⌊b⌋ : Finset ℤ).card:ℝ) ≤ b-a+1 := by
  have endBound : ⌈a⌉ ≤ ⌊b⌋+1 := Int.ceil_le.mpr (by
    push_cast
    linarith only [ab,Int.lt_floor_add_one b])
  have card : ((Icc ⌈a⌉ ⌊b⌋ : Finset ℤ).card:ℝ) = (⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) := by
    exact_mod_cast Int.card_Icc_of_le ⌈a⌉ ⌊b⌋ endBound
  rw [card]
  constructor
  · linarith only [Int.lt_floor_add_one b,Int.ceil_lt_add_one a]
  · linarith only [Int.floor_le b,Int.le_ceil a]

private theorem odd_multiples_count {a b : ℝ} (ab : a ≤ b) {d : ℤ} (dp : 0 < d) :
    (b-a)/(2*d)-1 ≤ ((oddMultiples d a b).card:ℝ) ∧
      ((oddMultiples d a b).card:ℝ) ≤ (b-a)/(2*d)+1 := by
  have dR : (0:ℝ) < d := by exact_mod_cast dp
  have inj : Set.InjOn (fun j : ℤ => d*(2*j+1)) ↑(quotientInterval d a b) := by
    intro j _ k _ eq
    have q := mul_left_cancel₀ (ne_of_gt dp) eq
    linarith only [q]
  unfold oddMultiples
  rw [card_image_of_injOn inj]
  have range := div_le_div_of_nonneg_right
    (sub_le_sub_right (div_le_div_of_nonneg_right ab dR.le) 1) (by norm_num : (0:ℝ)≤2)
  have c := lattice_count range
  have eq : (b/d-1)/2-(a/d-1)/2=(b-a)/(2*d) := by
    field_simp [ne_of_gt dR]
    ring
  simpa only [quotientInterval,eq] using c

private def wheel (a b : ℝ) : Finset ℤ :=
  (oddMultiples 1 a b).filter (fun n => ¬(9:ℤ)∣n ∧ ¬(25:ℤ)∣n ∧ ¬(49:ℤ)∣n)

private theorem wheel_identity (a b : ℝ) :
    ((wheel a b).card:ℝ) =
      ((oddMultiples 1 a b).card:ℝ)-((oddMultiples 9 a b).card:ℝ)-
      ((oddMultiples 25 a b).card:ℝ)-((oddMultiples 49 a b).card:ℝ)+
      ((oddMultiples 225 a b).card:ℝ)+((oddMultiples 441 a b).card:ℝ)+
      ((oddMultiples 1225 a b).card:ℝ)-((oddMultiples 11025 a b).card:ℝ) := by
  let T := oddMultiples 1 a b
  let indicator (d n : ℤ) : ℝ := if d ∣ n then 1 else 0
  have read (d : ℤ) (dp : 0<d) (odd : Odd d) :
      ((oddMultiples d a b).card:ℝ) = ∑ n∈T, indicator d n := by
    have eq : oddMultiples d a b = T.filter (fun n => d ∣ n) := by
      ext n
      unfold T
      rw [mem_filter,mem_oddMultiples dp odd,mem_oddMultiples (by decide : (0:ℤ)<1) (by decide : Odd (1:ℤ))]
      simp only [one_dvd,and_true]
      tauto
    simp [eq,indicator]
  have inter225 (n : ℤ) : (225:ℤ) ∣ n ↔ (9:ℤ)∣n ∧ (25:ℤ)∣n := by
    rw [← show GCDMonoid.lcm (9:ℤ) 25=225 by decide,_root_.lcm_dvd_iff]
  have inter441 (n : ℤ) : (441:ℤ) ∣ n ↔ (9:ℤ)∣n ∧ (49:ℤ)∣n := by
    rw [← show GCDMonoid.lcm (9:ℤ) 49=441 by decide,_root_.lcm_dvd_iff]
  have inter1225 (n : ℤ) : (1225:ℤ) ∣ n ↔ (25:ℤ)∣n ∧ (49:ℤ)∣n := by
    rw [← show GCDMonoid.lcm (25:ℤ) 49=1225 by decide,_root_.lcm_dvd_iff]
  have inter11025 (n : ℤ) : (11025:ℤ) ∣ n ↔ (9:ℤ)∣n ∧ ((25:ℤ)∣n ∧ (49:ℤ)∣n) := by
    rw [← show GCDMonoid.lcm (9:ℤ) 1225=11025 by decide,_root_.lcm_dvd_iff,inter1225]
  rw [read 1 (by decide) (by decide),read 9 (by decide) (by decide),
    read 25 (by decide) (by decide),read 49 (by decide) (by decide),
    read 225 (by decide) (by decide),read 441 (by decide) (by decide),
    read 1225 (by decide) (by decide),read 11025 (by decide) (by decide)]
  rw [←sum_sub_distrib,←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib,
    ←sum_add_distrib,←sum_add_distrib,←sum_sub_distrib]
  change ((T.filter _).card:ℝ) = _
  rw [← show (∑ n ∈ T, if ¬(9:ℤ)∣n ∧ ¬(25:ℤ)∣n ∧ ¬(49:ℤ)∣n then (1:ℝ) else 0) =
    ((T.filter (fun n => ¬(9:ℤ)∣n ∧ ¬(25:ℤ)∣n ∧ ¬(49:ℤ)∣n)).card:ℝ) by simp]
  refine sum_congr rfl (fun n _ => ?_)
  simp only [indicator,one_dvd,ite_true,inter225,inter441,inter1225,inter11025]
  by_cases p : (9:ℤ)∣n <;> by_cases q : (25:ℤ)∣n <;> by_cases r : (49:ℤ)∣n <;>
    norm_num [p,q,r]

/-- The exact eight progression estimates give the fixed wheel density
with an absolute endpoint discrepancy. -/
theorem card_le (S : Finset ℕ) {a b : ℝ} (ab : a ≤ b)
    (support : ∀ n∈S, a ≤ (n:ℝ) ∧ (n:ℝ) ≤ b ∧ Odd n ∧ Squarefree n) :
    (S.card:ℝ) ≤ (512/1225:ℝ)*(b-a)+8 := by
  let v : ℕ ↪ ℤ := ⟨Int.ofNat,fun _ _ eq => Int.ofNat.inj eq⟩
  have subset : S.map v ⊆ wheel a b := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_map.mp hn
    obtain ⟨lo,hi,odd,square⟩ := support m hm
    change (m:ℤ) ∈ wheel a b
    apply mem_filter.mpr
    refine ⟨(mem_oddMultiples (by decide) (by decide)).mpr
      ⟨by exact_mod_cast lo,by exact_mod_cast hi, by exact_mod_cast odd,one_dvd _⟩,?_⟩
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
    · exact (by decide : ¬ IsUnit (3:ℕ)) (square 3 (by exact_mod_cast h))
    · exact (by decide : ¬ IsUnit (5:ℕ)) (square 5 (by exact_mod_cast h))
    · exact (by decide : ¬ IsUnit (7:ℕ)) (square 7 (by exact_mod_cast h))
  have size : (S.card:ℝ) ≤ ((wheel a b).card:ℝ) := by
    simpa only [card_map,Nat.cast_le] using (Nat.cast_le.mpr (card_le_card subset) :
      ((S.map v).card:ℝ) ≤ ((wheel a b).card:ℝ))
  have c1 := (odd_multiples_count ab (d:=1) (by decide)).2
  have c9 := (odd_multiples_count ab (d:=9) (by decide)).1
  have c25 := (odd_multiples_count ab (d:=25) (by decide)).1
  have c49 := (odd_multiples_count ab (d:=49) (by decide)).1
  have c225 := (odd_multiples_count ab (d:=225) (by decide)).2
  have c441 := (odd_multiples_count ab (d:=441) (by decide)).2
  have c1225 := (odd_multiples_count ab (d:=1225) (by decide)).2
  have c11025 := (odd_multiples_count ab (d:=11025) (by decide)).1
  rw [wheel_identity] at size
  push_cast at c1 c9 c25 c49 c225 c441 c1225 c11025
  linarith only [size,c1,c9,c25,c49,c225,c441,c1225,c11025]

private theorem continuousOn_recip_sq {a b : ℝ} (ap : 0<a) (ab : a≤b) :
    ContinuousOn (fun t : ℝ => 1/t^2) [[a,b]] := by
  apply continuousOn_const.div (continuous_pow 2).continuousOn
  intro t ht
  rw [Set.uIcc_of_le ab] at ht
  exact pow_ne_zero _ (ne_of_gt (ap.trans_le ht.1))

private theorem integral_recip_sq {a b : ℝ} (ap : 0<a) (ab : a≤b) :
    (∫ t in a..b, 1/t^2) = 1/a-1/b := by
  have nz : (0:ℝ) ∉ [[a,b]] := by
    rw [Set.uIcc_of_le ab]
    exact fun h => (not_le_of_gt ap) h.1
  have h := integral_zpow (a:=a) (b:=b) (n:=-2) (Or.inr ⟨by decide,nz⟩)
  norm_num [zpow_neg,one_div] at h ⊢
  linarith only [h]

/-- An arbitrary finite support is sufficient. The count bound is paid
once by applying Abel summation to the reciprocal weight. -/
theorem reciprocal_from_count (S : Finset ℕ) (coord : ℕ → ℝ)
    {a b D C : ℝ} (ap : 0<a) (ab : a≤b)
    (support : ∀ n∈S, coord n ∈ Set.Icc a b)
    (cumulative : ∀ t ∈ Set.Icc a b,
      ((S.filter (fun n => coord n ≤ t)).card:ℝ) ≤ D*(t-a)+C) :
    (∑ n∈S,1/coord n) ≤ D*(log b-log a)+C/a := by
  let W (n : ℕ) (t : ℝ) := (Set.Ioi (coord n)).indicator (fun t => 1/t^2) t
  have bp : 0<b := ap.trans_le ab
  have kernel := continuousOn_recip_sq ap ab
  have integ (n : ℕ) : IntervalIntegrable (W n) volume a b := by
    constructor
    · exact kernel.intervalIntegrable.1.indicator (t:=Set.Ioi (coord n)) measurableSet_Ioi
    · exact kernel.intervalIntegrable.2.indicator (t:=Set.Ioi (coord n)) measurableSet_Ioi
  have payoff (n : ℕ) (hn : n∈S) :
      (∫ t in a..b,W n t) = 1/coord n-1/b := by
    obtain ⟨lo,hi⟩ := support n hn
    have eq : Set.Ioi (coord n) ∩ Set.Ioc a b = Set.Ioc (coord n) b := by
      ext t
      simp only [Set.mem_inter_iff,Set.mem_Ioi,Set.mem_Ioc]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,lo.trans_lt h.1,h.2⟩⟩
    unfold W
    rw [intervalIntegral.integral_of_le ab,MeasureTheory.integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,eq,←intervalIntegral.integral_of_le hi,
      integral_recip_sq (ap.trans_le lo) hi]
  have point (t : ℝ) (ht : t ∈ Set.Icc a b) :
      ∑ n∈S,W n t ≤ (D*(t-a)+C)*(1/t^2) := by
    have read : (∑ n∈S,W n t) = ((S.filter (fun n => coord n < t)).card:ℝ)*(1/t^2) := by
      simp [W,Set.indicator,←sum_filter,sum_const,nsmul_eq_mul]
    rw [read]
    have sub : S.filter (fun n => coord n < t) ⊆ S.filter (fun n => coord n ≤ t) := by
      intro n hn
      obtain ⟨member,below⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨member,below.le⟩
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card sub)).trans
      (cumulative t ht)) (by positivity)
  have sumInteg : IntervalIntegrable (fun t => ∑ n∈S,W n t) volume a b := by
    have eq : (fun t => ∑ n∈S,W n t) = ∑ n∈S,W n := by
      funext t
      rw [Finset.sum_apply]
    rw [eq]
    exact IntervalIntegrable.sum S (fun n _ => integ n)
  have bound : (∑ n∈S, (1/coord n-1/b)) ≤ ∫ t in a..b, (D*(t-a)+C)*(1/t^2) := by
    calc
      _ = ∑ n∈S, ∫ t in a..b,W n t := sum_congr rfl (fun n hn => (payoff n hn).symm)
      _ = ∫ t in a..b,∑ n∈S,W n t := (intervalIntegral.integral_finsetSum (fun n _ => integ n)).symm
      _ ≤ _ := intervalIntegral.integral_mono_on ab sumInteg
        ((((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).add
          continuousOn_const).mul kernel).intervalIntegrable) point
  have invCont : ContinuousOn (fun t : ℝ => t⁻¹) [[a,b]] := by
    apply continuousOn_id.inv₀
    intro t ht
    rw [Set.uIcc_of_le ab] at ht
    exact ne_of_gt (ap.trans_le ht.1)
  have read : (∫ t in a..b,(D*(t-a)+C)*(1/t^2)) =
      D*(log b-log a)+(C-D*a)*(1/a-1/b) := by
    calc
      _ = ∫ t in a..b,D*t⁻¹+(C-D*a)*(1/t^2) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le ab] at ht
        field_simp [ne_of_gt (ap.trans_le ht.1)]
        ring
      _ = _ := by
        have fst : IntervalIntegrable (fun t => D*t⁻¹) volume a b :=
          invCont.intervalIntegrable.const_mul D
        have snd : IntervalIntegrable (fun t => (C-D*a)*(1/t^2)) volume a b :=
          kernel.intervalIntegrable.const_mul (C-D*a)
        rw [intervalIntegral.integral_add fst snd,intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul,integral_inv_of_pos ap bp,log_div bp.ne' ap.ne',
          integral_recip_sq ap ab]
  have whole : S.filter (fun n => coord n≤b) = S :=
    filter_eq_self.mpr fun n hn => (support n hn).2
  have endCount : (S.card:ℝ) ≤ D*(b-a)+C := by
    simpa only [whole] using cumulative b ⟨ab,le_rfl⟩
  have finish := add_le_add bound (div_le_div_of_nonneg_right endCount bp.le)
  rw [read,sum_sub_distrib,sum_const,nsmul_eq_mul] at finish
  convert finish using 1 <;> field_simp [ap.ne',bp.ne'] <;> ring

/-- Harmonic mass of any subset of odd squarefree numbers. Grouping the
same sieve over every interval gives the bulk coefficient $512/1225$. -/
theorem reciprocal_sum_le (S : Finset ℕ) {a b : ℝ} (ap : 0<a) (ab : a≤b)
    (support : ∀ n∈S, a ≤ (n:ℝ) ∧ (n:ℝ) ≤ b ∧ Odd n ∧ Squarefree n) :
    (∑ n∈S,1/(n:ℝ)) ≤ (512/1225:ℝ)*(log b-log a)+8/a :=
  reciprocal_from_count S (fun n => (n:ℝ)) ap ab
    (fun n hn => ⟨(support n hn).1,(support n hn).2.1⟩) fun t ht =>
    card_le _ ht.1 (fun n hn => by
      obtain ⟨inside,hi⟩ := mem_filter.mp hn
      exact ⟨(support n inside).1,hi,(support n inside).2.2⟩)

#print axioms reciprocal_sum_le

end
end OppermannP2.SquarefreeHarmonicDensity
