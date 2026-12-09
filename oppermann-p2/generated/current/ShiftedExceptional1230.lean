import ShiftedExceptional

/-! At any admissible long cap, the low-mark support partitions into the
same occupied boxes. The two exceptional classes share a direct bound
on the actual tent error, requiring no prime mass or Fourier estimate. -/

namespace OppermannP2.ShiftedExceptional1230

open Finset Real TentTailCount ScoreSieveShiftedMass ScoreSievePhysicalAxes ScoreSieveShiftedAssembly
open OccupiedSupport (sourceAt pairsAt boxesAt selectedAt payoffAt pairs_at_shift_mono)
open ShiftedActualProjection (pointsAt index coefficientAt)
open ScoreSievePhysical (markWeight_bounds mem_markedPrimes)
open ScoreSieveWordMasks (actualKey bin)
open EulerScoreLaw (law)
open LegendreP2.FullScore (Cell)
open TailHeight (height2 height2_log)
open PrefixCrossedMomentsAudit (dyad)
open private dyad_pos dyad_add pow_dyad dyad_order from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private mean_sum from OppermannP2.Analytic.HeadTail.PrefixAssemblyAudit
open private right_of_log2 card_mul_cap dyad_at_height units from ShiftedExceptional
open scoped Classical

noncomputable section

abbrev boundary : ℝ := 0.4444

def boxContributionAt (n A B s : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (k : Cell) : ℝ :=
  ∑ x ∈ pointsAt n s b terminal k,
    coefficientAt n s b terminal x * ScoreSieveOddTent.discrepancy (B-A) A (x.1*x.2)

def paymentAt (n A B : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (T : Finset Cell) : ℝ :=
  ∑ k ∈ T, |triangularMean (shiftWidth (logReference n))
    (fun s => boxContributionAt n A B s b terminal k)|

/-- Tiny long-axis boxes include every box excluded by the Fourier cutoff. -/
def tinyBoxes (n : ℕ) (b : ℝ) (terminal : ℕ → ℤ) : Finset Cell :=
  (boxesAt n 0 b terminal).filter (fun k => (k.1:ℝ) ≤ 0.1*height2 n)

/-- The unit short-axis boxes remaining after the tiny cutoff. -/
def wholeBoxes (n : ℕ) (b : ℝ) (terminal : ℕ → ℤ) : Finset Cell :=
  (boxesAt n 0 b terminal).filter (fun k => 0.1*height2 n < (k.1:ℝ) ∧ k.2=0)

/-- The boxes whose nonunit short axes require Fourier transport. -/
def fourierBoxes (n : ℕ) (b : ℝ) (terminal : ℕ → ℤ) : Finset Cell :=
  (boxesAt n 0 b terminal).filter (fun k => 0.1*height2 n < (k.1:ℝ) ∧ 0<k.2)

theorem sum_three_box_classes (n : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (f : Cell → ℝ) :
    (∑ k∈boxesAt n 0 b terminal, f k) = (∑ k∈tinyBoxes n b terminal, f k) +
      (∑ k∈wholeBoxes n b terminal, f k) + ∑ k∈fourierBoxes n b terminal, f k := by
  rw [tinyBoxes,wholeBoxes,fourierBoxes,sum_filter,sum_filter,sum_filter,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases tiny : (k.1:ℝ) ≤ 0.1*height2 n
  · simp only [tiny,not_lt_of_ge tiny, false_and,ite_true,ite_false,add_zero]
  · have cross := lt_of_not_ge tiny
    by_cases unit : k.2=0
    · simp [tiny,cross,unit]
    · simp [tiny,cross,unit,Nat.pos_of_ne_zero unit]

theorem low_eq_sum_boxes (n A B s : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (cut : 3 ≤ cutoff n) :
    (∑ a∈sourceAt n s b terminal,payoffAt n A B b terminal a) = ∑ k ∈ boxesAt n 0 b terminal, boxContributionAt n A B s b terminal k := by
  have physical : ∑ x ∈ pairsAt n s b terminal,
      coefficientAt n s b terminal x * ScoreSieveOddTent.discrepancy (B-A) A (x.1*x.2) =
      (∑ a∈sourceAt n s b terminal,payoffAt n A B b terminal a) := by
    unfold pairsAt physicalSupport
    have valid (a : MarkedAxes) (ha : a ∈ sourceAt n s b terminal) :
        Admissible (ordinarySet (reference n)) a := admissible_at cut (mem_filter.mp ha).1
    rw [sum_image (fun a ha b hb eq => encode_injOn (ordinarySet_primes _) (valid a ha) (valid b hb) eq)]
    apply sum_congr rfl
    intro a ha
    have mem : encode a ∈ pairsAt n s b terminal := mem_image_of_mem encode ha
    rw [coefficientAt,ite_eq_left mem,decode_encode (valid a ha) (ordinarySet_primes _)]
    rfl
  rw [← physical]
  exact (sum_fiberwise_of_maps_to
    (fun x hx => mem_image_of_mem index (pairs_at_shift_mono (Nat.zero_le s) hx)) _).symm

theorem abs_mean_le_classes (n A B : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (cut : 3 ≤ cutoff n) :
    |triangularMean (shiftWidth (logReference n)) (fun s => (∑ a∈sourceAt n s b terminal,payoffAt n A B b terminal a))| ≤
      paymentAt n A B b terminal (tinyBoxes n b terminal) + paymentAt n A B b terminal (wholeBoxes n b terminal) +
        paymentAt n A B b terminal (fourierBoxes n b terminal) := by
  rw [funext (fun s => low_eq_sum_boxes n A B s b terminal cut), mean_sum]
  exact (abs_sum_le_sum_abs _ _).trans_eq (sum_three_box_classes n b terminal _)

private theorem coefficient_unit {n s : ℕ} {terminal : ℕ → ℤ} {a : MarkedAxes} {b : ℝ}
    (height : 4 ≤ logReference n) (active : a ∈ selectedAt n s b terminal) :
    |weightAt (reference n) (HeadTailSelection.selector (reference n) b) (actualKey terminal) a| ≤ 1 := by
  rw [weight_at_factorized active]
  have mark : a.1 ∈ allMarks (reference n) := (mem_supportAt.mp active).1
  have main : |markCoefficient (reference n) a.1| ≤ 1 := by
    rcases mem_insert.mp mark with unit | prime
    · norm_num [markCoefficient,unit]
    · have limits := markWeight_bounds (by linarith only [height] : 0 < logReference n) prime
      rw [markCoefficient,ite_eq_right (mem_markedPrimes.mp prime).1.ne_one,abs_neg,abs_of_pos limits.1]
      exact limits.2.trans (by norm_num)
  let w (i : ℕ) := (Nat.choose ((bin a.2.1 (actualKey terminal) i).card +
      (bin a.2.2 (actualKey terminal) i).card) (bin a.2.1 (actualKey terminal) i).card : ℝ)⁻¹
  have w0 (i : ℕ) : 0 ≤ w i := by unfold w; positivity
  have w1 (i : ℕ) : w i ≤ 1 := by
    unfold w
    apply inv_le_one_of_one_le₀
    exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
  have productOne : |∏ i ∈ a.2.1.image (actualKey terminal) ∩ a.2.2.image (actualKey terminal), w i| ≤ 1 := by
    rw [abs_of_nonneg (prod_nonneg (fun i _ => w0 i))]
    exact prod_le_one₀ (fun i _ => w0 i) (fun i _ => w1 i)
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one]
  exact (mul_le_mul main productOne (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Each accepted point is charged once in its zero-shift dyadic box. -/
private theorem sum_actual_cap {n A B : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (wide : 2 ≤ B-A) (cut : 3 ≤ cutoff n)
    (height : 4 ≤ logReference n) (bhi : b ≤ 0.467)
    (choices : ∀ p∈ordinarySet (reference n), ∃ w>0,(terminal p,w)∈law p)
    (K : Finset Cell) :
    (∑ k∈K, |triangularMean (shiftWidth (logReference n)) (fun s => boxContributionAt n A B s b terminal k)|) ≤
      ∑ x∈(pairsAt n 0 b terminal).filter (fun x => index x∈K),
        (x.1:ℝ)*x.2/(2*(halfRadius (B-A):ℝ)) := by
  let r : ℝ := halfRadius (B-A)
  let P := (pairsAt n 0 b terminal).filter (fun x => index x∈K)
  let price (x : Cell) := (x.1:ℝ)*x.2/(2*r)
  have xp : 0 < reference n := by positivity
  have center : reference n/2 ≤ A := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have twoN : 2*n ≤ n^2 := by simpa only [pow_two,Nat.mul_comm] using Nat.mul_le_mul_right n hn
    exact_mod_cast (show n^2+2*n ≤ A*2 by omega)
  have logTwo : log (2:ℝ) ≤ 1 := log_two_lt_d9.le.trans (by norm_num)
  have localPoint (k : Cell) (s : ℕ) (x : Cell) (hx : x∈pointsAt n s b terminal k) :
      |coefficientAt n s b terminal x*ScoreSieveOddTent.discrepancy (B-A) A (x.1*x.2)| ≤ price x := by
    have physical := (mem_filter.mp hx).1
    obtain ⟨a,asrc,eq⟩ := mem_image.mp physical
    have member := (mem_filter.mp asrc).1
    have valid := admissible_at cut member
    have ord := encoded_odd valid (ordinarySet_odd _)
    rw [eq] at ord
    have positiveModulus := Nat.mul_pos ord.1.pos ord.2.pos
    obtain ⟨_,_,_,_,_,logs⟩ := OccupiedBoxGeometry.source_geometry_at
      (by linarith only [height]) bhi choices asrc
    rw [eq] at logs
    have fit : (x.1*x.2:ℕ) ≤ A := by
      have pp : 0 < (x.1:ℝ) := Nat.cast_pos.mpr ord.1.pos
      have qp : 0 < (x.2:ℝ) := Nat.cast_pos.mpr ord.2.pos
      have cap : log ((x.1:ℝ)*x.2) ≤ log (reference n/2) := by
        rw [log_mul pp.ne' qp.ne', log_div xp.ne' (by norm_num : (2:ℝ)≠0)]
        linarith only [logs,height,logTwo]
      have v := (log_le_log_iff (mul_pos pp qp) (by positivity : 0<reference n/2)).mp cap
      exact_mod_cast v.trans center
    unfold coefficientAt
    rw [ite_eq_left physical,←eq,decode_encode valid (ordinarySet_primes _),eq,abs_mul]
    have d := (ScoreSieveOddTent.abs_discrepancy_le wide (ord.1.mul ord.2) positiveModulus fit).trans (min_le_right _ _)
    exact (mul_le_mul (coefficient_unit height member) d (abs_nonneg _) zero_le_one).trans_eq (by
      unfold price r
      push_cast
      ring)
  have box (k : Cell) (s : ℕ) : |boxContributionAt n A B s b terminal k| ≤ ∑ x∈pointsAt n 0 b terminal k, price x := by
    unfold boxContributionAt
    refine ((abs_sum_le_sum_abs ..).trans (sum_le_sum (localPoint k s))).trans ?_
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨px,ix⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨pairs_at_shift_mono (Nat.zero_le s) px,ix⟩
    · intro x _ _
      unfold price
      positivity
  have means (k : Cell) : |triangularMean (shiftWidth (logReference n)) (fun s => boxContributionAt n A B s b terminal k)| ≤
      ∑ x∈pointsAt n 0 b terminal k, price x := by
    have posW : 0 < shiftWidth (logReference n) := by simp [shiftWidth]
    apply abs_le.mpr
    constructor
    · rw [←mean_const posW (-(∑ x∈pointsAt n 0 b terminal k, price x))]
      exact mean_mono (fun u _ v _ => (abs_le.mp (box k (u+v))).1)
    · rw [←mean_const posW (∑ x∈pointsAt n 0 b terminal k, price x)]
      exact mean_mono (fun u _ v _ => (abs_le.mp (box k (u+v))).2)
  refine (sum_le_sum (fun k _ => means k)).trans_eq ?_
  change (∑ k∈K,∑ x∈pointsAt n 0 b terminal k, price x) = ∑ x∈P, price x
  rw [←sum_fiberwise_of_maps_to (fun x hx => (mem_filter.mp hx).2) price]
  apply sum_congr rfl
  intro k hk
  congr 1
  ext x
  simp only [pointsAt,mem_filter]
  exact ⟨fun s => ⟨⟨s.1,s.2 ▸ hk⟩,s.2⟩,fun s => ⟨s.1.1,s.2⟩⟩

private theorem pair_bounds {n : ℕ} {terminal : ℕ → ℤ} {x : Cell}
    (height : 4 ≤ logReference n) (cut : 3 ≤ cutoff n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (px : x∈pairsAt n 0 boundary terminal) :
    0 < x.1 ∧ 0 < x.2 ∧ (x.1:ℝ) ≤ dyad (0.1584*height2 n) ∧ (x.2:ℝ) ≤ dyad (0.4444*height2 n) := by
  obtain ⟨a,asrc,eq⟩ := mem_image.mp px
  have adm := admissible_at cut (mem_filter.mp asrc).1
  have odd := encoded_odd adm (ordinarySet_odd _)
  rw [eq] at odd
  obtain ⟨_,_,_,short,long,_⟩ := OccupiedBoxGeometry.source_geometry_at
    (by linarith only [height]) (by norm_num [boundary]) choices asrc
  rw [eq] at short long
  have rp : 0 < (x.1:ℝ) := by exact_mod_cast odd.1.pos
  have cp : 0 < (x.2:ℝ) := by exact_mod_cast odd.2.pos
  refine ⟨odd.1.pos,odd.2.pos,(log_le_log_iff rp (dyad_pos _)).mp ?_,(log_le_log_iff cp (dyad_pos _)).mp ?_⟩
  · rw [dyad_at_height]
    simpa only [show 3*(0.55-boundary)/2=(0.1584:ℝ) by norm_num [boundary]] using short
  · rw [dyad_at_height]
    exact long

theorem tiny_on_ray {n A B : ℕ} {terminal : ℕ → ℤ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (wide : 2 ≤ B-A) (cut : 3 ≤ cutoff n)
    (height : 4 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (rad : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ)) :
    paymentAt n A B boundary terminal (tinyBoxes n boundary terminal) ≤
      4*dyad (0.5168*height2 n)/(2*(halfRadius (B-A):ℝ)) := by
  let h := height2 n
  let r : ℝ := halfRadius (B-A)
  let M := dyad (0.1584*h)
  let N := 2*dyad (0.1*h)
  let T := (pairsAt n 0 boundary terminal).filter (fun x => index x∈tinyBoxes n boundary terminal)
  have rpos : 0 < r := (mul_pos (by norm_num) (dyad_pos _)).trans_le rad
  have direct := sum_actual_cap (b:=boundary) hn ha wide cut height (by norm_num [boundary]) choices (tinyBoxes n boundary terminal)
  have support (x : Cell) (hx : x ∈ T) : 0 < x.1 ∧ (x.1:ℝ)≤M ∧ 0 < x.2 ∧ (x.2:ℝ) ≤ N := by
    obtain ⟨phys,box⟩ := mem_filter.mp hx
    obtain ⟨row0,col0,rowCap,_⟩ := pair_bounds height cut choices phys
    have long := (mem_filter.mp box).2
    change (x.2.log2:ℝ) ≤ 0.1*h at long
    exact ⟨row0,rowCap,col0,(right_of_log2 col0).le.trans (mul_le_mul_of_nonneg_left (dyad_order long) (by norm_num))⟩
  have count := card_mul_cap T (dyad_pos _).le (mul_nonneg (by norm_num) (dyad_pos _).le) rpos support
  have same : (M*N)^2 = 4*dyad (0.5168*h) := by
    have product : M*N=2*dyad (0.2584*h) := by
      unfold M N
      rw [mul_comm (dyad (0.1584*h)),mul_assoc,←dyad_add,show 0.1*h+0.1584*h=0.2584*h by ring]
    rw [product,mul_pow,pow_dyad,show 0.2584*h*(2:ℕ)=0.5168*h by push_cast; ring]
    norm_num
  rw [same] at count
  exact direct.trans count

theorem whole_on_ray {n A B : ℕ} {terminal : ℕ → ℤ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (wide : 2 ≤ B-A) (cut : 3 ≤ cutoff n)
    (height : 4 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (rad : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ)) :
    paymentAt n A B boundary terminal (wholeBoxes n boundary terminal) ≤
      dyad (0.8888*height2 n)/(2*(halfRadius (B-A):ℝ)) := by
  let h := height2 n
  let r : ℝ := halfRadius (B-A)
  let N := dyad (0.4444*h)
  let T := (pairsAt n 0 boundary terminal).filter (fun x => index x∈wholeBoxes n boundary terminal)
  have rpos : 0 < r := (mul_pos (by norm_num) (dyad_pos _)).trans_le rad
  have direct := sum_actual_cap (b:=boundary) hn ha wide cut height (by norm_num [boundary]) choices (wholeBoxes n boundary terminal)
  have support (x : Cell) (hx : x∈T) : 0 < x.1 ∧ (x.1:ℝ)≤1 ∧ 0 < x.2 ∧ (x.2:ℝ)≤N := by
    obtain ⟨phys,box⟩ := mem_filter.mp hx
    obtain ⟨row0,col0,_,colCap⟩ := pair_bounds height cut choices phys
    have eq : x.1.log2=0 := (mem_filter.mp box).2.2
    have u := ((Nat.log2_eq_iff row0.ne').mp eq).2
    have unit : x.1=1 := by norm_num at u; omega
    exact ⟨row0,by simp [unit],col0,colCap⟩
  have count := card_mul_cap T (show 0 ≤ (1:ℝ) by norm_num) (dyad_pos _).le rpos support
  have same : ((1:ℝ)*N)^2 = 1*dyad (0.8888*h) := by
    rw [one_mul,one_mul,show N=dyad (0.4444*h) by rfl,pow_dyad]
    congr 1
    push_cast
    ring
  rw [same] at count
  change paymentAt n A B boundary terminal (wholeBoxes n boundary terminal) ≤ dyad (0.8888*h)/(2*r)
  simpa only [paymentAt,one_mul] using direct.trans count

private theorem direct_ray_fee {h L r factor : ℝ} (height : 1077 ≤ h)
    (scale : L = h*log 2) (lp : 0 < L) (rp : 0 < r)
    (factor0 : 0 ≤ factor) (factor_cap : factor ≤ 256)
    (rad : 0.4949*dyad (h/2) ≤ r) :
    factor*dyad (0.8888*h)/(2*r) ≤
      (r/L)*(0.000000000000000000000000000001*0.56/(31/250)) := by
  have rad' : 0.4851*dyad (h/2) ≤ r :=
    (mul_le_mul_of_nonneg_right (by norm_num) (dyad_pos _).le).trans rad
  have direct := units lp rp factor0 rad' (rate:=0.8888)
  rw [show (0.8888-1:ℝ) = -0.1112 by norm_num] at direct
  have decay := FeeWeightedInverse.anchored (h₀:=1077) (rate:=-0.1112) (by norm_num) height 1
    (by norm_num; linarith only [log_two_gt_d9])
  rw [pow_one] at decay
  have start : dyad (-0.1112*1077) ≤ 1/(2:ℝ)^119 := by
    apply (dyad_order (by norm_num : (-0.1112:ℝ)*1077 ≤ -(119:ℕ))).trans_eq
    unfold dyad
    rw [rpow_neg (by norm_num : (0:ℝ)≤2),rpow_natCast,one_div]
  have envelope : (factor*L/(2*(0.4851:ℝ)^2))*dyad (-0.1112*h) ≤
      (0.000000000000000000000000000001*0.56/(31/250):ℝ) := by
    calc
      _ ≤ (256*L/(2*(0.4851:ℝ)^2))*dyad (-0.1112*h) := by
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right factor_cap lp.le) (by norm_num))
          (dyad_pos _).le
      _ ≤ _ := by
        rw [scale,
          show 256*(h*log 2)/(2*(0.4851:ℝ)^2) =
            (256*(1077*log 2)/(2*(0.4851:ℝ)^2))*(h/1077) by ring,
          mul_assoc]
        refine (mul_le_mul_of_nonneg_left (decay.trans start)
          (by positivity : 0 ≤ 256*(1077*log 2)/(2*(0.4851:ℝ)^2))).trans ?_
        norm_num
        linarith only [log_two_lt_d9]
  exact direct.trans (mul_le_mul_of_nonneg_left envelope (div_nonneg rp.le lp.le))

/-- Both exceptional classes are negligible at one common geometric
rate, with no hypothesis on the distribution of primes. -/
theorem exceptional_on_ray_1077 {n A B : ℕ} {terminal : ℕ → ℤ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (wide : 2 ≤ B-A) (cut : 3 ≤ cutoff n)
    (height : 1077 ≤ height2 n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (rad : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ)) :
    paymentAt n A B boundary terminal (tinyBoxes n boundary terminal) +
      paymentAt n A B boundary terminal (wholeBoxes n boundary terminal) ≤
      ((halfRadius (B-A):ℝ)/logReference n)*(0.000000000000000000000000000001*0.56/(31/250)) := by
  let h := height2 n
  let L := logReference n
  let r : ℝ := halfRadius (B-A)
  have lg : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have logL := mul_le_mul_of_nonneg_right height lg
  rw [height2_log] at logL
  have low : 4 ≤ L := by linarith only [logL,Real.log_two_gt_d9]
  have lp : 0 < L := (by norm_num : (0:ℝ)<4).trans_le low
  have rp : 0 < r := (mul_pos (by norm_num) (dyad_pos _)).trans_le rad
  have hp : 0 ≤ h := (by norm_num : (0:ℝ) ≤ 1077).trans height
  have price := add_le_add (tiny_on_ray hn ha wide cut low choices rad) (whole_on_ray hn ha wide cut low choices rad)
  have factor : dyad (0.5168*h) ≤ dyad (0.8888*h) := dyad_order (by linarith only [hp])
  have bound : 4*dyad (0.5168*h)/(2*r) + dyad (0.8888*h)/(2*r) ≤ 5*dyad (0.8888*h)/(2*r) := by
    rw [←add_div]
    exact div_le_div_of_nonneg_right (by linarith only [factor]) (by positivity)
  exact price.trans (bound.trans
    (direct_ray_fee height (height2_log n).symm lp rp (by norm_num) (by norm_num) rad))

theorem exceptional_on_ray {n A B : ℕ} {terminal : ℕ → ℤ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (wide : 2 ≤ B-A) (cut : 3 ≤ cutoff n)
    (height : 1230 ≤ height2 n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (rad : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ)) :
    paymentAt n A B boundary terminal (tinyBoxes n boundary terminal) +
      paymentAt n A B boundary terminal (wholeBoxes n boundary terminal) ≤
      ((halfRadius (B-A):ℝ)/logReference n)*(0.000000000000000000000000000001*0.56/(31/250)) :=
  exceptional_on_ray_1077 hn ha wide cut ((by norm_num : (1077:ℝ) ≤ 1230).trans height) choices rad

/-- A small short index may be charged directly even if its long index
belongs to the main Fourier range. -/
theorem short_below_four_on_ray_1077 {n A B : ℕ} {terminal : ℕ → ℤ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (wide : 2 ≤ B-A) (cut : 3 ≤ cutoff n)
    (height : 1077 ≤ height2 n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (rad : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (K : Finset Cell) (short : ∀ k∈K,k.2 < 4) :
    paymentAt n A B boundary terminal K ≤
      ((halfRadius (B-A):ℝ)/logReference n)*(0.000000000000000000000000000001*0.56/(31/250)) := by
  let h := height2 n
  let L := logReference n
  let r : ℝ := halfRadius (B-A)
  let N := dyad (0.4444*h)
  let P := (pairsAt n 0 boundary terminal).filter (fun x => index x∈K)
  have logL := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
  rw [height2_log] at logL
  have low : 4 ≤ L := by linarith only [logL,Real.log_two_gt_d9]
  have lp : 0 < L := (by norm_num : (0:ℝ)<4).trans_le low
  have rp : 0 < r := (mul_pos (by norm_num) (dyad_pos _)).trans_le rad
  have direct := sum_actual_cap (b:=boundary) hn ha wide cut low (by norm_num [boundary]) choices K
  have support (x : Cell) (hx : x∈P) : 0 < x.1 ∧ (x.1:ℝ) ≤ 16 ∧ 0 < x.2 ∧ (x.2:ℝ) ≤ N := by
    obtain ⟨physical,box⟩ := mem_filter.mp hx
    obtain ⟨row0,col0,_,cap⟩ := pair_bounds low cut choices physical
    have power : (2:ℕ)^(x.1.log2+1) ≤ 2^4 :=
      Nat.pow_le_pow_right (by decide) (short (index x) box)
    have rowCap := ((Nat.log2_eq_iff row0.ne').mp (rfl : x.1.log2=x.1.log2)).2.le.trans power
    exact ⟨row0,by exact_mod_cast rowCap,col0,cap⟩
  have count := card_mul_cap P (by norm_num : (0:ℝ) ≤ 16) (dyad_pos _).le rp support
  have same : ((16:ℝ)*N)^2 = 256*dyad (0.8888*h) := by
    rw [mul_pow,show N=dyad (0.4444*h) by rfl,pow_dyad]
    norm_num
    ring_nf
  rw [same] at count
  exact direct.trans (count.trans
    (direct_ray_fee height (height2_log n).symm lp rp (by norm_num) (by norm_num) rad))

theorem short_below_four_on_ray {n A B : ℕ} {terminal : ℕ → ℤ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (wide : 2 ≤ B-A) (cut : 3 ≤ cutoff n)
    (height : 1230 ≤ height2 n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (rad : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (K : Finset Cell) (short : ∀ k∈K,k.2 < 4) :
    paymentAt n A B boundary terminal K ≤
      ((halfRadius (B-A):ℝ)/logReference n)*(0.000000000000000000000000000001*0.56/(31/250)) :=
  short_below_four_on_ray_1077 hn ha wide cut ((by norm_num : (1077:ℝ) ≤ 1230).trans height)
    choices rad K short

#print axioms abs_mean_le_classes
#print axioms exceptional_on_ray_1077
#print axioms short_below_four_on_ray_1077

end
end OppermannP2.ShiftedExceptional1230
