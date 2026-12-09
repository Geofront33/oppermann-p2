import LoweredThresholdBridge1398
import FeeWeightedInverse
import ShiftedActualProjection
import Batteries.Tactic.OpenPrivate

/-! The low-mark partition and the small and one-axis contributions.
All payments use the original physical support. -/

namespace OppermannP2.ShiftedExceptional

open Finset Real TentTailCount ScoreSieveShiftedMass ScoreSievePhysicalAxes ScoreSieveShiftedAssembly
open OccupiedSupport (source pairs boxes)
open ShiftedActualProjection (points index coefficient)
open HeadTailHighMarkSupport (choose selected)
open HeadTailHighMarkRemainder (payoff)
open LoweredThresholdBridge1398 (lowContribution)
open ScoreSievePhysical (markWeight_bounds mem_markedPrimes)
open ScoreSieveWordMasks (actualKey bin)
open EulerScoreLaw (law)
open LegendreP2.FullScore (Cell)
open TailHeight (height2 height2_log)
open PrefixCrossedMomentsAudit (dyad)
open private dyad_pos dyad_add pow_dyad dyad_order from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private mean_sum from OppermannP2.Analytic.HeadTail.PrefixAssemblyAudit
open scoped Classical

noncomputable section

def boxContribution (n A B s : ℕ) (terminal : ℕ → ℤ) (k : Cell) : ℝ :=
  ∑ x ∈ points n s terminal k,
    coefficient n s terminal x * ScoreSieveOddTent.discrepancy (B-A) A (x.1*x.2)

def payment (n A B : ℕ) (terminal : ℕ → ℤ) (T : Finset Cell) : ℝ :=
  ∑ k ∈ T, |triangularMean (shiftWidth (logReference n))
    (fun s => boxContribution n A B s terminal k)|

/-- Tiny long-axis boxes include every box excluded by the Fourier cutoff. -/
def tinyBoxes (n : ℕ) (terminal : ℕ → ℤ) : Finset Cell :=
  (boxes n 0 terminal).filter (fun k => (k.1:ℝ) ≤ 0.1*height2 n)

/-- The unit short-axis boxes remaining after the tiny cutoff. -/
def wholeBoxes (n : ℕ) (terminal : ℕ → ℤ) : Finset Cell :=
  (boxes n 0 terminal).filter (fun k => 0.1*height2 n < (k.1:ℝ) ∧ k.2=0)

/-- The boxes whose nonunit short axes require Fourier transport. -/
def fourierBoxes (n : ℕ) (terminal : ℕ → ℤ) : Finset Cell :=
  (boxes n 0 terminal).filter (fun k => 0.1*height2 n < (k.1:ℝ) ∧ 0<k.2)

theorem sum_three_box_classes (n : ℕ) (terminal : ℕ → ℤ) (f : Cell → ℝ) :
    (∑ k∈boxes n 0 terminal, f k) = (∑ k∈tinyBoxes n terminal, f k) +
      (∑ k∈wholeBoxes n terminal, f k) + ∑ k∈fourierBoxes n terminal, f k := by
  rw [tinyBoxes,wholeBoxes,fourierBoxes,sum_filter,sum_filter,sum_filter,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases tiny : (k.1:ℝ) ≤ 0.1*height2 n
  · simp only [tiny,not_lt_of_ge tiny, false_and,ite_true,ite_false,add_zero]
  · have cross := lt_of_not_ge tiny
    by_cases unit : k.2=0
    · simp [tiny,cross,unit]
    · simp [tiny,cross,unit,Nat.pos_of_ne_zero unit]

theorem source_sub_zero (n s : ℕ) (terminal : ℕ → ℤ) : source n s terminal ⊆ source n 0 terminal := by
  exact OccupiedSupport.source_at_shift_mono (Nat.zero_le s)

theorem pairs_sub_zero (n s : ℕ) (terminal : ℕ → ℤ) :
    pairs n s terminal ⊆ pairs n 0 terminal :=
  image_subset_image (source_sub_zero n s terminal)

theorem low_eq_sum_boxes (n A B s : ℕ) (terminal : ℕ → ℤ) (cut : 3 ≤ cutoff n) :
    lowContribution n A B s terminal = ∑ k ∈ boxes n 0 terminal, boxContribution n A B s terminal k := by
  have physical : ∑ x ∈ pairs n s terminal,
      coefficient n s terminal x * ScoreSieveOddTent.discrepancy (B-A) A (x.1*x.2) =
      lowContribution n A B s terminal := by
    change (∑ x ∈ (source n s terminal).image encode,
      coefficient n s terminal x * ScoreSieveOddTent.discrepancy (B-A) A (x.1*x.2)) = _
    have valid (a : MarkedAxes) (ha : a ∈ source n s terminal) :
        Admissible (ordinarySet (reference n)) a := admissible_at cut (mem_filter.mp ha).1
    rw [sum_image (fun a ha b hb eq => encode_injOn (ordinarySet_primes _) (valid a ha) (valid b hb) eq)]
    apply sum_congr rfl
    intro a ha
    have mem : encode a ∈ pairs n s terminal := mem_image_of_mem encode ha
    rw [coefficient,ite_eq_left mem,decode_encode (valid a ha) (ordinarySet_primes _)]
    rfl
  rw [← physical]
  exact (sum_fiberwise_of_maps_to
    (fun x hx => mem_image_of_mem index (pairs_sub_zero n s terminal hx)) _).symm

theorem abs_mean_le_classes (n A B : ℕ) (terminal : ℕ → ℤ) (cut : 3 ≤ cutoff n) :
    |triangularMean (shiftWidth (logReference n)) (fun s => lowContribution n A B s terminal)| ≤
      payment n A B terminal (tinyBoxes n terminal) + payment n A B terminal (wholeBoxes n terminal) +
        payment n A B terminal (fourierBoxes n terminal) := by
  rw [funext (fun s => low_eq_sum_boxes n A B s terminal cut), mean_sum]
  exact (abs_sum_le_sum_abs _ _).trans_eq (sum_three_box_classes n terminal _)

private theorem coefficient_unit {n s : ℕ} {terminal : ℕ → ℤ} {a : MarkedAxes}
    (height : 968 ≤ logReference n) (active : a ∈ selected n s terminal) :
    |weightAt (reference n) (choose n) (actualKey terminal) a| ≤ 1 := by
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

private theorem right_of_log2 {m : ℕ} (positive : 0 < m) : (m:ℝ) < 2*dyad (m.log2:ℝ) := by
  have u := (ScoreSievePhysicalFootprint.log2_box positive).2
  unfold dyad
  rw [rpow_natCast]
  exact_mod_cast u

private theorem card_mul_cap (T : Finset Cell) {M N r : ℝ} (M0 : 0 ≤ M) (N0 : 0 ≤ N) (rp : 0 < r)
    (support : ∀ x∈T, 0 < x.1 ∧ (x.1:ℝ) ≤ M ∧ 0 < x.2 ∧ (x.2:ℝ) ≤ N) :
    (∑ x∈T, (x.1:ℝ)*x.2/(2*r)) ≤ (M*N)^2/(2*r) := by
  have sub : T ⊆ Icc 1 ⌊M⌋₊ ×ˢ Icc 1 ⌊N⌋₊ := by
    intro x hx
    obtain ⟨m,mc,n,nc⟩ := support x hx
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨m,Nat.le_floor mc⟩,mem_Icc.mpr ⟨n,Nat.le_floor nc⟩⟩
  have c : (T.card:ℝ) ≤ M*N := by
    have hc := card_le_card sub
    rw [card_product,Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel,Nat.add_sub_cancel] at hc
    exact (by exact_mod_cast hc : (T.card:ℝ) ≤ (⌊M⌋₊:ℝ)*⌊N⌋₊).trans
      (mul_le_mul (Nat.floor_le M0) (Nat.floor_le N0) (by positivity) M0)
  calc
    _ ≤ ∑ _x∈T, M*N/(2*r) := by
      apply sum_le_sum
      intro x hx
      obtain ⟨m,mc,n,nc⟩ := support x hx
      exact div_le_div_of_nonneg_right (mul_le_mul mc nc (by positivity) M0) (by positivity)
    _ = (T.card:ℝ)*(M*N/(2*r)) := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq (by ring)

/-- Each accepted point is charged once in its zero-shift dyadic box. -/
private theorem sum_actual_cap {n A B : ℕ} {terminal : ℕ → ℤ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (wide : 2 ≤ B-A) (cut : 3 ≤ cutoff n)
    (height : 968 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n), ∃ w>0,(terminal p,w)∈law p)
    (K : Finset Cell) :
    (∑ k∈K, |triangularMean (shiftWidth (logReference n)) (fun s => boxContribution n A B s terminal k)|) ≤
      ∑ x∈(pairs n 0 terminal).filter (fun x => index x∈K),
        (x.1:ℝ)*x.2/(2*(halfRadius (B-A):ℝ)) := by
  let r : ℝ := halfRadius (B-A)
  let P := (pairs n 0 terminal).filter (fun x => index x∈K)
  let price (x : Cell) := (x.1:ℝ)*x.2/(2*r)
  have xp : 0 < reference n := by positivity
  have center : reference n/2 ≤ A := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have twoN : 2*n ≤ n^2 := by simpa only [pow_two,Nat.mul_comm] using Nat.mul_le_mul_right n hn
    exact_mod_cast (show n^2+2*n ≤ A*2 by omega)
  have logTwo : log (2:ℝ) ≤ 1 := log_two_lt_d9.le.trans (by norm_num)
  have localPoint (k : Cell) (s : ℕ) (x : Cell) (hx : x∈points n s terminal k) :
      |coefficient n s terminal x*ScoreSieveOddTent.discrepancy (B-A) A (x.1*x.2)| ≤ price x := by
    have physical := (mem_filter.mp hx).1
    obtain ⟨a,asrc,eq⟩ := mem_image.mp physical
    have member := (mem_filter.mp asrc).1
    have valid := admissible_at cut member
    have ord := encoded_odd valid (ordinarySet_odd _)
    rw [eq] at ord
    have positiveModulus := Nat.mul_pos ord.1.pos ord.2.pos
    obtain ⟨_,_,_,_,_,logs⟩ := OccupiedBoxGeometry.source_geometry
      (by linarith only [height]) choices asrc
    rw [eq] at logs
    have fit : (x.1*x.2:ℕ) ≤ A := by
      have pp : 0 < (x.1:ℝ) := Nat.cast_pos.mpr ord.1.pos
      have qp : 0 < (x.2:ℝ) := Nat.cast_pos.mpr ord.2.pos
      have cap : log ((x.1:ℝ)*x.2) ≤ log (reference n/2) := by
        rw [log_mul pp.ne' qp.ne', log_div xp.ne' (by norm_num : (2:ℝ)≠0)]
        linarith only [logs,height,logTwo]
      have v := (log_le_log_iff (mul_pos pp qp) (by positivity : 0<reference n/2)).mp cap
      exact_mod_cast v.trans center
    unfold coefficient
    rw [ite_eq_left physical,←eq,decode_encode valid (ordinarySet_primes _),eq,abs_mul]
    have d := (ScoreSieveOddTent.abs_discrepancy_le wide (ord.1.mul ord.2) positiveModulus fit).trans (min_le_right _ _)
    exact (mul_le_mul (coefficient_unit height member) d (abs_nonneg _) zero_le_one).trans_eq (by
      unfold price r
      push_cast
      ring)
  have box (k : Cell) (s : ℕ) : |boxContribution n A B s terminal k| ≤ ∑ x∈points n 0 terminal k, price x := by
    unfold boxContribution
    refine ((abs_sum_le_sum_abs ..).trans (sum_le_sum (localPoint k s))).trans ?_
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨px,ix⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨pairs_sub_zero n s terminal px,ix⟩
    · intro x _ _
      unfold price
      positivity
  have means (k : Cell) : |triangularMean (shiftWidth (logReference n)) (fun s => boxContribution n A B s terminal k)| ≤
      ∑ x∈points n 0 terminal k, price x := by
    have posW : 0 < shiftWidth (logReference n) := by simp [shiftWidth]
    apply abs_le.mpr
    constructor
    · rw [←mean_const posW (-(∑ x∈points n 0 terminal k, price x))]
      exact mean_mono (fun u _ v _ => (abs_le.mp (box k (u+v))).1)
    · rw [←mean_const posW (∑ x∈points n 0 terminal k, price x)]
      exact mean_mono (fun u _ v _ => (abs_le.mp (box k (u+v))).2)
  refine (sum_le_sum (fun k _ => means k)).trans_eq ?_
  change (∑ k∈K,∑ x∈points n 0 terminal k, price x) = ∑ x∈P, price x
  rw [←sum_fiberwise_of_maps_to (fun x hx => (mem_filter.mp hx).2) price]
  apply sum_congr rfl
  intro k hk
  congr 1
  ext x
  simp only [points,mem_filter]
  exact ⟨fun s => ⟨⟨s.1,s.2 ▸ hk⟩,s.2⟩,fun s => ⟨s.1.1,s.2⟩⟩

private theorem dyad_at_height (n : ℕ) (q : ℝ) : log (dyad (q*height2 n)) = q*logReference n := by
  unfold dyad
  rw [log_rpow (by norm_num : 0<(2:ℝ)),mul_assoc,height2_log]

private theorem pair_bounds {n : ℕ} {terminal : ℕ → ℤ} {x : Cell}
    (height : 968 ≤ logReference n) (cut : 3 ≤ cutoff n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (px : x∈pairs n 0 terminal) :
    0 < x.1 ∧ 0 < x.2 ∧ (x.1:ℝ) ≤ dyad (0.15615*height2 n) ∧ (x.2:ℝ) ≤ dyad (0.4459*height2 n) := by
  obtain ⟨a,asrc,eq⟩ := mem_image.mp px
  have adm := admissible_at cut (mem_filter.mp asrc).1
  have odd := encoded_odd adm (ordinarySet_odd _)
  rw [eq] at odd
  obtain ⟨_,_,_,short,long,_⟩ := OccupiedBoxGeometry.source_geometry
    (by linarith only [height]) choices asrc
  rw [eq] at short long
  have rp : 0 < (x.1:ℝ) := by exact_mod_cast odd.1.pos
  have cp : 0 < (x.2:ℝ) := by exact_mod_cast odd.2.pos
  refine ⟨odd.1.pos,odd.2.pos,(log_le_log_iff rp (dyad_pos _)).mp ?_,(log_le_log_iff cp (dyad_pos _)).mp ?_⟩
  · rw [dyad_at_height]
    exact short
  · rw [dyad_at_height]
    exact long

private theorem units {h L r rate factor : ℝ} (Lpos : 0 < L) (rpos : 0 < r) (factor0 : 0 ≤ factor)
    (rad : 0.4851*dyad (h/2) ≤ r) : factor*dyad (rate*h)/(2*r) ≤
      r/L*((factor*L/(2*(0.4851:ℝ)^2))*dyad ((rate-1)*h)) := by
  have square : (0.4851:ℝ)^2*dyad h ≤ r^2 := by
    have hsq := pow_le_pow_left₀ (by positivity [dyad_pos (h/2)]) rad 2
    rw [mul_pow,pow_dyad,show h/2*(2:ℕ) = h by push_cast; ring] at hsq
    exact hsq
  have connection : dyad (rate*h) = dyad ((rate-1)*h)*dyad h := by
    rw [←dyad_add,show (rate-1)*h+h=rate*h by ring]
  have scaled := mul_le_mul_of_nonneg_left square
    (show 0 ≤ factor*dyad ((rate-1)*h)/(2*(0.4851:ℝ)^2*r) by positivity [dyad_pos ((rate-1)*h)])
  convert scaled using 1 <;> (try rw [connection]) <;> field_simp [Lpos.ne',rpos.ne']

theorem tiny_on_ray {n A B : ℕ} {terminal : ℕ → ℤ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (wide : 2 ≤ B-A) (cut : 3 ≤ cutoff n)
    (height : 968 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (rad : 0.4851*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ)) :
    payment n A B terminal (tinyBoxes n terminal) ≤
      4*dyad (0.5123*height2 n)/(2*(halfRadius (B-A):ℝ)) := by
  let h := height2 n
  let r : ℝ := halfRadius (B-A)
  let M := dyad (0.15615*h)
  let N := 2*dyad (0.1*h)
  let T := (pairs n 0 terminal).filter (fun x => index x∈tinyBoxes n terminal)
  have rpos : 0 < r := (mul_pos (by norm_num) (dyad_pos _)).trans_le rad
  have direct := sum_actual_cap hn ha wide cut height choices (tinyBoxes n terminal)
  have support (x : Cell) (hx : x ∈ T) : 0 < x.1 ∧ (x.1:ℝ)≤M ∧ 0 < x.2 ∧ (x.2:ℝ) ≤ N := by
    obtain ⟨phys,box⟩ := mem_filter.mp hx
    obtain ⟨row0,col0,rowCap,_⟩ := pair_bounds height cut choices phys
    have long := (mem_filter.mp box).2
    change (x.2.log2:ℝ) ≤ 0.1*h at long
    exact ⟨row0,rowCap,col0,(right_of_log2 col0).le.trans (mul_le_mul_of_nonneg_left (dyad_order long) (by norm_num))⟩
  have count := card_mul_cap T (dyad_pos _).le (mul_nonneg (by norm_num) (dyad_pos _).le) rpos support
  have same : (M*N)^2 = 4*dyad (0.5123*h) := by
    have product : M*N=2*dyad (0.25615*h) := by
      unfold M N
      rw [mul_comm (dyad (0.15615*h)),mul_assoc,←dyad_add,show 0.1*h+0.15615*h=0.25615*h by ring]
    rw [product,mul_pow,pow_dyad,show 0.25615*h*(2:ℕ)=0.5123*h by push_cast; ring]
    norm_num
  rw [same] at count
  exact direct.trans count

theorem whole_on_ray {n A B : ℕ} {terminal : ℕ → ℤ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (wide : 2 ≤ B-A) (cut : 3 ≤ cutoff n)
    (height : 968 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (rad : 0.4851*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ)) :
    payment n A B terminal (wholeBoxes n terminal) ≤
      dyad (0.8918*height2 n)/(2*(halfRadius (B-A):ℝ)) := by
  let h := height2 n
  let r : ℝ := halfRadius (B-A)
  let N := dyad (0.4459*h)
  let T := (pairs n 0 terminal).filter (fun x => index x∈wholeBoxes n terminal)
  have rpos : 0 < r := (mul_pos (by norm_num) (dyad_pos _)).trans_le rad
  have direct := sum_actual_cap hn ha wide cut height choices (wholeBoxes n terminal)
  have support (x : Cell) (hx : x∈T) : 0 < x.1 ∧ (x.1:ℝ)≤1 ∧ 0 < x.2 ∧ (x.2:ℝ)≤N := by
    obtain ⟨phys,box⟩ := mem_filter.mp hx
    obtain ⟨row0,col0,_,colCap⟩ := pair_bounds height cut choices phys
    have eq : x.1.log2=0 := (mem_filter.mp box).2.2
    have u := ((Nat.log2_eq_iff row0.ne').mp eq).2
    have unit : x.1=1 := by norm_num at u; omega
    exact ⟨row0,by simp [unit],col0,colCap⟩
  have count := card_mul_cap T (show 0 ≤ (1:ℝ) by norm_num) (dyad_pos _).le rpos support
  have same : ((1:ℝ)*N)^2 = 1*dyad (0.8918*h) := by
    rw [one_mul,one_mul,show N=dyad (0.4459*h) by rfl,pow_dyad]
    congr 1
    push_cast
    ring
  rw [same] at count
  change payment n A B terminal (wholeBoxes n terminal) ≤ dyad (0.8918*h)/(2*r)
  simpa only [payment,one_mul] using direct.trans count

theorem exceptional_on_ray {n A B : ℕ} {terminal : ℕ → ℤ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A)
    (wide : 2 ≤ B-A) (cut : 3 ≤ cutoff n) (height : 1398 ≤ height2 n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (rad : 0.4851*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ)) :
    payment n A B terminal (tinyBoxes n terminal) + payment n A B terminal (wholeBoxes n terminal) ≤
      0.0000001*((halfRadius (B-A):ℝ)*Volume.sieveVolume (cutoff n)) := by
  let h := height2 n
  let L := logReference n
  let r : ℝ := halfRadius (B-A)
  let V := Volume.sieveVolume (cutoff n)
  have hl := ShiftedWindowAt968.log_floor height
  have lp : 0 < L := by linarith only [hl]
  have rp : 0 < r := (mul_pos (by norm_num) (dyad_pos _)).trans_le rad
  have hp : 0 ≤ h := (by norm_num : (0:ℝ) ≤ 1398).trans height
  have price := add_le_add (tiny_on_ray hn ha wide cut hl choices rad) (whole_on_ray hn ha wide cut hl choices rad)
  have factor : dyad (0.5123*h) ≤ dyad (0.8918*h) := dyad_order (by linarith only [hp])
  have bound : 4*dyad (0.5123*h)/(2*r) + dyad (0.8918*h)/(2*r) ≤ 5*dyad (0.8918*h)/(2*r) := by
    rw [←add_div]
    exact div_le_div_of_nonneg_right (by linarith only [factor]) (by positivity)
  have e := units lp rp (by norm_num : (0:ℝ) ≤ 5) rad (rate:=0.8918)
  rw [show (0.8918-1:ℝ) = -0.1082 by norm_num] at e
  have decay := FeeWeightedInverse.anchored (h₀:=1398) (rate:=-0.1082) (by norm_num) height 1
    (by norm_num; linarith only [log_two_gt_d9])
  rw [pow_one] at decay
  have start : dyad (-0.1082*1398) ≤ 1/(2:ℝ)^150 := by
    apply (dyad_order (by norm_num : (-0.1082:ℝ)*1398 ≤ -(150:ℕ))).trans_eq
    unfold dyad
    rw [rpow_neg (by norm_num : (0:ℝ)≤2),rpow_natCast,one_div]
  have scale : (31/250:ℝ)/0.56*L*(5/(2*(0.4851:ℝ)^2))*dyad (-0.1082*h) ≤ 0.0000001 := by
    rw [show L = h*log 2 from (height2_log n).symm,
      show (31/250:ℝ)/0.56*(h*log 2)*(5/(2*(0.4851:ℝ)^2)) =
        ((31/250:ℝ)/0.56*(1398*log 2)*(5/(2*(0.4851:ℝ)^2)))*(h/1398) by ring, mul_assoc]
    have p := mul_le_mul_of_nonneg_left (decay.trans start)
      (by positivity : 0 ≤ (31/250:ℝ)/0.56*(1398*log 2)*(5/(2*(0.4851:ℝ)^2)))
    refine p.trans ?_
    norm_num
    linarith only [log_two_lt_d9]
  have vol := ShiftedMainGeometry.volume_lower_at_968 theta hl
  have vFit : (1:ℝ) ≤ V*((31/250:ℝ)/0.56*L) := by
    have out := mul_le_mul_of_nonneg_right vol.le (by norm_num : (0:ℝ) ≤ 1/0.56)
    convert out using 1 <;> (try dsimp only [V,L]) <;> ring
  apply price.trans (bound.trans (e.trans ?_))
  calc
    _ = r*(5/(2*(0.4851:ℝ)^2))*dyad (-0.1082*h) := by
      change r/L*(5*L/(2*(0.4851:ℝ)^2)*dyad (-0.1082*h)) = _
      field_simp [lp.ne']
    _ ≤ (r*(5/(2*(0.4851:ℝ)^2))*dyad (-0.1082*h))*(V*((31/250:ℝ)/0.56*L)) :=
      le_mul_of_one_le_right
        (mul_nonneg (mul_nonneg rp.le (by norm_num)) (dyad_pos _).le) vFit
    _ = ((31/250:ℝ)/0.56*L*(5/(2*(0.4851:ℝ)^2))*dyad (-0.1082*h))*(r*V) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right scale (mul_nonneg rp.le (Volume.sieveVolume_pos _).le)

#print axioms abs_mean_le_classes
#print axioms exceptional_on_ray

end
end OppermannP2.ShiftedExceptional
