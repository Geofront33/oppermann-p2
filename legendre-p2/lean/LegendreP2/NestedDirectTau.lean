module

public import LegendreP2.NestedTau
public import LegendreP2.DirectCoefficients

@[expose] public section

namespace LegendreP2.NestedDirectTau
open Finset NestedTau DirectGrid
noncomputable section

/-- Index zero is the first BJS coefficient. A step reads the independently
enclosed diagram layers with one-based indices j+1 and j+2. -/
def recTau (A : ℕ→ℚ) (e : ℝ) : ℕ→ℝ
  | 0 => 3
  | j+1 => step e (gamma true) (j+2) (recTau A e j) (A (j+1)) (A (j+2))

abbrev value := recTau coeff (eps:ℝ)

theorem recTau_pos {A : ℕ→ℚ} (hA : ∀ n,0≤A n) {e : ℝ} (he : 0≤e) (j : ℕ) : 0<recTau A e j := by
  induction j with
  | zero => norm_num [recTau]
  | succ j ih =>
    exact step_positive _ he ih (Rat.cast_nonneg.mpr (hA _)) (Rat.cast_nonneg.mpr (hA _)) (gamma_pos true)

theorem value_positive (j : ℕ) : 0<value j := recTau_pos coeff_nonneg (by norm_num [eps]) j

abbrev coefficient (j : ℕ) : ℝ := (coeff (j+1):ℝ)

theorem value_succ (j : ℕ) : value (j+1) =
    step (eps:ℝ) (gamma true) (j+2) (value j) (coefficient j) (coefficient (j+1)) := rfl

theorem recTau_mono {A : ℕ→ℚ} (hA : ∀ n,0≤A n) {e E : ℝ} (he : 0≤e) (hE : e≤E) (j : ℕ) :
    recTau A e j≤recTau A E j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact step_mono he hE (gamma_pos true) (recTau_pos hA he j).le
      (Rat.cast_nonneg.mpr (hA _)) (Rat.cast_nonneg.mpr (hA _)) (fun _ => le_rfl) ih

theorem literal31 (j : ℕ) :
    let a:=value j
    let x:ℝ:=coeff (j+1)
    let y:ℝ:=coeff (j+2)
    let v:=fun i => xi (eps:ℝ) (gamma true i) (kappa i) a x y
    value (j+1)=a*(if (j+2)%2=0 then maxSix v else max (v 5) (xiSmall (eps:ℝ) a x y)) :=
  factor_step (value_positive j) _ _ _ _ _

private def topRow : Array ℕ := #[
    30000000, 104224725, 122140690, 123172267, 121991496, 119822602, 114604544, 111461818, 104914612, 101519381, 94734670, 91407593,
    84879330, 81762939, 75705019, 72854412, 67341642, 64768450, 59806819, 57501685, 53067953, 51018179, 47086199, 45268254,
    41781113, 40168711, 37075961, 35645802, 32902725, 31634155, 29201112, 28075821, 25917676, 24919434, 23005039, 22119458,
    20421202, 19635527, 18128932, 17431854, 16095221, 15476715, 14290807, 13741986, 12689747, 12202729, 11269039, 10836839,
    10008292, 9624714, 8889424, 8548975, 7896403, 7594213, 7015015, 6746765, 6232654, 5994514, 5538144, 5326718,
    4921573, 4733849, 4374151, 4207458, 3888083, 3740052, 3456456, 3324986, 3073139, 2956366, 2732693, 2628964,
    2430295, 2338144, 2161667, 2079793, 1923013, 1850262, 1710966, 1646314, 1522539, 1465078, 1355082, 1304006,
    1206244, 1160838, 1073938, 1033567, 956314, 920415, 851728, 819802, 758724, 730326, 676006, 650743,
    602427, 579950, 536967, 516965, 478722, 460920, 426888, 411041, 380752, 366643, 339680, 327117,
    303111, 291921, 270544, 260576, 241537, 232656, 215696, 207782, 192670, 185615, 172148, 165859,
    153855, 148247, 137545, 132543, 123000, 118537, 110025, 106043, 98449, 94895, 88118, 84945,
    78896, 76062, 70662, 68131, 63308, 61046, 56738, 54717, 50868, 49061, 45621, 44005,
    40929, 39484, 36734, 35441, 32981, 31823, 29621, 28584, 26613, 25685, 23921, 23089,
    21509, 20764, 19348, 18680, 17411, 16812, 15674, 15136, 14116, 13634, 12719, 12286,
    11464, 11075, 10337, 9987, 9324, 9010, 8415, 8133, 7598, 7344, 6863, 6634,
    6201, 5995, 5606, 5421, 5070, 4903, 4587, 4437, 4152, 4016, 3760, 3638,
    3407, 3297, 3088, 2988, 2800, 2710, 2540, 2459]
private def top (j : ℕ) : ℚ := ((topRow[j]?.getD 0:ℕ):ℚ)/10^7

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private theorem head_steps : ∀j:Fin 199,
    step eps highGamma (j.val+2) (top j.val) (coeff (j.val+1)) (coeff (j.val+2))≤top (j.val+1) := by decide +kernel

private theorem head_upper (j : ℕ) (hj : j<200) : value j≤(top j:ℝ) := by
  induction j with
  | zero =>
    change (3:ℝ)≤(top 0:ℝ)
    exact_mod_cast (by decide +kernel : (3:ℚ)≤top 0)
  | succ j ih =>
    have check := (Rat.cast_le (K:=ℝ)).mpr (head_steps ⟨j,by omega⟩)
    rw [step_cast] at check
    apply le_trans _ check
    exact step_mono (by norm_num [eps]) le_rfl (gamma_pos true) (value_positive j).le
      (Rat.cast_nonneg.mpr (coeff_nonneg _)) (Rat.cast_nonneg.mpr (coeff_nonneg _))
      (gamma_hi true) (ih (by omega))

private theorem coeff_tail (m : ℕ) :
    coeff (200+m) ≤ (0.0000004:ℚ)*0.99^m := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [show 200+(m+1)=(200+m)+1 by omega,coeff_succ (by omega),pow_succ]
    have h := mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℚ)≤0.9607)
    nlinarith only [h,pow_nonneg (by norm_num : (0:ℚ)≤0.99) m]

theorem tail_upper (m : ℕ) : value (199+m)≤0.0003*(0.99:ℝ)^m := by
  induction m with
  | zero =>
    have q : top 199≤0.0003 := by decide +kernel
    have qr := (Rat.cast_le (K:=ℝ)).mpr q
    norm_num at qr ⊢
    exact (head_upper 199 (by decide)).trans qr
  | succ m ih =>
    have x := (Rat.cast_le (K:=ℝ)).mpr (coeff_tail m)
    have y := (Rat.cast_le (K:=ℝ)).mpr (coeff_tail (m+1))
    push_cast at x y
    norm_num at x y
    have xp : (coeff (200+m):ℝ)≤0.0000004*(0.99:ℝ)^m := by norm_num; exact x
    have yp : (coeff (200+(m+1)):ℝ)≤0.0000004*(0.99:ℝ)^m := by
      apply y.trans
      rw [pow_succ]
      nlinarith only [pow_nonneg (by norm_num : (0:ℝ)≤0.99) m]
    rw [Nat.add_succ]
    change step (eps:ℝ) (gamma true) (199+m+2) (value (199+m)) (coeff (199+m+1))
      (coeff (199+m+2)) ≤ _
    rw [show 199+m+1=200+m by omega,show 199+m+2=200+(m+1) by omega]
    apply (tail_step (gamma_hi true) _ (value_positive _).le (Rat.cast_nonneg.mpr (coeff_nonneg _))
      (Rat.cast_nonneg.mpr (coeff_nonneg _)) xp yp).trans
    rw [pow_succ]
    nlinarith only [ih,pow_nonneg (by norm_num : (0:ℝ)≤0.99) m]

private theorem head_sum (b : ℕ) (hb : b≤1) :
    (∑ j∈range 100,value (2*j+b))≤(if b=0 then 134.933 else 138.352) := by
  apply le_trans (b:=∑ j∈range 100,(top (2*j+b):ℝ))
  · apply sum_le_sum; intro j h
    exact head_upper _ (by have := mem_range.mp h; omega)
  · interval_cases b
    · have q : (∑j∈range 100,top (2*j+0))≤(134.933:ℚ) := by decide +kernel
      have h:=(Rat.cast_le (K:=ℝ)).mpr q
      push_cast at h; norm_num at h ⊢; exact h
    · have q : (∑j∈range 100,top (2*j+1))≤(138.352:ℚ) := by decide +kernel
      have h:=(Rat.cast_le (K:=ℝ)).mpr q
      push_cast at h; norm_num at h ⊢; exact h

theorem partial_sums (N : ℕ) :
    (∑j∈range N,value (2*j))≤135 ∧ (∑j∈range N,value (2*j+1))≤139 := by
  have aux (b : ℕ) (hb : b≤1) :
      (∑j∈range N,value (2*j+b))≤(if b=0 then 134.933 else 138.352)+0.03 := by
    apply le_trans (b:=∑ j∈range (100+N),value (2*j+b))
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ => (value_positive _).le)
    rw [sum_range_add]
    apply add_le_add (head_sum b hb)
    calc
      _≤∑j∈range N,(0.0003:ℝ)*0.99^j := by
        apply sum_le_sum; intro j _
        rw [show 2*(100+j)+b=199+(1+2*j+b) by omega]
        exact (tail_upper _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num))
      _≤_ := by
        rw [←mul_sum,geom_sum_eq (by norm_num : (0.99:ℝ)≠1)]
        have alg (x : ℝ) : 0.0003*((x-1)/(0.99-1))=0.03-0.03*x := by ring
        rw [alg]
        linarith only [pow_nonneg (by norm_num : (0:ℝ)≤0.99) N]
  have o := aux 0 (by decide); have e:=aux 1 (by decide)
  norm_num at o e
  constructor <;> linarith only [o,e]

theorem summable_values : Summable (fun j => value (2*j)) ∧ Summable (fun j => value (2*j+1)) :=
  ⟨summable_of_sum_range_le (fun _ => (value_positive _).le) (fun n => (partial_sums n).1),
   summable_of_sum_range_le (fun _ => (value_positive _).le) (fun n => (partial_sums n).2)⟩

theorem sum_bounds : (∑' j,value (2*j))≤135 ∧ (∑' j,value (2*j+1))≤139 :=
  ⟨Real.tsum_le_of_sum_range_le (fun _ => (value_positive _).le) (fun N => (partial_sums N).1),
   Real.tsum_le_of_sum_range_le (fun _ => (value_positive _).le) (fun N => (partial_sums N).2)⟩

theorem earlier_series {e : ℝ} (he : 0≤e) (hu : e≤(eps:ℝ)) :
    Summable (fun j=>recTau coeff e (2*j)) ∧ Summable (fun j=>recTau coeff e (2*j+1)) ∧
    (∑' j,recTau coeff e (2*j))≤135 ∧ (∑' j,recTau coeff e (2*j+1))≤139 := by
  have hp := fun j => (recTau_pos coeff_nonneg he j).le
  have hm := recTau_mono coeff_nonneg he hu
  have ho (N : ℕ) : (∑j∈range N,recTau coeff e (2*j))≤135 :=
    (sum_le_sum fun j _ => hm (2*j)).trans (partial_sums N).1
  have hv (N : ℕ) : (∑j∈range N,recTau coeff e (2*j+1))≤139 :=
    (sum_le_sum fun j _ => hm (2*j+1)).trans (partial_sums N).2
  exact ⟨summable_of_sum_range_le (fun j=>hp (2*j)) ho,summable_of_sum_range_le (fun j=>hp (2*j+1)) hv,
    Real.tsum_le_of_sum_range_le (fun j=>hp (2*j)) ho,Real.tsum_le_of_sum_range_le (fun j=>hp (2*j+1)) hv⟩

end
end LegendreP2.NestedDirectTau
