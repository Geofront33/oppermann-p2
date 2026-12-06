import OppermannP2.Analytic.Volume
import LegendreP2.MainTerm

namespace OppermannP2.EulerVolumeUpper

open Finset Real LegendreP2 LegendreP2.BlockSieve LegendreP2.CompletePrimes
open Volume (sievePrimes sieveVolume mem_sievePrimes sieveVolume_pos)
open VolumeBase (Bounds scan factor)

abbrev productScale : ℕ := 2^60
abbrev logScale : ℕ := 2^32

theorem volume_antitone : Antitone sieveVolume := by
  intro a b ab
  change V (sievePrimes b) ≤ V (sievePrimes a)
  unfold V
  apply prod_le_prod_of_subset_of_le_one₀
  · exact fun p hp => mem_sievePrimes.mpr ⟨(mem_sievePrimes.mp hp).1,
      (mem_sievePrimes.mp hp).2.trans_le ab⟩
  · intro p hp
    have pp := (mem_sievePrimes.mp hp).1
    apply sub_nonneg.mpr
    exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast pp.one_lt : (1:ℝ) < p)).le
  · exact fun _ _ _ => sub_le_self _ (by positivity)

/-- A segment flag identifies exactly the primes in the corresponding half-open integer interval. -/
def Mask (k a m : ℕ) : Prop :=
  ∀ p : ℕ, a ≤ p → p < a+2^k → (m.testBit (p-a) = true ↔ p.Prime)

theorem mask_left {k a m : ℕ} (h : Mask (k+1) a m) : Mask k a (m%2^(2^k)) := by
  intro p lo hi
  rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq,
    and_iff_right (by omega : p-a < 2^k)]
  apply h p lo
  rw [pow_succ, Nat.mul_two]
  omega

theorem mask_right {k a m : ℕ} (h : Mask (k+1) a m) : Mask k (a+2^k) (m >>> 2^k) := by
  intro p lo hi
  rw [Nat.testBit_shiftRight, show 2^k+(p-(a+2^k))=p-a by omega]
  apply h p (by omega)
  rw [pow_succ, Nat.mul_two]
  omega

theorem scan_end {k a m : ℕ} {s t : Bounds} (h : Mask k a m)
    (scan_eq : scan k a m s = t) (start : (productScale:ℝ)*sieveVolume a ≤ s.2) :
    (productScale:ℝ)*sieveVolume (a+2^k:ℕ) ≤ t.2 := by
  let xs := members k a m
  have mem (p : ℕ) : p ∈ xs ↔ a ≤ p ∧ p < a+2^k ∧ p.Prime := by
    rw [mem_members]
    constructor
    · rintro ⟨lo,hi,hb⟩
      exact ⟨lo,hi,(h p lo hi).mp hb⟩
    · rintro ⟨lo,hi,hp⟩
      exact ⟨lo,hi,(h p lo hi).mpr hp⟩
  have hp (p : ℕ) (p_mem : p ∈ xs) : p.Prime := ((mem p).mp p_mem).2.2
  have lo (p : ℕ) (p_mem : p ∈ xs) : a ≤ p := ((mem p).mp p_mem).1
  have disj : Disjoint (sievePrimes a) xs.toFinset := by
    refine Finset.disjoint_left.mpr ?_
    intro p pa px
    have less : p < a := by exact_mod_cast (mem_sievePrimes.mp pa).2
    exact less.not_ge (lo p (List.mem_toFinset.mp px))
  have union : sievePrimes a ∪ xs.toFinset = sievePrimes (a+2^k:ℕ) := by
    ext p
    simp only [mem_union, mem_sievePrimes, List.mem_toFinset, mem, Nat.cast_lt]
    constructor
    · rintro (⟨prime,ltA⟩ | ⟨_,ltEnd,prime⟩)
      · exact ⟨prime,ltA.trans_le (Nat.le_add_right ..)⟩
      · exact ⟨prime,ltEnd⟩
    · rintro ⟨prime,ltEnd⟩
      rcases lt_or_ge p a with before | after
      · exact Or.inl ⟨prime,before⟩
      · exact Or.inr ⟨after,ltEnd,prime⟩
  have product : (xs.map factor).prod = V xs.toFinset := by
    rw [←List.prod_toFinset factor (members_sorted ..).nodup]
    rfl
  have factored : sieveVolume (a+2^k:ℕ) = sieveVolume a * (xs.map factor).prod := by
    rw [product]
    unfold sieveVolume V
    rw [←Finset.prod_union disj, union]
  have low : (((0,s.2):Bounds).1:ℝ) ≤ (productScale:ℝ)*sieveVolume a := by
    simpa using mul_nonneg (Nat.cast_nonneg (α:=ℝ) productScale) (sieveVolume_pos a).le
  have oneSide := (VolumeBase.list_bounds xs hp (0,s.2) ((productScale:ℝ)*sieveVolume a) low start).2
  have same : ((xs.foldl VolumeBase.step (0,s.2)).2:ℝ) = ((xs.foldl VolumeBase.step s).2:ℝ) := by
    have onlyUpper (ys : List ℕ) (u v : Bounds) (eq : u.2=v.2) :
        (ys.foldl VolumeBase.step u).2 = (ys.foldl VolumeBase.step v).2 := by
      induction ys generalizing u v with
      | nil => exact eq
      | cons p ys ih =>
        apply ih
        simp [VolumeBase.step, eq]
    exact_mod_cast onlyUpper xs (0,s.2) s rfl
  rw [same, ←VolumeBase.scan_list, scan_eq] at oneSide
  rw [factored, ←mul_assoc]
  exact oneSide

def reducedArgument (b e : ℕ) : ℚ := (b:ℚ)/2^e

def logRatio (b e : ℕ) : ℚ := (reducedArgument b e-1)/(reducedArgument b e+1)

def logUpperRational (b e : ℕ) : ℚ :=
  (e:ℚ)*0.6931471808 + 2*(MainTerm.series (logRatio b e) 5 + MainTerm.radius (logRatio b e) 5)

def LogCheck (b e w : ℕ) : Prop :=
  0 < reducedArgument b e ∧
  -1 < 2*(MainTerm.series (logRatio b e) 5 - MainTerm.radius (logRatio b e) 5) ∧
  logUpperRational b e < (w:ℚ)/logScale

instance (b e w : ℕ) : Decidable (LogCheck b e w) := by unfold LogCheck; infer_instance

theorem log_bound {b e w : ℕ} (h : LogCheck b e w) : log (b:ℝ) ≤ (w:ℝ)/logScale := by
  have hUpper := h.2.2
  unfold logUpperRational logRatio at hUpper
  have hratio := (MainTerm.log_bounds (reducedArgument b e) (-1)
    ((w:ℚ)/logScale-(e:ℚ)*0.6931471808) 5 h.1 h.2.1
    (by linarith only [hUpper])).2
  push_cast [reducedArgument] at hratio
  have nonzero : (b:ℝ) ≠ 0 := by
    intro zero
    have eq : b=0 := by exact_mod_cast zero
    subst b
    simpa [reducedArgument] using h.1
  rw [log_div nonzero (by positivity), log_pow] at hratio
  have term := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) e)
  linarith only [hratio, term]

def WordCheck (s w : ℕ) : Prop := 500*s*(2000*w+logScale) < 281*(productScale*logScale*2000)

instance (s w : ℕ) : Decidable (WordCheck s w) := by unfold WordCheck; infer_instance

theorem bound_of_words {s w b : ℕ} {x : ℝ} (prod : (productScale:ℝ)*sieveVolume x ≤ s)
    (wx : log (b:ℝ) ≤ (w:ℝ)/logScale) (low : 3 ≤ x) (high : x ≤ b)
    (word : WordCheck s w) : sieveVolume x * (log x+1/2000) < (281/500:ℝ) := by
  have log_le := (log_le_log (by positivity : 0<x) high).trans wx
  rw [mul_comm] at prod
  have p_le := (le_div_iff₀ (show (0:ℝ)<productScale by norm_num)).mpr prod
  have both := mul_le_mul p_le (add_le_add log_le (le_refl (1/2000:ℝ)))
    (add_nonneg (log_nonneg (show 1 ≤ x by linarith)) (by norm_num)) (by positivity)
  apply both.trans_lt
  apply (lt_div_iff₀ (by norm_num : (0:ℝ)<500)).mpr
  have scalar : (s:ℝ)/productScale * ((w:ℝ)/logScale + 1/2000) * 500 =
      (500*s*(2000*w+logScale):ℝ)/(productScale*logScale*2000) := by ring
  rw [scalar]
  apply (div_lt_iff₀ (by positivity : (0:ℝ)<(productScale:ℝ)*logScale*2000)).mpr
  exact_mod_cast word

/-- A checked cell returns the rounded state for its right endpoint and bounds the actual product throughout the cell. -/
def Checked (k a m : ℕ) (s t : Bounds) : Prop :=
  Mask k a m → (productScale:ℝ)*sieveVolume a ≤ s.2 →
    (productScale:ℝ)*sieveVolume (a+2^k:ℕ) ≤ t.2 ∧
    ∀ x : ℝ, 3 ≤ x → (a:ℝ) < x → x ≤ (a+2^k:ℕ) →
      sieveVolume x * (log x+1/2000) < (281/500:ℝ)

theorem checked_empty (k a m : ℕ) (s t : Bounds) (hend : a+2^k < 3)
    (heq : scan k a m s = t) : Checked k a m s t := by
  intro mask start
  exact ⟨scan_end mask heq start,fun _ low _ high => False.elim
    ((show ((a+2^k:ℕ):ℝ)<3 by exact_mod_cast hend).not_ge (low.trans high))⟩

theorem checked_cell (k a m : ℕ) (s t : Bounds) (e w : ℕ)
    (heq : scan k a m s = t) (hlog : LogCheck (a+2^k) e w) (hw : WordCheck s.2 w) :
    Checked k a m s t := by
  intro mask start
  refine ⟨scan_end mask heq start,?_⟩
  intro x low above below
  have hvol := mul_le_mul_of_nonneg_left (volume_antitone above.le) (by positivity : (0:ℝ)≤productScale)
  exact bound_of_words (hvol.trans start) (log_bound hlog) low below hw

theorem checked_unit (a m : ℕ) (s t : Bounds) (e w : ℕ)
    (heq : scan 0 a m s = t) (hlog : LogCheck (a+1) e w) (hw : WordCheck t.2 w) :
    Checked 0 a m s t := by
  intro mask start
  have finish := scan_end mask heq start
  refine ⟨finish,?_⟩
  intro x low above below
  simp only [pow_zero] at finish below
  have same : sievePrimes x = sievePrimes (a+1:ℕ) := by
    ext p
    simp only [mem_sievePrimes]
    refine and_congr_right' ⟨fun hp => hp.trans_le below,fun hp => ?_⟩
    have pd : p < a+1 := by exact_mod_cast hp
    have le : (p:ℝ) ≤ a := by exact_mod_cast Nat.lt_succ_iff.mp pd
    exact le.trans_lt above
  have hvol : sieveVolume x = sieveVolume (a+1:ℕ) := by simp [sieveVolume, same]
  rw [←hvol] at finish
  exact bound_of_words finish (log_bound hlog) low below hw

theorem checked_join (k a m : ℕ) (s mid t : Bounds)
    (left : Checked k a (m%2^(2^k)) s mid) (right : Checked k (a+2^k) (m >>> 2^k) mid t) :
    Checked (k+1) a m s t := by
  intro mask start
  obtain ⟨interim,lo⟩ := left (mask_left mask) start
  obtain ⟨final,hi⟩ := right (mask_right mask) interim
  have eq : a+2^(k+1)=a+2^k+2^k := by rw [pow_succ, Nat.mul_two]; omega
  rw [eq]
  refine ⟨final,?_⟩
  intro x low above below
  rcases le_or_gt x ((a+2^k:ℕ):ℝ) with less | more
  · exact lo x low above less
  · exact hi x low more below

end OppermannP2.EulerVolumeUpper
