import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The quadratic block upper bound used in the terminal half-window sieve. -/

namespace OppermannP2.HalfTerminalQuadratic

noncomputable section

def alpha (R : ℕ) : ℝ := 2/((R:ℝ)+1)

def beta (R : ℕ) : ℝ := 2/((R:ℝ)*((R:ℝ)+1))

def blockUpper (R k : ℕ) : ℝ := 1-alpha R*k+beta R*(k.choose 2)

theorem blockUpper_factor {R : ℕ} (positive : 0<R) (k : ℕ) :
    blockUpper R k = ((k:ℝ)-R)*((k:ℝ)-R-1)/((R:ℝ)*((R:ℝ)+1)) := by
  have rp : (0:ℝ)<R := by exact_mod_cast positive
  unfold blockUpper alpha beta
  rw [Nat.cast_choose_two]
  field_simp
  ring

/-- The roots of the majorant are consecutive integers. -/
theorem blockUpper_ge_empty {R : ℕ} (positive : 0<R) (k : ℕ) :
    (if k=0 then (1:ℝ) else 0) ≤ blockUpper R k := by
  by_cases zero : k=0
  · subst k
    simp [blockUpper]
  rw [ite_eq_right zero, blockUpper_factor positive]
  have rp : (0:ℝ)<R := by exact_mod_cast positive
  apply div_nonneg _ (by positivity)
  by_cases before : k≤R
  · have h : (k:ℝ)≤R := by exact_mod_cast before
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have h : (R:ℝ)+1≤k := by exact_mod_cast (show R+1≤k by omega)
    exact mul_nonneg (by linarith) (by linarith)

def oldWeight (empty : Bool) (mark residual : ℝ) : ℝ := if empty then residual else mark

def newWeight (empty : Bool) (mark residual fresh : ℝ) (k : ℕ) : ℝ :=
  if k=0 then oldWeight empty mark residual else if k=1 ∧ empty=true then fresh else 0

/-- During a marked update, the old single-hit term is covered by the
same polynomial. The only additional conditions concern one or more
hits when the old prefix is empty. -/
theorem marked_upper {R M k : ℕ} (positive : 0<R) (live : k≤M)
    (empty : Bool) {mark residual fresh first second : ℝ} (mark_nonnegative : 0≤mark)
    (one_hit : alpha R*first ≤ residual-fresh)
    (more_hits : ∀ j : ℕ, 2≤j → j≤M →
      alpha R*j*first-residual ≤ beta R*(j.choose 2)*second) :
    newWeight empty mark residual fresh k ≤ oldWeight empty mark residual-
      alpha R*k*oldWeight empty mark first+beta R*(k.choose 2)*oldWeight empty mark second := by
  cases empty
  · have h := mul_le_mul_of_nonneg_right (blockUpper_ge_empty positive k) mark_nonnegative
    rw [show blockUpper R k*mark = mark-alpha R*k*mark+beta R*(k.choose 2)*mark by
      unfold blockUpper
      ring] at h
    simpa [newWeight,oldWeight,ite_mul] using h
  · by_cases zero : k=0
    · subst k
      simp [newWeight,oldWeight]
    by_cases one : k=1
    · subst k
      simp [newWeight,oldWeight]
      linarith only [one_hit]
    · simp only [newWeight,oldWeight,zero,one,ite_false,ite_true,false_and]
      linarith only [more_hits k (by omega) live]

def quotient (x a : ℝ) (k : ℕ) : ℝ := (x*k-a)/(k*((k:ℝ)-1))

theorem quotient_step (x a : ℝ) {k : ℕ} (size : 2≤k) :
    quotient x a (k+1)-quotient x a k =
      (2*a-x*((k:ℝ)+1))/(((k:ℝ)-1)*k*(k+1)) := by
  have kr : (2:ℝ)≤k := by exact_mod_cast size
  unfold quotient
  push_cast
  field_simp [show (k:ℝ)≠0 by linarith, show (k:ℝ)-1≠0 by linarith, show (k:ℝ)+1≠0 by linarith] <;> ring

/-- Clamp the floor of `2a/x` to the allowed block sizes. Integer steps
increase up to this point and decrease after it, including ties. -/
theorem quotient_le_at_clamp {x a : ℝ} {F M k : ℕ} (hx : 0≤x)
    (low : x*F≤2*a) (high : 2*a≤x*((F:ℝ)+1)) (start : 2≤k) (stop : k≤M) :
    quotient x a k ≤ quotient x a (min M (max 2 F)) := by
  let peak := min M (max 2 F)
  have peak_lo : 2≤peak := le_min (start.trans stop) (le_max_left ..)
  have peak_hi : peak≤M := min_le_left ..
  have increasing : MonotoneOn (quotient x a) (Set.Icc 2 peak) := by
    apply monotoneOn_of_le_succ Set.ordConnected_Icc
    intro j _ hj next
    have j2 := (Set.mem_Icc.mp hj).1
    have jp : j+1≤peak := (Set.mem_Icc.mp next).2
    have fit : j+1≤F := by
      have hp : peak≤max 2 F := min_le_right ..
      omega
    have fr : (j:ℝ)+1≤F := by exact_mod_cast fit
    have jr : (2:ℝ)≤j := by exact_mod_cast j2
    apply sub_nonneg.mp
    change 0 ≤ quotient x a (j+1)-quotient x a j
    rw [quotient_step x a j2]
    exact div_nonneg (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left fr hx).trans low))
      (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity))
  have decreasing : AntitoneOn (quotient x a) (Set.Icc peak M) := by
    apply antitoneOn_of_succ_le Set.ordConnected_Icc
    intro j _ hj next
    have j2 := peak_lo.trans (Set.mem_Icc.mp hj).1
    have jp : j+1≤M := (Set.mem_Icc.mp next).2
    have fit : F≤j := by
      have small : peak<M := lt_of_le_of_lt (Set.mem_Icc.mp hj).1 (by omega)
      have eq : peak=max 2 F := min_eq_right (by dsimp [peak] at small; omega)
      exact (le_max_right _ _).trans (eq ▸ (Set.mem_Icc.mp hj).1)
    have fr : (F:ℝ)+1≤(j:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ fit
    have jr : (2:ℝ)≤j := by exact_mod_cast j2
    apply sub_nonpos.mp
    change quotient x a (j+1)-quotient x a j ≤ 0
    rw [quotient_step x a j2]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (high.trans (mul_le_mul_of_nonneg_left fr hx)))
      (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity))
  by_cases order : k≤peak
  · exact increasing ⟨start,order⟩ ⟨peak_lo,le_rfl⟩ order
  · exact decreasing ⟨le_rfl,peak_hi⟩ ⟨le_of_not_ge order,stop⟩ (le_of_not_ge order)

def firstResidual (R a b : ℕ) : ℕ := min a ((a-b)*(R+1)/2)

theorem firstResidual_sound (R : ℕ) {a b : ℕ} (fit : b≤a) :
    alpha R*(firstResidual R a b:ℝ) ≤ (a:ℝ)-b := by
  have rounded : firstResidual R a b*2 ≤ (a-b)*(R+1) :=
    (Nat.mul_le_mul_right 2 (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  have real : (firstResidual R a b:ℝ)*2 ≤ ((a:ℝ)-b)*((R:ℝ)+1) := by
    exact_mod_cast rounded
  unfold alpha
  rw [show (2:ℝ)/((R:ℝ)+1)*firstResidual R a b = (firstResidual R a b:ℝ)*2/((R:ℝ)+1) by ring]
  exact (div_le_iff₀ (by positivity)).mpr real

def bestCount (R a first M : ℕ) : ℕ := min M (max 2 (a*(R+1)/first))

def secondResidual (R a first M : ℕ) : ℕ :=
  if first=0 then 0 else
    let k := bestCount R a first M
    (R*(2*first*k-a*(R+1))) ⌈/⌉ (k*(k-1))

theorem secondResidual_sound {R M k : ℕ} (positive : 0<R) (a first : ℕ)
    (start : 2≤k) (stop : k≤M) :
    alpha R*k*first-(a:ℝ) ≤ beta R*(k.choose 2)*(secondResidual R a first M:ℝ) := by
  by_cases zero : first=0
  · simp [secondResidual,zero]
  let F := a*(R+1)/first
  let p := bestCount R a first M
  let x := alpha R*(first:ℝ)
  have r : 0<(R:ℝ) := by exact_mod_cast positive
  have fp : 0<first := Nat.pos_of_ne_zero zero
  have scale : 0 < (R:ℝ)+1 := by linarith
  have shift : x=((first:ℝ)*2)/((R:ℝ)+1) := by unfold x alpha; ring
  have low_nat : F*first ≤ a*(R+1) := Nat.div_mul_le_self ..
  have high_nat : a*(R+1) < (F+1)*first := (Nat.div_lt_iff_lt_mul fp).mp (Nat.lt_succ_self F)
  have low_real : (F:ℝ)*first ≤ (a:ℝ)*((R:ℝ)+1) := by exact_mod_cast low_nat
  have high_real : (a:ℝ)*((R:ℝ)+1) ≤ ((F:ℝ)+1)*first := by exact_mod_cast high_nat.le
  have low : x*F ≤ 2*a := by
    rw [shift, div_mul_eq_mul_div]
    apply (div_le_iff₀ scale).mpr
    linarith only [low_real]
  have high : 2*a ≤ x*((F:ℝ)+1) := by
    rw [shift, div_mul_eq_mul_div]
    apply (le_div_iff₀ scale).mpr
    linarith only [high_real]
  have xp : 0≤x := by rw [shift]; positivity
  have peak : quotient x a k ≤ quotient x a p := quotient_le_at_clamp xp low high start stop
  have p2 : 2≤p := le_min (start.trans stop) (le_max_left ..)
  have raw : 2*(first:ℝ)*p-(a:ℝ)*((R:ℝ)+1) ≤ ((2*first*p-a*(R+1):ℕ):ℝ) := by
    by_cases fit : a*(R+1)≤2*first*p
    · simp [Nat.cast_sub fit]
    · have real : (2:ℝ)*first*p ≤ (a:ℝ)*((R:ℝ)+1) := by exact_mod_cast (le_of_not_ge fit)
      exact (sub_nonpos.mpr real).trans (Nat.cast_nonneg _)
  have pden : 0<p*(p-1) := Nat.mul_pos (by omega) (by omega)
  have rounded : R*(2*first*p-a*(R+1)) ≤ p*(p-1)*secondResidual R a first M := by
    unfold secondResidual
    rw [ite_eq_right zero]
    exact (ceilDiv_le_iff_le_mul pden).mp le_rfl
  have arithmetic : (R:ℝ)*(2*(first:ℝ)*p-(a:ℝ)*((R:ℝ)+1)) ≤
      (p:ℝ)*((p:ℝ)-1)*(secondResidual R a first M:ℝ) := by
    have exact_word : (R:ℝ)*((2*first*p-a*(R+1):ℕ):ℝ) ≤
        (p:ℝ)*((p:ℝ)-1)*(secondResidual R a first M:ℝ) := by
      have casted : (R:ℝ)*((2*first*p-a*(R+1):ℕ):ℝ) ≤
          (p:ℝ)*((p-1:ℕ):ℝ)*(secondResidual R a first M:ℝ) := by exact_mod_cast rounded
      rwa [Nat.cast_sub (by omega : 1≤p), Nat.cast_one] at casted
    exact (mul_le_mul_of_nonneg_left raw r.le).trans exact_word
  have pReal : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  have kReal : (1:ℝ)<k := by exact_mod_cast (show 1<k by omega)
  have dn : 0 < (R:ℝ)*((R:ℝ)+1) := mul_pos r scale
  have factor : (x*p-a)*((R:ℝ)*((R:ℝ)+1)) =
      (R:ℝ)*(2*(first:ℝ)*p-(a:ℝ)*((R:ℝ)+1)) := by
    rw [shift]
    field_simp
  have bound : quotient x a p ≤ (secondResidual R a first M:ℝ)/((R:ℝ)*((R:ℝ)+1)) := by
    apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) dn).mpr
    rw [factor,mul_comm (secondResidual R a first M:ℝ)]
    exact arithmetic
  have final := (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) dn).mp (peak.trans bound)
  apply (mul_le_mul_iff_of_pos_right dn).mp
  rw [beta,Nat.cast_choose_two]
  have rewrite : (2/((R:ℝ)*((R:ℝ)+1))*((k:ℝ)*(k-1)/2)*
      (secondResidual R a first M:ℝ))*((R:ℝ)*((R:ℝ)+1)) =
      (secondResidual R a first M:ℝ)*((k:ℝ)*(k-1)) := by
    field_simp
  rw [rewrite,show alpha R*(k:ℝ)*first-a=x*k-a by unfold x; ring]
  exact final

theorem marked_upper_from_residuals {R M k a b : ℕ} (positive : 0<R) (live : k≤M)
    (fit : b≤a) (empty : Bool) {mark : ℝ} (mark_nonnegative : 0≤mark) :
    newWeight empty mark a b k ≤ oldWeight empty mark a-
      alpha R*k*oldWeight empty mark (firstResidual R a b)+
      beta R*(k.choose 2)*oldWeight empty mark (secondResidual R a (firstResidual R a b) M) :=
  marked_upper positive live empty mark_nonnegative (firstResidual_sound R fit)
    (fun _ start stop => secondResidual_sound positive a (firstResidual R a b) start stop)

#print axioms blockUpper_ge_empty
#print axioms marked_upper
#print axioms quotient_step
#print axioms quotient_le_at_clamp
#print axioms secondResidual_sound
#print axioms marked_upper_from_residuals

end
end OppermannP2.HalfTerminalQuadratic
