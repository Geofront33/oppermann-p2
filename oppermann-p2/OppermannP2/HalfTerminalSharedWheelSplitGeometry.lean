import OppermannP2.HalfTerminalSharedWheelSplitPolynomial
import OppermannP2.HalfTerminalSharedWheel30030Program

/-! Use the two radii together and check the large wheel only near the origin. -/

namespace OppermannP2.HalfTerminalSharedWheel.Split

open LegendreP2 Greaves.Wheel
open Period30030 (lower upper run startWave)

def clip : ℕ := 1000
def smallCap : ℕ := 2309
def stop : ℕ := 4441

def knot (i : ℕ) : ℕ := if i ≤ smallCap then i else 13*(i-smallCap+177)

def bandIndex (j : ℕ) : ℕ := if j < smallCap then j else smallCap+(j/13-177)

theorem knot_stop : knot stop=30017 := by decide

theorem selected_band (j : ℕ) : knot (bandIndex j) ≤ j ∧ j < knot (bandIndex j+1) := by
  unfold bandIndex knot smallCap
  split <;> split <;> split <;> omega

theorem selected_live {j : ℕ} (h : j < knot stop) : bandIndex j < stop := by
  rw [knot_stop] at h
  unfold bandIndex smallCap stop
  split <;> omega

theorem cell_wide {i : ℕ} (h : knot i<smallCap) : knot (i+1)=knot i+1 := by
  unfold knot smallCap at *
  split at h <;> split <;> omega

theorem cell_narrow (i : ℕ) : knot (i+1) ≤ 13*(knot i/13+1) := by
  unfold knot smallCap
  split <;> split <;> omega

theorem knot_step (i : ℕ) : knot i<knot (i+1) := by
  unfold knot smallCap
  split <;> split <;> omega

def affine (word : ℕ → ℕ) (j scale : ℕ) : Polynomial :=
  let m := (word (j+1):ℤ)-word j
  ⟨0,2002*m,2002*scale*(word j-j*m)⟩

theorem affine_eval (word : ℕ → ℕ) (j scale : ℕ) (scalePos : 0 < scale) (r : ℝ) :
    (affine word j scale).eval r = 2002*(scale:ℝ)*Blend (fun k => (word k:ℝ)) j (r/scale-j) := by
  have nonzero : (scale:ℝ)≠0 := by exact_mod_cast scalePos.ne'
  unfold affine Polynomial.eval Blend
  push_cast
  field_simp
  ring

def side (upper : Bool) : ℤ := if upper then 1 else -1

def smaller (j : ℕ) (narrow upper : Bool) : Polynomial :=
  let scale : ℕ := if narrow then 13 else 1
  if j < smallCap then
    affine (if upper then Full.upper else Full.lower) j scale
  else ⟨if narrow then 16 else 208,0,side upper*2002*1058*scale⟩

theorem smaller_bounds {j : ℕ} (narrow : Bool) {r c : ℝ} (r0 : 0 ≤ r)
    (room : j < smallCap →
      let scale : ℝ := if narrow then 13 else 1
      (j:ℝ) ≤ r/scale ∧ r/scale < (j:ℝ)+1) :
    let scale : ℝ := if narrow then 13 else 1
    (smaller j narrow false).eval r ≤ 2002*scale*twiceMass 2310 (r/scale) c ∧
      2002*scale*twiceMass 2310 (r/scale) c ≤ (smaller j narrow true).eval r := by
  by_cases before : j < smallCap
  · obtain ⟨lo,hi⟩ := room before
    have line := twiceMass2310_cell (c:=c) before lo hi
    have scalePos : 0 < (if narrow then 13 else 1 : ℕ) := by cases narrow <;> decide
    simp only [smaller,ite_eq_left before,Bool.false_eq_true,↓reduceIte,
      affine_eval _ _ _ scalePos]
    cases narrow <;> simp at line ⊢ <;> constructor <;>
      linarith only [line.1,line.2]
  simp only [smaller,ite_eq_right before]
  cases narrow
  · have tail := twiceMass2310_residual r0 c
    norm_num [Polynomial.eval,side]
    constructor <;> nlinarith only [tail.1,tail.2]
  · have tail := twiceMass2310_residual (show 0 ≤ r/13 by positivity) c
    norm_num [Polynomial.eval,side]
    constructor <;> nlinarith only [tail.1,tail.2]

def splitPolynomial (i : ℕ) (upper : Bool) : Polynomial :=
  (smaller (knot i) false upper).sub (smaller (knot i/13) true (!upper))

def directPolynomial (i : ℕ) (above : Bool) : Polynomial :=
  affine (if above then upper else lower) (knot i) 1

def farPolynomial (above : Bool) : Polynomial := ⟨192,0,side above*2002*2*7406⟩

theorem split_bounds {i : ℕ} {r c : ℝ} (r0 : 0 ≤ r) (start : (knot i:ℝ) ≤ r)
    (finish : r < (knot (i+1):ℝ)) :
    (splitPolynomial i false).eval r ≤ 2002*twiceMass 30030 r c ∧
      2002*twiceMass 30030 r c ≤ (splitPolynomial i true).eval r := by
  have first := smaller_bounds (j:=knot i) false (c:=c) r0 (by
    intro fit
    have next := cell_wide fit
    simp only [Bool.false_eq_true,↓reduceIte,div_one]
    rw [next,Nat.cast_add,Nat.cast_one] at finish
    exact ⟨start,finish⟩)
  have second := smaller_bounds (j:=knot i/13) true (c:=c/13) r0 (by
    intro fit
    have a : (knot i/13)*13 ≤ knot i := Nat.div_mul_le_self _ _
    have b := cell_narrow i
    norm_num
    constructor
    · apply (le_div_iff₀ (by norm_num : (0:ℝ)<13)).mpr
      exact (by exact_mod_cast a : ((knot i/13:ℕ):ℝ)*13 ≤ knot i).trans start
    · apply (div_lt_iff₀ (by norm_num : (0:ℝ)<13)).mpr
      exact finish.trans_le (by exact_mod_cast (show knot (i+1)≤(knot i/13+1)*13 by omega)))
  have expand := twiceMass_addPrime (W:=2310) (q:=13) (by decide) (by decide) (by decide) r c
  change twiceMass 30030 r c=twiceMass 2310 r c-13*twiceMass 2310 (r/13) (c/13) at expand
  simp only [splitPolynomial,Polynomial.eval_sub,Bool.not_false,Bool.not_true]
  norm_num at first second
  rw [expand]
  constructor <;> linarith only [first.1,first.2,second.1,second.2]

theorem direct_bounds {result : Wave} (cornerCheck : run 0 clip startWave=some result)
    {i : ℕ} (visible : knot i<clip) {r c : ℝ} (r0 : 0 ≤ r) (start : (knot i:ℝ) ≤ r)
    (finish : r < (knot (i+1):ℝ)) :
    (directPolynomial i false).eval r ≤ 2002*twiceMass 30030 r c ∧
      2002*twiceMass 30030 r c ≤ (directPolynomial i true).eval r := by
  have edge := cell_wide (show knot i<smallCap from visible.trans (by decide))
  have lt : r < (knot i:ℝ)+1 := by simpa only [edge,Nat.cast_add,Nat.cast_one] using finish
  have floor : ⌊r⌋₊=knot i := (Nat.floor_eq_iff r0).mpr ⟨start,lt⟩
  have h := Period30030.corners (limit:=clip) (by decide) cornerCheck
  have rm : 2*(r/2)=r := by ring
  have range : ⌊2*(r/2)⌋₊+1≤clip := by rw [rm,floor]; omega
  have bounds := phase_of_clipped_corners (W:=30030) (limit:=clip) (by decide) (by decide)
    (fun k => (lower k:ℤ)) (fun k => (upper k:ℤ)) h (by positivity) range c
  simp only [rm,floor,Int.cast_natCast] at bounds
  simp only [directPolynomial,Bool.false_eq_true,↓reduceIte,affine_eval _ _ _ (by decide : 0<1),Nat.cast_one,
    div_one,mul_one,twiceMass,Blend]
  constructor <;> linarith only [bounds.1,bounds.2]

theorem far_polynomial_bounds {r c : ℝ} (r0 : 0 ≤ r) :
    (farPolynomial false).eval r ≤ 2002*twiceMass 30030 r c ∧
      2002*twiceMass 30030 r c ≤ (farPolynomial true).eval r := by
  have data := abs_le.mp (residual30030 (show 0≤r/2 by positivity) c)
  norm_num [farPolynomial,Polynomial.eval,side,twiceMass]
  constructor <;> nlinarith only [data.1,data.2]

#print axioms split_bounds
#print axioms direct_bounds
#print axioms far_polynomial_bounds

end OppermannP2.HalfTerminalSharedWheel.Split
