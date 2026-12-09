import OccupiedSmoothEnergy
import WeightedAreaDiagonal
import Batteries.Tactic.OpenPrivate

/-! One directed fifteen-entry scalar check for the high D9 diagonal. -/

namespace OppermannP2.CompactDiagonalScalar

open Finset Real
open PrefixCrossedMomentsAudit (dyad)
open private harmonicWords squareWords word scale from SmoothProfileTable
open private dyad_order dyad_rpow from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open scoped Classical

def leftLong : ℚ := 0.4444-16/1230

def areaEnd (i : ℕ) : ℚ := 0.55-0.004*(i:ℚ)

def smoothEnd (i : ℕ) : ℚ :=
  max 0.044 (min 0.124 (1.000456*(areaEnd i+2/1230)-0.4444))

def quotientStep : ℚ := (0.4444+1/1230-0.124)/12

def markFloor (j : ℕ) : ℚ := max 0.124 (leftLong-quotientStep*(j+1:ℕ))

def plainIndex (i : ℕ) : ℕ := ⌊32*leftLong/smoothEnd i⌋₊

def quotientIndex (i j : ℕ) : ℕ := ⌊32*quotientStep*(j:ℚ)/smoothEnd i⌋₊

def plainEval (i : ℕ) : ℚ := (word squareWords (plainIndex i):ℚ)/scale

def markedEval (i : ℕ) : ℚ := 2.004/(1230*0.6931471803)*∑ j ∈ range 12,
  (1-(263/125:ℚ)*markFloor j)^2/markFloor j*
    ((word harmonicWords (quotientIndex i j):ℚ)/scale)*(1+quotientStep*(1230*0.6931471808)/2)

def collisionEval (i : ℕ) : ℚ := 3.8+0.481*min ((areaEnd i-leftLong)*(1230*0.6931471808))
  (2.81+max 0 (areaEnd i-0.5)*(1230*0.6931471808))

private def roots : Array (ℕ×ℕ×ℕ) := #[
  (7779598,38871120,506516966), (6443446,37031563,490057109), (5317816,35281276,473024844),
  (4202593,33719227,455355944), (3303698,31774194,436973190), (2479697,30032413,417782362),
  (1773409,28226102,397666487), (1258465,26521770,376477314), (847888,24757573,354022176),
  (541150,23257676,330042777), (541150,21430098,304178841), (541150,19916211,275900889),
  (541150,18313742,244372326), (541150,16939866,226971585), (541150,15629879,226971585)]

def ordinaryRoot (i : ℕ) : ℚ := ((roots[i]!).1:ℚ)/100000000

def markedRoot (i : ℕ) : ℚ := ((roots[i]!).2.1:ℚ)/100000000

def collisionRoot (i : ℕ) : ℚ := ((roots[i]!).2.2:ℚ)/100000000

def clip (i : ℕ) : ℚ := if i=14 then 0.005 else if i=13 then 0.84 else 1

def quote (i : ℕ) : ℚ :=
  1.414213563*(0.896*ordinaryRoot i+markedRoot i)/1.644*clip i*collisionRoot i

private def rowValid (i : ℕ) : Bool := decide (
  plainEval i ≤ ordinaryRoot i^2 ∧ markedEval i ≤ markedRoot i^2 ∧
  collisionEval i ≤ collisionRoot i^2 ∧ (i=14 ∨ quote (i+1) ≤ quote i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedRows : (List.range 15).all rowValid = true := by decide +kernel

private theorem verifiedRow {i : ℕ} (h : i < 15) :
    plainEval i ≤ ordinaryRoot i^2 ∧ markedEval i ≤ markedRoot i^2 ∧
      collisionEval i ≤ collisionRoot i^2 ∧ (i=14 ∨ quote (i+1) ≤ quote i) :=
  of_decide_eq_true (List.all_eq_true.mp checkedRows i (List.mem_range.mpr h))

theorem quote_nonneg (i : ℕ) : 0 ≤ (quote i:ℝ) := by
  exact_mod_cast (show 0 ≤ quote i by
    have hc : 0 ≤ clip i := by unfold clip; split_ifs <;> norm_num
    unfold quote ordinaryRoot markedRoot collisionRoot
    positivity)

theorem quote_antitone : AntitoneOn (fun i => (quote i:ℝ)) (Set.Iio 15) := by
  intro i hi j hj ij
  change j < 15 at hj
  induction j,ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j ij ih =>
    have cap := (verifiedRow (by omega : j<15)).2.2.2.resolve_left (by omega)
    exact (show (quote (j+1):ℝ) ≤ quote j by exact_mod_cast cap).trans (ih (by omega))

theorem quote_total : (0.004:ℝ)*1230*(∑ i∈range 15,(quote i:ℝ))+(quote 0:ℝ) ≤ 73.2 := by
  have c : (123/25:ℚ)*(∑ i∈range 15,quote i)+quote 0 ≤ 366/5 := by decide +kernel
  have cr : (123/25:ℝ)*(∑ i∈range 15,(quote i:ℝ))+(quote 0:ℝ) ≤ 366/5 := by
    have cast := (Rat.cast_le (K:=ℝ)).mpr c
    push_cast at cast
    exact cast
  norm_num at cr ⊢
  exact cr

theorem plain_eval (i : ℕ) :
    SmoothProfileTable.squareProfile (plainIndex i) = (plainEval i:ℝ) := by
  change (word squareWords (plainIndex i):ℝ)/scale = (plainEval i:ℝ)
  unfold plainEval
  push_cast
  rfl

theorem harmonic_eval (i j : ℕ) :
    SmoothProfileTable.harmonicProfile (quotientIndex i j) =
      (((word harmonicWords (quotientIndex i j):ℚ)/scale : ℚ):ℝ) := by
  change (word harmonicWords (quotientIndex i j):ℝ)/scale = _
  push_cast
  rfl

theorem point_price {i : ℕ} (hi : i < 15) {x y z clipVal : ℝ} (clip0 : 0 ≤ clipVal)
    (hp : x ≤ (plainEval i:ℝ)) (hm : y ≤ (markedEval i:ℝ))
    (hr : z ≤ (collisionEval i:ℝ)) (hc : clipVal ≤ (clip i:ℝ)) :
    sqrt 2*(0.896*sqrt x+sqrt y)/1.644*clipVal*sqrt z ≤ (quote i:ℝ) := by
  obtain ⟨p,m,rc,_⟩ := verifiedRow hi
  have px : sqrt x ≤ (ordinaryRoot i:ℝ) := (sqrt_le_sqrt (hp.trans (by exact_mod_cast p))).trans_eq
    (sqrt_sq (by unfold ordinaryRoot; positivity))
  have py : sqrt y ≤ (markedRoot i:ℝ) := (sqrt_le_sqrt (hm.trans (by exact_mod_cast m))).trans_eq
    (sqrt_sq (by unfold markedRoot; positivity))
  have pz : sqrt z ≤ (collisionRoot i:ℝ) := (sqrt_le_sqrt (hr.trans (by exact_mod_cast rc))).trans_eq
    (sqrt_sq (by unfold collisionRoot; positivity))
  have s2 : sqrt 2 ≤ 1.414213563 := (sqrt_le_sqrt (by norm_num : (2:ℝ)≤1.414213563^2)).trans_eq
    (sqrt_sq (by norm_num))
  unfold quote
  push_cast
  have p0 : 0 ≤ (ordinaryRoot i:ℝ) := (sqrt_nonneg _).trans px
  have m0 : 0 ≤ (markedRoot i:ℝ) := (sqrt_nonneg _).trans py
  have c0 : 0 ≤ (clip i:ℝ) := clip0.trans hc
  gcongr

private theorem clip_coefficient : ((11/5:ℝ)/0.4949)^(3/2:ℝ) ≤ 9.38 := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by norm_num)
  rw [←rpow_natCast,←rpow_mul (by norm_num : (0:ℝ)≤11/5/0.4949)]
  norm_num [rpow_natCast]

private theorem dyad_neg_seven_halves : dyad (-3.5:ℝ) ≤ 0.0884 := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by norm_num)
  unfold dyad
  rw [←rpow_natCast,←rpow_mul (by norm_num : (0:ℝ)≤2)]
  rw [show (-3.5:ℝ)*((2:ℕ):ℝ)=(-7:ℤ) by norm_num,rpow_intCast]
  norm_num

theorem clip_at_area {i : ℕ} (hi : i<15) {a h : ℝ}
    (height : 1230 ≤ h) (area : a ≤ (areaEnd i:ℝ)*h) :
    WeightedAreaDiagonal.clipBound a h ≤ (clip i:ℝ) := by
  unfold WeightedAreaDiagonal.clipBound clip
  by_cases last : i=14
  · subst i
    have ar : a ≤ 0.494*h := by norm_num [areaEnd] at area ⊢; exact area
    have exponent : (3/2:ℝ)*(a-h/2) ≤ -11 := by linarith only [ar,height]
    have bound := dyad_order exponent
    have exactDyad : dyad (-11:ℝ) = 1/2048 := by
      unfold dyad
      rw [show (-11:ℝ)=(-11:ℤ) by norm_num,rpow_intCast]
      norm_num
    rw [exactDyad] at bound
    simp only [ite_true]
    refine (min_le_right ..).trans ((mul_le_mul clip_coefficient bound
      (show 0 ≤ dyad _ by unfold dyad; positivity) (by norm_num)).trans ?_)
    norm_num
  · rw [ite_eq_right last]
    by_cases next : i=13
    · subst i
      have ar : a ≤ 0.498*h := by norm_num [areaEnd] at area ⊢; exact area
      have exponent : (3/2:ℝ)*(a-h/2) ≤ -3.5 := by linarith only [ar,height]
      simp only [ite_true]
      refine (min_le_right ..).trans ((mul_le_mul clip_coefficient
        ((dyad_order exponent).trans dyad_neg_seven_halves)
        (show 0 ≤ dyad _ by unfold dyad; positivity) (by norm_num)).trans ?_)
      norm_num
    · simpa only [ite_eq_right next,Rat.cast_one] using (min_le_left (1:ℝ) _)

#print axioms quote_total
#print axioms point_price
#print axioms clip_at_area

end OppermannP2.CompactDiagonalScalar
