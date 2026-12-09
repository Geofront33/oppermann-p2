import CompactDiagonalOccupied
import PositiveNarrowInverse
import Batteries.Tactic.OpenPrivate

/-! The occupied column energies can be summed on area before paying
the long-axis geometric decay. -/

namespace OppermannP2.CompactDiagonalRay

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open TailHeight (height2 height2_log)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes (ordinarySet markChecked)
open ScoreSievePhysicalPackets (mark)
open HeadTailPhysicalCuts (columnMode)
open ShiftedTailTransport (label witnessedTailColsAt)
open ActualMarkedIdentityBox (guardedEnergy)
open PrefixCrossedMomentsAudit (dyad G)
open WeightedAreaDiagonal (price clipBound rootBound)
open CompactDiagonalScalar
open PositiveNarrowTransport (actualNorm groupEnergy oddDiagonal)
open private dyad_pos dyad_add dyad_order G_pos from
  OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit

noncomputable section
open scoped Classical

private theorem mode_norm {n : ℕ} {terminal : ℕ → ℤ} {k : Cell} {i : ℕ}
    (height : 1230 ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (area : (k.1:ℝ)+k.2 ≤ (areaEnd i:ℝ)*height2 n)
    (long : (leftLong:ℝ)*height2 n ≤ (k.1:ℝ))
    (upper : (k.1:ℝ) ≤ 0.4444*height2 n) :
    actualNorm n terminal k ≤ sqrt 2*(0.896*sqrt (plainEval i:ℝ)+sqrt (markedEval i:ℝ)) := by
  let M := ((2^k.1:ℕ):ℝ)
  let C := witnessedTailColsAt n 0.4444 terminal k false
  let A (mode : Bool) := C.filter fun m => (label n m).1=mode
  have energy (mode : Bool) :
      4*M*groupEnergy n terminal k (mode,false)+4*M*groupEnergy n terminal k (mode,true) =
        4*M*guardedEnergy n 0.4444 (A mode) := by
    rw [←mul_add]
    exact congrArg (fun x => 4*M*x) (ActualMarkedIdentityBox.witnessed_mode_energy n 0.4444 terminal k false mode)
  have unmarked := CompactDiagonalOccupied.anchored_unmarked height large choices
    (filter_subset _ C : A false ⊆ C)
    (fun m hm => by simpa [label,columnMode,markChecked] using (mem_filter.mp hm).2)
    area long
  have marked := CompactDiagonalOccupied.anchored_marked height large choices
    (filter_subset _ C : A true ⊆ C)
    (fun m hm => by simpa [label,columnMode,markChecked] using (mem_filter.mp hm).2)
    area long upper
  have parity := ActualMarkedIdentityBox.parity_group_norm
    (fun g => 4*M*groupEnergy n terminal k g)
    (fun g => mul_nonneg (by positivity) (PositiveNarrowTransport.groupEnergy_nonneg n terminal k g))
  rw [energy false,energy true] at parity
  have a := sqrt_le_sqrt unmarked
  rw [sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num : (0:ℝ)≤0.896)] at a
  exact parity.trans (mul_le_mul_of_nonneg_left (add_le_add a (sqrt_le_sqrt marked)) (sqrt_nonneg _))

private theorem collision_growth {i : ℕ} {a h : ℝ}
    (height : 1230 ≤ h) (area : a ≤ (areaEnd i:ℝ)*h) (lower : (leftLong:ℝ)*h ≤ a) :
    rootBound ((leftLong:ℝ)*h) a h ≤ (h/1230)*sqrt (collisionEval i:ℝ) := by
  let y := h/1230
  let q := (areaEnd i:ℝ)
  let l := (leftLong:ℝ)
  let L := (1230:ℝ)*0.6931471808
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1230)).mpr height
  have yp : 0 < y := zero_lt_one.trans_le y1
  have hp : 0 < h := (by norm_num : (0:ℝ)<1230).trans_le height
  have lq : l ≤ q := le_of_mul_le_mul_of_pos_right (lower.trans area) hp
  have first : (a-l*h)*log 2 ≤ y*((q-l)*L) := by
    calc
      _ ≤ ((q-l)*h)*log 2 := mul_le_mul_of_nonneg_right (by linarith only [area]) (log_nonneg (by norm_num))
      _ ≤ ((q-l)*h)*0.6931471808 := mul_le_mul_of_nonneg_left log_two_lt_d9.le (mul_nonneg (sub_nonneg.mpr lq) hp.le)
      _ = _ := by unfold L y; ring
  have second : 2.81+max 0 (a-h/2)*log 2 ≤ y*(2.81+max 0 (q-0.5)*L) := by
    have m : max 0 (a-h/2) ≤ max 0 ((q-0.5)*h) := max_le_max le_rfl (by linarith only [area])
    have eq : max 0 ((q-0.5)*h) = max 0 (q-0.5)*h := by
      rw [max_mul_of_nonneg _ _ hp.le,zero_mul]
    rw [eq] at m
    calc
      _ ≤ 2.81+(max 0 (q-0.5)*h)*log 2 := by gcongr
      _ ≤ y*2.81+(max 0 (q-0.5)*h)*0.6931471808 := by
        apply add_le_add
        · nlinarith only [y1]
        · exact mul_le_mul_of_nonneg_left log_two_lt_d9.le (mul_nonneg (le_max_left _ _) hp.le)
      _ = _ := by unfold L y; ring
  have rad0 : 0 ≤ (collisionEval i:ℝ) := by
    unfold collisionEval
    push_cast
    change 0 ≤ 3.8+0.481*min ((q-l)*L) (2.81+max 0 (q-0.5)*L)
    have L0 : 0 ≤ L := by norm_num [L]
    have m0 := le_max_left (0:ℝ) (q-0.5)
    have sub0 := sub_nonneg.mpr lq
    positivity
  have rad : (3.8+0.481*min ((a-l*h)*log 2) (2.81+max 0 (a-h/2)*log 2)) ≤
      y*(collisionEval i:ℝ) := by
    have m := min_le_min first second
    simp only [mul_comm y,←min_mul_of_nonneg _ _ yp.le] at m
    unfold collisionEval
    push_cast
    change _ ≤ y*(3.8+0.481*min ((q-l)*L) (2.81+max 0 (q-0.5)*L))
    linarith only [m,y1]
  unfold rootBound
  refine (sqrt_le_sqrt rad).trans ?_
  rw [sqrt_mul yp.le]
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  exact (sqrt_le_sqrt (show y ≤ y^2 by nlinarith only [y1,mul_nonneg yp.le (sub_nonneg.mpr y1)])).trans_eq
    (sqrt_sq yp.le)

private theorem area_of_bucket {a : ℕ} {h : ℝ}
    (height : 1230 ≤ h) (top : (a:ℝ) ≤ 0.55*h) :
    let i := MonotoneAreaSum.bucket (0.55*h) (0.004*h) 15 a
    i < 15 ∧ (a:ℝ) ≤ (areaEnd i:ℝ)*h := by
  intro i
  have hp : 0 < h := (by norm_num : (0:ℝ)<1230).trans_le height
  have bound := MonotoneAreaSum.bucket_upper (bins:=15) (show 0<0.004*h by positivity) top
  have i15 : i < 15 := (min_le_right ..).trans_lt (by decide)
  refine ⟨i15,?_⟩
  unfold areaEnd
  push_cast
  have same : (0.55:ℝ)*h-(i:ℝ)*(0.004*h) = (0.55-0.004*(i:ℝ))*h := by ring
  exact bound.trans_eq same

private def normalizedEnergy (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) : ℝ :=
  (actualNorm n terminal k/1.644)^2/(4*((2^k.1:ℕ):ℝ))

private theorem energy_nonneg (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) :
    0 ≤ normalizedEnergy n terminal k := by unfold normalizedEnergy; positivity

private theorem energy_read (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) :
    sqrt (4*((2^k.1:ℕ):ℝ)*normalizedEnergy n terminal k) = actualNorm n terminal k/1.644 := by
  have pos : 0 < 4*((2^k.1:ℕ):ℝ) := by positivity
  unfold normalizedEnergy
  rw [mul_comm (4*((2^k.1:ℕ):ℝ)),div_mul_cancel₀ _ pos.ne',sqrt_sq]
  exact div_nonneg (PositiveNarrowTransport.actualNorm_nonneg n terminal k) (by norm_num)

private theorem exact_price (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) {r : ℝ}
    (li : 0 < k.1) :
    (r/2*oddDiagonal (2^(k.1-1)) (2^k.2) r)*actualNorm n terminal k =
      1.644*price (2^(k.1-1)) (2^k.2) r (normalizedEnergy n terminal k) := by
  have p : 2*2^(k.1-1) = (2:ℕ)^k.1 := by rw [mul_comm,←pow_succ,show k.1-1+1=k.1 by omega]
  unfold oddDiagonal price
  dsimp only
  rw [p]
  let M := ((2^k.1:ℕ):ℝ)
  let P := ((2^(k.1-1):ℕ):ℝ)
  let N := ((2^k.2:ℕ):ℝ)
  let norm := actualNorm n terminal k
  have norm0 := PositiveNarrowTransport.actualNorm_nonneg n terminal k
  have M0 : 0 < M := by unfold M; positivity
  have factor :
      WeightedOddBlock.diagonalBase (2^(k.1-1)) (2^k.2) (normalizedEnergy n terminal k) =
        (norm/1.644)*WeightedOddBlock.diagonalBase (2^(k.1-1)) (2^k.2) (1/(4*M)) := by
    unfold WeightedOddBlock.diagonalBase normalizedEnergy
    change sqrt ((norm/1.644)^2/(4*M)*P/(4*N)) = _
    rw [show (norm/1.644)^2/(4*M)*P/(4*N)=(norm/1.644)^2*(1/(4*M)*P/(4*N)) by ring,
      sqrt_mul (sq_nonneg _),sqrt_sq (div_nonneg norm0 (by norm_num))]
  rw [factor]
  change _ * norm = _
  ring

theorem near_sum {n : ℕ} {terminal : ℕ → ℤ} {r : ℝ} (height : 1230 ≤ height2 n)
    (large : 3 ≤ cutoff n) (rad : 0.4949*dyad (height2 n/2) ≤ r)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (T : Finset Cell) (li : ∀ k∈T,0<k.1)
    (long : ∀ k∈T, (leftLong:ℝ)*height2 n ≤ (k.1:ℝ) ∧ (k.1:ℝ) ≤ 0.4444*height2 n)
    (area : ∀ k∈T, 0.49*height2 n ≤ ((k.1+k.2:ℕ):ℝ) ∧ ((k.1+k.2:ℕ):ℝ) ≤ 0.55*height2 n) :
    let h := height2 n
    (∑ k∈T,price (2^(k.1-1)) (2^k.2) r (normalizedEnergy n terminal k)) ≤
      r*(6.27/8)*sqrt (1/2:ℝ)*0.4949^(-(1/2):ℝ)*G (1/2)*dyad (-0.0278*h)*
        (73.2*(h/1230)^2) := by
  let h := height2 n
  let E := normalizedEnergy n terminal
  let Q (i : ℕ) : ℝ := (quote i:ℝ)
  have hpos : 0 < h := (by norm_num : (0:ℝ)<1230).trans_le height
  have y1 : 1 ≤ h/1230 := (one_le_div (by norm_num : (0:ℝ)<1230)).mpr height
  have lng (k : Cell) (hk : k∈T) : (0.4444-16/1230)*h ≤ (k.1:ℝ) ∧ (k.1:ℝ) ≤ 0.4444*h := by
    simpa only [leftLong,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,show ((0.4444:ℚ):ℝ)=0.4444 by norm_num] using long k hk
  have frozen (k : Cell) (hk : k∈T) :
      sqrt (4*((2^k.1:ℕ):ℝ)*E k)*clipBound ((k.1:ℝ)+k.2) h*
        rootBound ((0.4444-16/1230)*h) ((k.1:ℝ)+k.2) h ≤
      (h/1230)*Q (MonotoneAreaSum.bucket (0.55*h) (0.004*h) 15 (k.1+k.2)) := by
    obtain ⟨hi,cap⟩ := area_of_bucket height (area k hk).2
    let i := MonotoneAreaSum.bucket (0.55*h) (0.004*h) 15 (k.1+k.2)
    have cap' : (k.1:ℝ)+k.2 ≤ (areaEnd i:ℝ)*h := by simpa only [Nat.cast_add] using cap
    have a := mode_norm height large choices cap' (long k hk).1 (long k hk).2
    have b := clip_at_area hi height cap'
    have c := collision_growth height cap' (show (leftLong:ℝ)*h ≤ (k.1:ℝ)+k.2 from
      (long k hk).1.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
    have eql : (0.4444-16/1230:ℝ)*h=(leftLong:ℝ)*h := by norm_num [leftLong]
    rw [eql,energy_read]
    have clip0 : 0 ≤ clipBound ((k.1:ℝ)+k.2) h :=
      le_min zero_le_one (mul_nonneg (by positivity) (dyad_pos _).le)
    have clipR0 : 0 ≤ (clip i:ℝ) := clip0.trans b
    have root0 : 0 ≤ rootBound ((leftLong:ℝ)*h) ((k.1:ℝ)+k.2) h := sqrt_nonneg _
    have norm0 := PositiveNarrowTransport.actualNorm_nonneg n terminal k
    calc
      _ ≤ (sqrt 2*(0.896*sqrt (plainEval i:ℝ)+sqrt (markedEval i:ℝ)))/1.644 *
          (clip i:ℝ)*((h/1230)*sqrt (collisionEval i:ℝ)) := by gcongr
      _ = (h/1230)*(sqrt 2*(0.896*sqrt (plainEval i:ℝ)+sqrt (markedEval i:ℝ))/
          1.644*(clip i:ℝ)*sqrt (collisionEval i:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (point_price hi clipR0 le_rfl le_rfl le_rfl le_rfl)
          (div_nonneg hpos.le (by norm_num))
  have sum := WeightedAreaDiagonal.compact_near_sum T height rad E
    (fun k _ => energy_nonneg n terminal k) li lng area Q quote_nonneg quote_antitone frozen
  refine sum.trans ?_
  let S : ℝ := ∑ i∈range 15,Q i
  have S0 : 0 ≤ S := sum_nonneg fun i _ => quote_nonneg i
  have q0 := quote_nonneg 0
  have cap : 0.004*h*S+Q 0 ≤ (h/1230)*73.2 := by
    calc
      _ ≤ (h/1230)*(0.004*1230*S+Q 0) := by nlinarith only [mul_le_mul_of_nonneg_right y1 q0]
      _ ≤ _ := mul_le_mul_of_nonneg_left quote_total (by positivity)
  have c0 : 0 ≤ r*(6.27/8)*sqrt (1/2:ℝ)*0.4949^(-(1/2):ℝ)*G (1/2)*dyad (-0.0278*h) := by
    have rp := (mul_pos (by norm_num : (0:ℝ)<0.4949) (dyad_pos (h/2))).trans_le rad
    have := (G_pos (by norm_num : (0:ℝ)<1/2)).le
    have := (dyad_pos (-0.0278*h)).le
    positivity
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ h/1230)).trans_eq (by ring)) c0

#print axioms near_sum

end
end OppermannP2.CompactDiagonalRay
