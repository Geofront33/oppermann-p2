import OppermannP2.Analytic.ButheReciprocalBins
import OppermannP2.Analytic.ButheReciprocalLoglog
import LegendreP2.DusartReduction

/-! A directed reciprocal-prime ledger for the short part of the product estimate. -/

namespace OppermannP2.ButheTransfer.ReciprocalBins

open Real Finset LegendreP2.Cutpoints
open OppermannP2.ExplicitChebyshevButhe (logDen)
open LegendreP2.DusartReduction (D)
open private cumulative_mono from LegendreP2.Cutpoints

theorem consecutive_mass {a width : ℕ} :
    (∑ j ∈ (range width).filter (fun j => (a+1+j).Prime),1/((a:ℝ)+1+j)) =
      mass a (a+width) := by
  rw [Finset.sum_filter]
  have terms : (∑ j∈range width, if (a+1+j).Prime then 1/((a:ℝ)+1+j) else 0) =
      ∑ j∈range width,term (a+1+j) := by
    apply sum_congr rfl
    intro j _
    simp only [term,Nat.cast_add,Nat.cast_one]
  rw [terms]
  have interval : (∑ j∈Ico (a+1) (a+width+1),term j) =
      ∑ j∈range width,term (a+1+j) := by
    rw [sum_Ico_eq_sum_range,show a+width+1-(a+1)=width by omega]
  rw [←interval,sum_Ico_eq_sub _ (by omega)]
  rfl

noncomputable def shifted (base : ℕ) (x : ℝ) : ℝ := mass base ⌊x⌋₊-log (logFactor*log x)

theorem shifted_difference (base : ℕ) {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    shifted base y-shifted base x=D y-D x := by
  unfold shifted mass D
  rw [log_mul (by norm_num) (log_pos hy).ne',log_mul (by norm_num) (log_pos hx).ne']
  ring

structure Carry where
  point : ℕ
  lo : ℤ
  hi : ℤ
  minimum : ℤ
  lateLower : ℤ
  lateUpper : ℤ
  deriving DecidableEq

abbrev lateCut : ℕ := 2^25

def Carry.start (base : ℕ) : Carry :=
  ⟨base,0,0,-(logLogWords base).2,-(logLogWords base).2,-(logLogWords base).1⟩

def Carry.advance (s : Carry) (endpoint : ℕ) (debit credit : ℤ) : Carry :=
  let low := s.lo-(logLogWords endpoint).2
  let high := s.hi+credit-(logLogWords s.point).1
  ⟨endpoint,s.lo+debit,s.hi+credit,min s.minimum low,
    if s.point ≤ lateCut then low else min s.lateLower low,
    if s.point ≤ lateCut then high else max s.lateUpper high⟩

structure Carry.Correct (base : ℕ) (budget : ℤ) (s : Carry) : Prop where
  left : base ≤ s.point
  massWords : (s.lo:ℝ) ≤ (logDen:ℝ)*mass base s.point ∧
    (logDen:ℝ)*mass base s.point ≤ s.hi
  minimumWord : ∀ x : ℝ, base ≤ x → x ≤ s.point → (s.minimum:ℝ) ≤ (logDen:ℝ)*shifted base x
  differences : ∀ x y : ℝ, base ≤ x → x ≤ y → y ≤ s.point → (logDen:ℝ)*(D y-D x) ≤ budget
  lateEnvelope : ∀ x : ℝ, base ≤ x → lateCut ≤ x → x ≤ s.point →
    (s.lateLower:ℝ) ≤ (logDen:ℝ)*shifted base x ∧ (logDen:ℝ)*shifted base x ≤ s.lateUpper

abbrev LogAdmissible (n : ℕ) : Prop :=
  0<n ∧ n.log2≤36 ∧ 0<nestedLowerArg n ∧
    (nestedLowerArg n).log2≤36 ∧ (nestedUpperArg n).log2≤36

private theorem scaled_log_words {n : ℕ} (ok : LogAdmissible n) :
    ((logLogWords n).1:ℝ) ≤ (logDen:ℝ)*log (logFactor*log n) ∧
      (logDen:ℝ)*log (logFactor*log n) ≤ (logLogWords n).2 := by
  obtain ⟨positive,fit,subPositive,loFit,hiFit⟩ := ok
  have qp : (0:ℝ)<logDen := by exact_mod_cast (by decide : 0<logDen)
  obtain ⟨low,high⟩ := logLogWords_sound positive fit subPositive loFit hiFit
  exact ⟨by simpa only [mul_comm] using (div_le_iff₀ qp).mp low,
    by simpa only [mul_comm] using (le_div_iff₀ qp).mp high⟩

theorem Carry.start_sound {base : ℕ} {budget : ℤ} (ok : LogAdmissible base) (nonneg : 0≤budget) :
    (Carry.start base).Correct base budget := by
  refine ⟨le_rfl,by simp [Carry.start,mass],?_,?_,?_⟩
  · intro x lo hi
    have eq : x=base := le_antisymm hi lo
    rw [eq]
    simp only [Carry.start,shifted,Nat.floor_natCast,mass,sub_self,zero_sub,Int.cast_neg,Int.cast_natCast,mul_neg]
    exact neg_le_neg (scaled_log_words ok).2
  · intro x y lo order hi
    have same : x=y := le_antisymm order (hi.trans lo)
    rw [same,sub_self,mul_zero]
    exact_mod_cast nonneg
  · intro x lo _ hi
    have eq : x=base := le_antisymm hi lo
    rw [eq]
    simp only [Carry.start,shifted,Nat.floor_natCast,mass,sub_self,zero_sub,Int.cast_neg,Int.cast_natCast,mul_neg]
    exact ⟨neg_le_neg (scaled_log_words ok).2,neg_le_neg (scaled_log_words ok).1⟩

theorem Carry.advance_sound {base endpoint : ℕ} {s : Carry} {budget debit credit : ℤ}
    (large : 2 ≤ base) (ordered : s.point ≤ endpoint) (previous : s.Correct base budget)
    (fromLog : LogAdmissible s.point) (toLog : LogAdmissible endpoint)
    (massBounds : (debit:ℝ) ≤ (logDen:ℝ)*mass s.point endpoint ∧
      (logDen:ℝ)*mass s.point endpoint ≤ credit)
    (accepted : (s.advance endpoint debit credit).hi-(logLogWords s.point).1-
      (s.advance endpoint debit credit).minimum ≤ budget) :
    (s.advance endpoint debit credit).Correct base budget := by
  let t := s.advance endpoint debit credit
  have massEq : mass base endpoint=mass base s.point+mass s.point endpoint := by unfold mass; ring
  have lower : (t.lo:ℝ) ≤ (logDen:ℝ)*mass base endpoint := by
    change ((s.lo+debit:ℤ):ℝ) ≤ _
    rw [Int.cast_add,massEq,mul_add]
    exact add_le_add previous.massWords.1 massBounds.1
  have upper : (logDen:ℝ)*mass base endpoint ≤ (t.hi:ℝ) := by
    change _ ≤ ((s.hi+credit:ℤ):ℝ)
    rw [Int.cast_add,massEq,mul_add]
    exact add_le_add previous.massWords.2 massBounds.2
  have light : (1:ℝ)<base := by exact_mod_cast (show 1<base by omega)
  have left : (1:ℝ)<s.point := light.trans_le (by exact_mod_cast previous.left)
  have qnonneg : 0 ≤ (logDen:ℝ) := Nat.cast_nonneg _
  have fPositive {x : ℝ} (h : 1<x) : 0<(logFactor:ℝ)*log x :=
    mul_pos (by norm_num [logFactor]) (log_pos h)
  have logMono {x y : ℝ} (hx : 1<x) (hy : x ≤ y) : log (logFactor*log x) ≤ log (logFactor*log y) :=
    log_le_log (fPositive hx) (mul_le_mul_of_nonneg_left (log_le_log (by linarith) hy) (Nat.cast_nonneg _))
  have mixed (x : ℝ) (lo : s.point ≤ x) (hi : x ≤ endpoint) :
      (s.lo:ℝ)-(logLogWords endpoint).2 ≤ (logDen:ℝ)*shifted base x ∧
        (logDen:ℝ)*shifted base x ≤ (t.hi:ℝ)-(logLogWords s.point).1 := by
    have fl := Nat.le_floor lo
    have fr : ⌊x⌋₊ ≤ endpoint := by simpa only [Nat.floor_natCast] using Nat.floor_le_floor hi
    have lowMass : mass base s.point ≤ mass base ⌊x⌋₊ := sub_le_sub_right (cumulative_mono fl) _
    have highMass : mass base ⌊x⌋₊ ≤ mass base endpoint := sub_le_sub_right (cumulative_mono fr) _
    have lowLog := mul_le_mul_of_nonneg_left (logMono left lo) qnonneg
    have highLog := mul_le_mul_of_nonneg_left (logMono (left.trans_le lo) hi) qnonneg
    unfold shifted
    rw [mul_sub]
    exact ⟨sub_le_sub (previous.massWords.1.trans (mul_le_mul_of_nonneg_left lowMass qnonneg))
      (highLog.trans (scaled_log_words toLog).2),
      sub_le_sub ((mul_le_mul_of_nonneg_left highMass qnonneg).trans upper)
        ((scaled_log_words fromLog).1.trans lowLog)⟩
  have minimum (x : ℝ) (lo : base ≤ x) (hi : x ≤ endpoint) : (t.minimum:ℝ) ≤ (logDen:ℝ)*shifted base x := by
    by_cases before : x ≤ s.point
    · have nb : (t.minimum:ℝ) ≤ s.minimum := by
        exact_mod_cast min_le_left s.minimum (s.lo-(logLogWords endpoint).2)
      exact nb.trans (previous.minimumWord x lo before)
    · have nb : (t.minimum:ℝ) ≤ (s.lo:ℝ)-(logLogWords endpoint).2 := by
        exact_mod_cast min_le_right s.minimum (s.lo-(logLogWords endpoint).2)
      exact nb.trans (mixed x (le_of_not_ge before) hi).1
  refine ⟨previous.left.trans ordered,⟨lower,upper⟩,minimum,?_,?_⟩
  · intro x y base_x ordered_xy y_end
    by_cases past : y ≤ s.point
    · exact previous.differences x y base_x ordered_xy past
    have a := minimum x base_x (ordered_xy.trans y_end)
    have b := (mixed y (le_of_not_ge past) y_end).2
    have checked : (t.hi:ℝ)-(logLogWords s.point).1-t.minimum ≤ budget := by exact_mod_cast accepted
    rw [←shifted_difference base (light.trans_le base_x) ((light.trans_le base_x).trans_le ordered_xy),mul_sub]
    linarith only [a,b,checked]
  · intro x lo late hi
    by_cases before : s.point ≤ lateCut
    · have here : (s.point:ℝ) ≤ x := (by exact_mod_cast before : (s.point:ℝ) ≤ lateCut).trans late
      simpa only [t,Carry.advance,ite_eq_left before,Int.cast_add,Int.cast_sub,Int.cast_natCast] using mixed x here hi
    have asLower : (t.lateLower:ℝ) ≤ (s.lateLower:ℝ) ∧ (t.lateLower:ℝ) ≤ (s.lo:ℝ)-(logLogWords endpoint).2 := by
      simp only [t,Carry.advance,ite_eq_right before,Int.cast_min,Int.cast_sub,Int.cast_natCast]
      exact ⟨min_le_left ..,min_le_right ..⟩
    have asUpper : (s.lateUpper:ℝ) ≤ (t.lateUpper:ℝ) ∧
        (t.hi:ℝ)-(logLogWords s.point).1 ≤ (t.lateUpper:ℝ) := by
      simp only [t,Carry.advance,ite_eq_right before,Int.cast_max,Int.cast_sub,Int.cast_natCast,Int.cast_add]
      exact ⟨le_max_left ..,le_max_right ..⟩
    by_cases past : x ≤ s.point
    · have old := previous.lateEnvelope x lo late past
      exact ⟨asLower.1.trans old.1,old.2.trans asUpper.1⟩
    · have new := mixed x (le_of_not_ge past) hi
      exact ⟨asLower.2.trans new.1,new.2.trans asUpper.2⟩

theorem Carry.endpoint_difference {base : ℕ} {budget exit : ℤ} {s : Carry}
    (large : 2 ≤ base) (good : s.Correct base budget) (admissible : LogAdmissible s.point)
    (accepted : s.hi-(logLogWords s.point).1-s.minimum ≤ exit) {x : ℝ}
    (start : base ≤ x) (stop : x ≤ s.point) : (logDen:ℝ)*(D s.point-D x) ≤ exit := by
  have light : (1:ℝ)<base := by exact_mod_cast (show 1<base by omega)
  have x1 : 1<x := light.trans_le start
  have endpoint : (logDen:ℝ)*shifted base s.point ≤ (s.hi:ℝ)-(logLogWords s.point).1 := by
    rw [shifted,Nat.floor_natCast,mul_sub]
    exact sub_le_sub good.massWords.2 (scaled_log_words admissible).1
  have floor := good.minimumWord x start stop
  have word : (s.hi:ℝ)-(logLogWords s.point).1-s.minimum ≤ exit := by exact_mod_cast accepted
  rw [←shifted_difference base x1 (x1.trans_le stop),mul_sub]
  linarith only [endpoint,floor,word]

theorem Carry.absolute_late {base : ℕ} {budget rangeWord : ℤ} {s : Carry}
    (large : 2 ≤ base) (good : s.Correct base budget) (accepted : s.lateUpper-s.lateLower ≤ rangeWord)
    {x y : ℝ} (base_x : base ≤ x) (base_y : base ≤ y) (late_x : lateCut ≤ x) (late_y : lateCut ≤ y)
    (end_x : x ≤ s.point) (end_y : y ≤ s.point) : |D y-D x| ≤ (rangeWord:ℝ)/logDen := by
  have bs : (1:ℝ)<base := by exact_mod_cast (show 1<base by omega)
  have qp : (0:ℝ)<logDen := Nat.cast_pos.mpr (by decide)
  have ⟨lx,hx⟩ := good.lateEnvelope x base_x late_x end_x
  have ⟨ly,hy⟩ := good.lateEnvelope y base_y late_y end_y
  have room : (s.lateUpper:ℝ)-s.lateLower ≤ rangeWord := by exact_mod_cast accepted
  rw [←shifted_difference base (bs.trans_le base_x) (bs.trans_le base_y)]
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [←neg_div]
    apply (div_le_iff₀ qp).mpr
    rw [sub_mul,mul_comm (shifted base y),mul_comm (shifted base x)]
    linarith only [ly,hx,room]
  · apply (le_div_iff₀ qp).mpr
    rw [sub_mul,mul_comm (shifted base y),mul_comm (shifted base x)]
    linarith only [lx,hy,room]

#print axioms consecutive_mass
#print axioms Carry.start_sound
#print axioms Carry.advance_sound
#print axioms Carry.endpoint_difference
#print axioms Carry.absolute_late

end OppermannP2.ButheTransfer.ReciprocalBins
