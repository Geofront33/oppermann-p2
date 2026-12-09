import CompactDiagonalScalar
import OccupiedSmoothEnergy
import Batteries.Tactic.OpenPrivate

/-! Relate the real occupied areas to the fixed anchor parameters. -/

namespace OppermannP2.CompactDiagonalOccupied

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open TailHeight (height2 height2_log)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSievePhysicalPackets (mark)
open ScoreSievePhysical (mem_markedPrimes)
open ShiftedTailTransport (tailColsAt witnessedTailColsAt)
open ActualMarkedIdentityBox (guardedEnergy)
open CompactDiagonalScalar
open private long_read_at from ShiftedTailTransport
open private quotient_squarefree mark_dvd from OccupiedNarrowBandEnergy
open scoped Classical

noncomputable section

theorem height_floor {n : ℕ} (height : 1230 ≤ height2 n) :
    (1230*0.6931471803:ℝ) ≤ logReference n := by
  have s := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
  rw [height2_log] at s
  exact (mul_le_mul_of_nonneg_left log_two_gt_d9.le (by norm_num)).trans s

theorem smooth_geometry {n : ℕ} {k : Cell} {i : ℕ}
    (height : 1230 ≤ height2 n)
    (area : ((k.1:ℝ)+k.2) ≤ (areaEnd i:ℝ)*height2 n)
    (long : (leftLong:ℝ)*height2 n ≤ (k.1:ℝ)) :
    let L := logReference n
    let t := (smoothEnd i:ℝ)
    let T := exp (t*L)
    (2:ℝ)^54 ≤ T ∧ 100 ≤ (31/250:ℝ)*L ∧
      min ((31/250:ℝ)*L) (1.000456*((k.1:ℝ)+k.2+2)*log 2-0.4444*L) ≤ log T ∧
      (plainIndex i:ℝ)/32*log T ≤ log ((2^k.1:ℕ):ℝ) := by
  intro L t T
  have Llo := height_floor height
  have Lp : 0 < L := by change 0 < logReference n; linarith only [Llo]
  have hp : 0 ≤ height2 n := by linarith only [height]
  have l2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have exactLog : height2 n*log 2=L := height2_log n
  have t₀ : (0.044:ℝ) ≤ t := by
    have ht : (0.044:ℚ) ≤ smoothEnd i := le_max_left _ _
    have c := (Rat.cast_le (K:=ℝ)).mpr ht
    norm_num at c ⊢
    exact c
  have tP : 0 < t := (by norm_num : 0<(0.044:ℝ)).trans_le t₀
  have Tlog : log T=t*L := log_exp _
  have big : (2:ℝ)^54 ≤ T := by
    have hlog : (54:ℝ)*log 2 ≤ t*L := by
      have h := mul_le_mul_of_nonneg_right height l2.le
      rw [exactLog] at h
      have tbound := mul_le_mul_of_nonneg_right t₀ Lp.le
      linarith only [h,tbound,l2]
    apply (log_le_log_iff (by positivity) (exp_pos _)).mp
    rw [log_pow,Tlog]
    norm_num
    exact hlog
  have cut : (100:ℝ) ≤ (31/250:ℝ)*L := by change (100:ℝ) ≤ (31/250:ℝ)*logReference n; linarith only [Llo]
  have cap : min ((31/250:ℝ)*L) (1.000456*((k.1:ℝ)+k.2+2)*log 2-0.4444*L) ≤ log T := by
    have scaled := mul_le_mul_of_nonneg_right area l2.le
    rw [mul_assoc,exactLog] at scaled
    have two : 2*log (2:ℝ) ≤ 2/1230*L := by
      have h := mul_le_mul_of_nonneg_right height l2.le
      rw [exactLog] at h
      linarith only [h]
    have each : 1.000456*((k.1:ℝ)+k.2+2)*log 2-0.4444*L ≤
        (1.000456*((areaEnd i:ℝ)+2/1230)-0.4444)*L := by
      linarith only [scaled,two]
    rw [Tlog]
    refine (min_le_min le_rfl each).trans ?_
    rw [←min_mul_of_nonneg _ _ Lp.le]
    apply mul_le_mul_of_nonneg_right _ Lp.le
    unfold t smoothEnd
    push_cast
    norm_num
  have mesh : (plainIndex i:ℝ)/32*log T ≤ log ((2^k.1:ℕ):ℝ) := by
    have posRat : (0:ℚ) < smoothEnd i :=
      (Rat.cast_lt (K:=ℝ)).mp (by simpa only [Rat.cast_zero] using tP)
    have loRat : (0:ℚ) ≤ leftLong := by norm_num [leftLong]
    have rate := Nat.floor_le (div_nonneg (mul_nonneg (by norm_num : (0:ℚ)≤32) loRat) posRat.le)
    have rateR : (plainIndex i:ℝ) ≤ 32*(leftLong:ℝ)/t := by
      have c := (Rat.cast_le (K:=ℝ)).mpr rate
      push_cast at c
      exact c
    have mesh := (le_div_iff₀ tP).mp rateR
    have mesh' : (plainIndex i:ℝ)/32*t ≤ (leftLong:ℝ) := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (by norm_num : (0:ℝ)<32)).mpr (by simpa only [mul_comm (32:ℝ)] using mesh)
    rw [Tlog,←mul_assoc]
    have logM : log ((2^k.1:ℕ):ℝ) = (k.1:ℝ)*log 2 := by push_cast; rw [log_pow]
    rw [logM]
    have m := mul_le_mul_of_nonneg_right long l2.le
    rw [mul_assoc,exactLog] at m
    exact (mul_le_mul_of_nonneg_right mesh' Lp.le).trans m
  exact ⟨big,cut,cap,mesh⟩

theorem anchored_unmarked {n : ℕ} {terminal : ℕ → ℤ} {k : Cell} {A : Finset ℕ} {i : ℕ}
    (height : 1230 ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (sub : A ⊆ witnessedTailColsAt n 0.4444 terminal k false) (mode : ∀ m ∈ A,mark n m=1)
    (area : ((k.1:ℝ)+k.2) ≤ (areaEnd i:ℝ)*height2 n)
    (long : (leftLong:ℝ)*height2 n ≤ (k.1:ℝ)) :
    4*((2^k.1:ℕ):ℝ)*guardedEnergy n 0.4444 A ≤ (0.896:ℝ)^2*(plainEval i:ℝ) := by
  have hL : 1 ≤ logReference n := by linarith only [height_floor height]
  obtain ⟨ht, _, bounds, mesh⟩ := smooth_geometry height area long
  rw [←plain_eval]
  exact OccupiedSmoothEnergy.unmarked hL (by norm_num) large choices sub mode ht bounds mesh

#print axioms smooth_geometry
#print axioms anchored_unmarked

theorem anchored_marked_mesh {n : ℕ} {terminal : ℕ → ℤ} {k : Cell} {A : Finset ℕ} {i : ℕ}
    (height : 1230 ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (sub : A ⊆ witnessedTailColsAt n 0.4444 terminal k false) (mode : ∀ m ∈ A,mark n m≠1)
    (area : ((k.1:ℝ)+k.2) ≤ (areaEnd i:ℝ)*height2 n)
    (long : (leftLong:ℝ)*height2 n ≤ (k.1:ℝ)) (topLong : (k.1:ℝ) ≤ 0.4444*height2 n) :
    let L := logReference n
    let M := ((2^k.1:ℕ):ℝ)
    let step := (quotientStep:ℝ)*L
    4*M*guardedEnergy n 0.4444 A ≤
      ∑ j ∈ range 12,OccupiedSmoothEnergy.intervalCost L (log M) ((smoothEnd i:ℝ)*L)
        (j*step) ((j+1)*step) := by
  intro L M step
  have hL : 1 ≤ logReference n := by linarith only [height_floor height]
  have lp : 0 < L := by change 0 < logReference n; linarith only [height_floor height]
  obtain ⟨ht, cut, bounds, _⟩ := smooth_geometry height area long
  let u := 12*step
  have sp : 0 < step := mul_pos (by norm_num [quotientStep]) lp
  have up : 0 < u := mul_pos (by norm_num) sp
  have logM : log M = (k.1:ℝ)*log 2 := by unfold M; push_cast; rw [log_pow]
  have col : log M ≤ 0.4444*L := by
    rw [logM]
    have h := mul_le_mul_of_nonneg_right topLong (log_nonneg (by norm_num : (1:ℝ)≤2))
    rw [mul_assoc,height2_log] at h
    exact h
  have gap : log (2:ℝ) ≤ L/1230 := by
    have h := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
    rw [height2_log] at h
    linarith only [h]
  have top (m : ℕ) (hm : m ∈ A) : log ((m/mark n m:ℕ):ℝ) ≤ u := by
    have data := long_read_at large (mem_inter.mp (sub hm)).1
    have mp : 0 < (m:ℝ) := by exact_mod_cast data.1.1
    have cap : (m:ℝ) ≤ 2*M := by
      unfold M
      exact_mod_cast (mem_Ico.mp data.2.2.1).2.le
    have lm := log_le_log mp cap
    rw [log_mul (by norm_num) (by dsimp [M]; positivity)] at lm
    have markM := (mem_insert.mp data.2.1).resolve_left (mode m hm)
    obtain ⟨prime,lower,_⟩ := mem_markedPrimes.mp markM
    have lo := log_le_log (exp_pos _) lower
    rw [log_exp] at lo
    have lmark : 0.124*L ≤ log (mark n m:ℝ) := by
      dsimp [L,logReference]
      norm_num [ScoreSieveMarked.ordinaryHeight] at lo ⊢
      exact lo
    have quotient : 0 < ((m/mark n m:ℕ):ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (quotient_squarefree n m data.1.2).ne_zero
    have mul : (mark n m:ℝ)*((m/mark n m:ℕ):ℝ)=m := by exact_mod_cast Nat.mul_div_cancel' (mark_dvd n m data.1.2)
    have logs : log (mark n m:ℝ)+log ((m/mark n m:ℕ):ℝ)=log (m:ℝ) := by
      rw [←log_mul (Nat.cast_ne_zero.mpr prime.ne_zero) quotient.ne',mul]
    have expr : u = (0.4444+1/1230-0.124)*L := by
      unfold u step quotientStep
      push_cast
      ring
    rw [expr]
    linarith only [lm,lmark,col,gap,logs]
  have main := OccupiedSmoothEnergy.marked_mesh hL (by norm_num) large choices sub mode ht cut bounds
    (by decide : 0 < (12:ℕ)) up top
  change 4*M*guardedEnergy n 0.4444 A ≤
    ∑ j ∈ range 12,OccupiedSmoothEnergy.intervalCost L (log M)
      (log (exp ((smoothEnd i:ℝ)*L))) (j*(u/(12:ℝ))) ((j+1)*(u/(12:ℝ))) at main
  have e : u/(12:ℝ)=step := by unfold u; ring
  simpa only [e,log_exp] using main

#print axioms anchored_marked_mesh

/-- The ordinary quotient width grows with log X, but its normalized
marked energy is bounded at the anchor by the reciprocal-height term. -/
theorem anchored_marked {n : ℕ} {terminal : ℕ → ℤ} {k : Cell} {A : Finset ℕ} {i : ℕ}
    (height : 1230 ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (sub : A ⊆ witnessedTailColsAt n 0.4444 terminal k false) (mode : ∀ m ∈ A,mark n m≠1)
    (area : ((k.1:ℝ)+k.2) ≤ (areaEnd i:ℝ)*height2 n)
    (long : (leftLong:ℝ)*height2 n ≤ (k.1:ℝ)) (topLong : (k.1:ℝ) ≤ 0.4444*height2 n) :
    4*((2^k.1:ℕ):ℝ)*guardedEnergy n 0.4444 A ≤ (markedEval i:ℝ) := by
  refine (anchored_marked_mesh height large choices sub mode area long topLong).trans ?_
  let L := logReference n
  let M := ((2^k.1:ℕ):ℝ)
  let step := (quotientStep:ℝ)
  let L₀ : ℝ := 1230*0.6931471803
  let L₁ : ℝ := 1230*0.6931471808
  let t := (smoothEnd i:ℝ)
  have Llo : L₀ ≤ L := height_floor height
  have p₀ : 0 < L₀ := by norm_num [L₀]
  have lp : 0 < L := p₀.trans_le Llo
  have t₀ : (0.044:ℝ) ≤ t := by
    have ht : (0.044:ℚ) ≤ smoothEnd i := le_max_left _ _
    have c := (Rat.cast_le (K:=ℝ)).mpr ht
    norm_num at c ⊢
    exact c
  have tp : 0 < t := (by norm_num : (0:ℝ)<0.044).trans_le t₀
  have sp : 0 < step := by norm_num [step,quotientStep]
  have logM : log M = (k.1:ℝ)*log 2 := by unfold M; push_cast; rw [log_pow]
  have long_low : (leftLong:ℝ)*L ≤ log M := by
    rw [logM]
    have h := mul_le_mul_of_nonneg_right long (log_nonneg (by norm_num : (1:ℝ)≤2))
    rw [mul_assoc,height2_log] at h
    exact h
  have long_high : log M ≤ 0.4444*L := by
    rw [logM]
    have h := mul_le_mul_of_nonneg_right topLong (log_nonneg (by norm_num : (1:ℝ)≤2))
    rw [mul_assoc,height2_log] at h
    exact h
  unfold markedEval
  push_cast
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  let a := (j:ℝ)*step
  let b := ((j:ℝ)+1)*step
  let floorMark := (markFloor j:ℝ)
  let c := max (0.124:ℝ) (log M/L-b)
  have lpCast : (31/250:ℝ)=0.124 := by norm_num
  have aScale : (j:ℝ)*(step*L)=a*L := by unfold a; ring
  have bScale : ((j:ℝ)+1)*(step*L)=b*L := by unfold b; ring
  have diff : b-a=step := by unfold a b; ring
  have b0 : 0 ≤ b := by unfold b; positivity
  have cap : c ≤ 0.4444 := by
    apply max_le (by norm_num)
    have xx := (div_le_iff₀ lp).mpr long_high
    linarith only [xx,b0]
  have max_floor : floorMark=max (0.124:ℝ) ((leftLong:ℝ)-b) := by
    unfold floorMark markFloor b step
    push_cast
    rw [mul_comm (quotientStep:ℝ)]
  have floor0 : 0 < floorMark := by rw [max_floor]; exact (by norm_num : (0:ℝ)<0.124).trans_le (le_max_left ..)
  have compare : floorMark ≤ c := by
    rw [max_floor]
    exact max_le_max le_rfl (sub_le_sub_right ((le_div_iff₀ lp).mpr long_low) _)
  have c0 := floor0.trans_le compare
  have markc : max ((31/250:ℝ)*L) (log M-b*L) = c*L := by
    rw [lpCast, show log M-b*L=(log M/L-b)*L by field_simp,←max_mul_of_nonneg _ _ lp.le]
  have linear : (263/125:ℝ)*(c*L)/L=(263/125:ℝ)*c := by field_simp
  have fidx : ⌊32*(a*L)/(t*L)⌋₊=quotientIndex i j := by
    have ratio : 32*(a*L)/(t*L) = ((32*quotientStep*(j:ℚ)/smoothEnd i:ℚ):ℝ) := by
      unfold a step t
      push_cast
      field_simp [lp.ne',tp.ne']
    rw [ratio,←Int.floor_toNat,Rat.floor_cast,Int.floor_toNat]
    rfl
  have mono_weight : (1-(263/125:ℝ)*c)^2/c ≤ (1-(263/125:ℝ)*floorMark)^2/floorMark := by
    have a : 0 ≤ 1-(263/125:ℝ)*c := by linarith only [cap]
    have b : 1-(263/125:ℝ)*c ≤ 1-(263/125:ℝ)*floorMark := by linarith only [compare]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ a b 2) c0.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) floor0 compare)
  have grow : (1+(b*L-a*L)/2)/L ≤ (1+step*L₁/2)/L₀ := by
    have eq : (1+(b*L-a*L)/2)/L=1/L+step/2 := by
      rw [←sub_mul,diff]
      field_simp [lp.ne']
    have eq₀ : (1+step*L₀/2)/L₀=1/L₀+step/2 := by field_simp [p₀.ne']
    have L₀₁ : L₀ ≤ L₁ := by norm_num [L₀,L₁]
    calc
      _ = 1/L+step/2 := eq
      _ ≤ 1/L₀+step/2 := add_le_add_left (div_le_div_of_nonneg_left zero_le_one p₀ Llo) _
      _ = (1+step*L₀/2)/L₀ := eq₀.symm
      _ ≤ _ := div_le_div_of_nonneg_right (add_le_add_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left L₀₁ sp.le) (by norm_num : (0:ℝ)≤2))
        (1:ℝ)) p₀.le
  have hF : 0 ≤ SmoothProfileTable.harmonicProfile (quotientIndex i j) := by
    rw [harmonic_eval]
    positivity
  rw [show log ((2:ℝ)^k.1)=log M by unfold M; push_cast; rfl]
  change OccupiedSmoothEnergy.intervalCost L (log M) (t*L) (j*(step*L)) ((j+1)*(step*L)) ≤ _
  rw [aScale,bScale]
  unfold OccupiedSmoothEnergy.intervalCost
  rw [markc]
  dsimp only
  rw [linear,fidx]
  trans 2.004*((1-(263/125:ℝ)*c)^2/c)*SmoothProfileTable.harmonicProfile (quotientIndex i j)*
    ((1+(b*L-a*L)/2)/L)
  · exact le_of_eq (by field_simp [lp.ne',c0.ne'])
  trans 2.004*((1-(263/125:ℝ)*floorMark)^2/floorMark)*
    SmoothProfileTable.harmonicProfile (quotientIndex i j)*((1+step*L₁/2)/L₀)
  · have nn : 0 ≤ (1+(b*L-a*L)/2)/L := by rw [←sub_mul,diff]; positivity
    gcongr
  rw [harmonic_eval]
  push_cast
  unfold floorMark step L₀ L₁
  exact le_of_eq (by ring)

#print axioms anchored_marked

end
end OppermannP2.CompactDiagonalOccupied
