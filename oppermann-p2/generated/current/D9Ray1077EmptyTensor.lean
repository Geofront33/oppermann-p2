import D9Ray1077Assembly
import EmptyMiddleTensor1230
import PrimeReciprocalSquare77

/-! Apply the empty-middle interval gates to the selected low columns.
The cap is on the physical prime itself because its ordinary word is empty. -/

namespace OppermannP2.D9Ray1077EmptyTensor

open Finset Real LegendreP2.Comparison
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open TentTailCount (reference logReference cutoff)
open ScoreSievePhysical (markedPrimes mem_markedPrimes markWeight markWeight_bounds)
open ScoreSievePhysicalAxes (ordinarySet)
open EulerScoreLaw (law)
open EmptyMiddleInterval1230 (columns col_data col_marked rowFilter row_interval physical_coeff)
open ShiftedTailTransport (tailRowsAt)
open ShiftedActualProjection (coefficientAt)
open MonotoneGateBlockFourierAudit (rectangle gatedCoeff)
open PositiveNarrowTransport (rho rho_nonneg rho_read)
open private short_read_at from ShiftedTailTransport
open private col_log_lower from EmptyMiddleTensor1230
open EmptyMiddleTensor1230 (weight uniformWeight primeCost)
open D9Ray1077Assembly (lowColumns witnessedLow markBoundary)
open D9Ray1230Assembly (Chart ChartSpec)
open TailHeight (height2 height2_log)
open ShiftedExceptional1230 (boundary)
open ScoreSievePhysicalPackets (mark columnWord)

noncomputable section

def columnsLow (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) : Finset ℕ :=
  (lowColumns n (ShiftedTailTransport.tailColsAt n boundary terminal k true)).filter
    (fun c => columnWord n c = [])

theorem columnsLow_subset (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) :
    columnsLow n terminal k ⊆ columns n terminal k := by
  intro c hc
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hc).1).1,(mem_filter.mp hc).2⟩

def pieceLow (n A B s : ℕ) (terminal : ℕ → ℤ) (k : Cell) : ℝ :=
  ∑ d∈tailRowsAt n boundary terminal k,∑ c∈columnsLow n terminal k,
    coefficientAt n s boundary terminal (d,c)*ScoreSieveOddTent.discrepancy (B-A) A (d*c)

theorem folded_eq {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (chart : Chart n) (read : ChartSpec n terminal chart) :
    ShiftedTailTransport.foldGroupOn n A B s boundary terminal (chart k s) 1
      (tailRowsAt n boundary terminal k) ((witnessedLow n terminal k).filter (fun c => columnWord n c = [])) =
        pieceLow n A B s terminal k := D9Ray1077Assembly.empty_low_physical large chart read

theorem log_floor {n : ℕ} (height : 1077 ≤ height2 n) : 746.5 ≤ logReference n := by
  have lower := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  rw [height2_log] at lower
  linarith only [lower,Real.log_two_gt_d9]

theorem long_le {n : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (active : (columnsLow n terminal k).Nonempty) : (k.1:ℝ) ≤ 0.4*height2 n := by
  obtain ⟨c,hc⟩ := active
  have data := col_data large (columnsLow_subset n terminal k hc)
  have markBound := (mem_filter.mp (mem_filter.mp hc).1).2
  rw [data.2.2.2.2.2.2] at markBound
  have base : log (((2^k.1:ℕ):ℝ)) ≤ log (c:ℝ) :=
    log_le_log (by positivity) (by exact_mod_cast (mem_Ico.mp data.2.2.1).1)
  push_cast at base
  rw [log_pow] at base
  apply le_of_mul_le_mul_of_pos_right _ (log_pos (by norm_num : (1:ℝ)<2))
  rw [mul_assoc,height2_log]
  exact base.trans markBound

theorem weight_abs {n c : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (L : 746 ≤ logReference n) (large : 3 ≤ cutoff n) (li : 0 < k.1)
    (hc : c ∈ columnsLow n terminal k) : |weight n c| ≤ uniformWeight := by
  have lp : 0 < logReference n := by linarith only [L]
  unfold weight
  rw [abs_neg,abs_of_pos (markWeight_bounds lp (col_marked large li (columnsLow_subset n terminal k hc))).1]
  have coeff := (le_div_iff₀ lp).mpr (col_log_lower large li (columnsLow_subset n terminal k hc))
  have cmp := mul_le_mul_of_nonneg_left coeff (by norm_num : (0:ℝ)≤263/125)
  change 1-(263/125:ℝ)*log (c:ℝ)/logReference n ≤ uniformWeight
  rw [mul_div_assoc]
  unfold uniformWeight
  linarith only [cmp]

theorem energy_bound {n : ℕ} {terminal : ℕ → ℤ} {k : Cell} (theta : Theta4)
    (L : 746 ≤ logReference n) (large : 3 ≤ cutoff n) (li : 0 < k.1) :
    4*((2^k.1:ℕ):ℝ)*(∑ c∈columnsLow n terminal k,1/(c:ℝ)^2) ≤ primeCost n := by
  let M : ℝ := ((2^k.1:ℕ):ℝ)
  let C := (31/250:ℝ)*logReference n
  have cp : 0 < C := by dsimp [C]; linarith only [L]
  have mp : 0 < M := by unfold M; positivity
  have lp : 0 < logReference n := by linarith only [L]
  have details (c : ℕ) (hc : c ∈ columnsLow n terminal k) :
      c.Prime ∧ M ≤ (c:ℝ) ∧ (c:ℝ) ≤ 2*M ∧ C ≤ log (c:ℝ) := by
    have prime := mem_markedPrimes.mp (col_marked large li (columnsLow_subset n terminal k hc))
    have box := mem_Ico.mp (col_data large (columnsLow_subset n terminal k hc)).2.2.1
    exact ⟨prime.1,by unfold M; exact_mod_cast box.1,
      by unfold M; exact_mod_cast box.2.le,col_log_lower large li (columnsLow_subset n terminal k hc)⟩
  have raw := PrimeReciprocalSquare77.sum_le mp (show 77≤C by unfold C; linarith only [L])
    theta (columnsLow n terminal k) details
  change 4*M*(∑ c∈columnsLow n terminal k,1/(c:ℝ)^2) ≤ _
  calc
    _ ≤ 4*M*(0.501/(M*C)) := mul_le_mul_of_nonneg_left raw (by positivity)
    _ = _ := by unfold primeCost C; field_simp [mp.ne',lp.ne']; ring

set_option maxHeartbeats 600000 in
/-- The empty-column lane is exactly the difference of two physical
monotone rectangles. There is no cyclic comparison price. -/
theorem piece_bound {n A B s t : ℕ} {terminal : ℕ → ℤ} {k : Cell} (theta : Theta4)
    (height : 746 ≤ logReference n) (large : 3 ≤ cutoff n) (li : 0 < k.1)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈law q)
    (covered : k∈OccupiedSupport.boxesAt n t 0.4444 terminal) :
    |pieceLow n A B s terminal k| ≤
      2*uniformWeight*sqrt (primeCost n)*ShiftedIdentityTensor.boxPrice (2^k.1) (2^k.2)
        (reference n) (halfRadius (B-A):ℝ) (rho n terminal k) := by
  let M := (2^k.1:ℕ)
  let N := (2^k.2:ℕ)
  let I := columnsLow n terminal k
  let J := tailRowsAt n 0.4444 terminal k
  let r := (halfRadius (B-A):ℝ)
  let X := reference n
  let a (c : ℕ) := ((weight n c/uniformWeight:ℝ):ℂ)
  let b (d : ℕ) : ℂ := (-1:ℂ)^d.primeFactors.card
  let E := ∑ c∈I,1/(c:ℝ)^2
  have wp : 0 < uniformWeight := by norm_num [uniformWeight]
  have xp : 0 < X := by unfold X; positivity
  have mp : 0 < M := by unfold M; positivity
  have np : 0 < N := by unfold N; positivity
  have r0 : 0 ≤ r := Nat.cast_nonneg _
  have lp : 0 < logReference n := by linarith only [height]
  have geom := OccupiedBoxGeometry.box_bounds_at (by linarith only [height] : 1 ≤ logReference n)
    (by norm_num : (0.4444:ℝ)≤0.467) choices covered
  have degree : log (M:ℝ)+log (N:ℝ) ≤ (11/20:ℝ)*logReference n := by
    unfold M N
    push_cast
    rw [log_pow,log_pow,←add_mul,←TailHeight.height2_log,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa only [show (11/20:ℝ)=0.55 by norm_num] using geom.2.2)
      (log_nonneg (by norm_num))
  obtain ⟨tl,tu⟩ := PrefixRectangle.actual_window_scale (fold:=1) hn ha hab hb (by decide)
  have low : (X/2)/2 ≤ (A:ℝ)/2 := by simpa only [X,mul_one,Nat.cast_ofNat] using tl
  have up : ((A:ℝ)+2*halfRadius (B-A))/2 ≤ X/2 := by
    simpa only [X,mul_one,Nat.cast_ofNat] using tu
  have center : X/2 ≤ A := (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp low
  have area := ShiftedIdentityTensor.moduli_below_center xp (by linarith only [height]) mp np degree center
  have axisC (c : ℕ) (hc : c∈I) := col_data large (columnsLow_subset n terminal k hc)
  have axisD (d : ℕ) (hd : d∈J) := short_read_at large hd
  have fits (c : ℕ) (hc : c∈I) (d : ℕ) (hd : d∈J) :
      0 < c*d ∧ Odd (c*d) ∧ c*d ≤ A := by
    obtain ⟨cc,cu⟩ := mem_Ico.mp (axisC c hc).2.2.1
    obtain ⟨dd,du⟩ := mem_Ico.mp (axisD d hd).2.1
    refine ⟨Nat.mul_pos (mp.trans_le cc) (np.trans_le dd),
      (axisC c hc).2.2.2.1.mul (axisD d hd).2.2.1,?_⟩
    exact (Nat.mul_le_mul cu.le du.le).trans (by calc
      (2*M)*(2*N) = 4*M*N := by ring
      _ ≤ A := area)
  have au (c : ℕ) (hc : c∈I) : ‖a c‖ ≤ 1 := by
    unfold a
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos wp]
    exact (div_le_one wp).mpr (weight_abs height large li hc)
  have ener := energy_bound theta height large li (terminal:=terminal)
  have all (stop : ℕ → ℕ) :
      ‖rectangle (B-A) A 1 I J a b stop‖ ≤ r*ImprovedIdentityInverse.normalizedEnergyPrice
        M N X r (rho n terminal k) E := by
    exact ImprovedIdentityInverse.rectangle_energy_price (M:=M) (N:=N) (X:=X)
      wide mp np xp I J a b stop
      (fun c hc => (axisC c hc).2.2.1)
      (fun d hd => ⟨(mem_Ico.mp (axisD d hd).2.1).1,(mem_Ico.mp (axisD d hd).2.1).2,(axisD d hd).2.2.1⟩)
      le_rfl (rho_read n terminal k).le (rho_nonneg n terminal k) au
      (by intro d _; simp [b,norm_pow]) fits low up
  choose lower upper order tests using (fun d : ℕ => row_interval (n:=n) (s:=s) (d:=d) (terminal:=terminal)
    (I:=I) lp (fun c hc => (axisC c hc).1.1))
  have acl (c : ℕ) (hc : c∈I) (d : ℕ) (hd : d∈J) :
      ((coefficientAt n s 0.4444 terminal (d,c):ℝ):ℂ) =
        (uniformWeight:ℂ)*(a c*gatedCoeff upper b c d-a c*gatedCoeff lower b c d) := by
    have coeff := physical_coeff (s:=s) (by linarith only [height] : 1 ≤ logReference n) large li choices hd (columnsLow_subset n terminal k hc)
    rw [coeff]
    unfold gatedCoeff
    by_cases top : c < upper d <;> by_cases bot : c < lower d
    · rw [ite_eq_right (fun h => bot.not_ge ((tests d c hc).mp h).1)]
      simp only [top,bot,ite_true,sub_self,Complex.ofReal_zero,mul_zero]
    · rw [ite_eq_left ((tests d c hc).mpr ⟨le_of_not_gt bot,top⟩)]
      simp only [a,b,weight,top,bot,ite_true,ite_false,Complex.ofReal_mul,Complex.ofReal_pow,
        Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_one,mul_zero,sub_zero]
      field_simp [Complex.ofReal_ne_zero.mpr wp.ne']
    · exact (top (bot.trans_le (order d))).elim
    · rw [ite_eq_right (fun h => top ((tests d c hc).mp h).2)]
      simp only [top,bot,ite_false,mul_zero,sub_self,Complex.ofReal_zero]
  have identity : (pieceLow n A B s terminal k:ℂ) =
      (uniformWeight:ℂ)*(rectangle (B-A) A 1 I J a b upper-rectangle (B-A) A 1 I J a b lower) := by
    unfold rectangle pieceLow
    push_cast
    rw [←sum_sub_distrib,sum_comm,mul_sum]
    apply sum_congr rfl
    intro c _
    rw [←sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro d _
    rw [acl c (by assumption) d (by assumption),one_mul,Nat.mul_comm c d]
    ring
  have charge : |pieceLow n A B s terminal k| ≤
      2*uniformWeight*(r*ImprovedIdentityInverse.normalizedEnergyPrice M N X r (rho n terminal k) E) := by
    rw [←Real.norm_eq_abs,←Complex.norm_real,identity,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos wp]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (all upper) (all lower)))
      wp.le).trans_eq (by ring)
  have eq := ShiftedIdentityTensor.energy_eq_box M N X r (rho n terminal k) E mp
    (by unfold E; positivity)
  change r*ImprovedIdentityInverse.normalizedEnergyPrice M N X r (rho n terminal k) E = _ at eq
  rw [eq] at charge
  have box0 := ShiftedIdentityTensor.boxPrice_nonneg M N mp np xp
    (show 0<r from Nat.cast_pos.mpr (by unfold halfRadius; omega)) (rho_nonneg n terminal k)
  exact charge.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (sqrt_le_sqrt ener) box0) (by positivity)).trans_eq (by ring))

#print axioms folded_eq
#print axioms long_le
#print axioms piece_bound

end
end OppermannP2.D9Ray1077EmptyTensor
