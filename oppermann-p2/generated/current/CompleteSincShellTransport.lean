import CompleteSincShellRay
import ActualMarkedIdentityBox
import CompleteSincMoments

/-! Transfer the uniform shell budget to the actual guarded groups of an
identity-fold box. The four truncation tails are paid before the sum of
the square roots of the guarded column energies is used. -/

namespace OppermannP2.CompleteSincShellTransport

open Finset Real
open LegendreP2.FullScore (Cell)
open TentTailCount (reference logReference cutoff)
open TailHeight (height2 height2_log)
open PrefixCrossedMomentsAudit (dyad)
open ShiftedTailTransport (guardedColumnAt label tailColsAt)
open ScoreSievePhysicalAxes (markCoefficient)
open HeadTailDisjointAudit (modeWeight)
open HeadTailPhysicalCuts (columnMode)
open ScoreSievePhysical (mem_markedPrimes markWeight_bounds)
open ActualMarkedIdentityBox (guardedEnergy)
open HeadTailBoxKernel (tailFee)
open ScoreSieveWordMasks (comparisonCost)
open private long_read_at positiveWeight from ShiftedTailTransport
open private dyad_add dyad_order dyad_pos dyad_inv dyad_rpow cast_axis G_pos
  from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private axis_scaling from ImprovedInverseMoments

noncomputable section

theorem short_harmonic_half (S : Finset ℕ) {P : ℕ} (pp : 0 < P)
    (short : ∀ d ∈ S, 2*P ≤ d ∧ d < 4*P ∧ Odd d) :
    (∑ d ∈ S, 1/(d:ℝ)) ≤ 1/2 := by
  let index := fun d : ℕ => d/2
  have fit : S.image index ⊆ Ico P (2*P) := by
    intro j hj
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
    obtain ⟨lo,hi,_⟩ := short d hd
    exact mem_Ico.mpr ⟨by dsimp [index]; omega,by dsimp [index]; omega⟩
  have inj : Set.InjOn index S := by
    intro d hd e he same
    obtain ⟨a,ha⟩ := (short d hd).2.2
    obtain ⟨b,hb⟩ := (short e he).2.2
    dsimp [index] at same
    omega
  have cards := card_le_card fit
  rw [card_image_of_injOn inj,Nat.card_Ico] at cards
  have cap : (S.card:ℝ) ≤ (P:ℝ) := by exact_mod_cast (show S.card ≤ P by omega)
  apply CompleteSincMoments.short_harmonic_le S (show 0 < 2*P by omega) (fun d hd => (short d hd).1)
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using cap.trans_eq (by ring)

theorem guarded_norm_mode {n c : ℕ} {b : ℝ} {k : Cell} {terminal : ℕ → ℤ}
    {includeEmpty : Bool} (height : 0 < logReference n) (large : 3 ≤ cutoff n)
    (mem : c ∈ tailColsAt n b terminal k includeEmpty) :
    ‖guardedColumnAt n b c‖ ≤ modeWeight (label n c).1 := by
  apply (ShiftedTailTransport.guardedColumn_norm_le n b c).trans
  rcases mem_insert.mp (long_read_at large mem).2.1 with one|marked
  · norm_num [label,columnMode,ScoreSievePhysicalAxes.markChecked,modeWeight,markCoefficient,one]
  · have nonunit := (mem_markedPrimes.mp marked).1.ne_one
    obtain ⟨pos,hi⟩ := markWeight_bounds height marked
    have mode : (label n c).1 = true := by
      simp [label,columnMode,ScoreSievePhysicalAxes.markChecked,nonunit]
    rw [mode,modeWeight,markCoefficient,ite_eq_right nonunit,abs_neg]
    exact (abs_of_pos pos).trans_le hi

def groupedEnergy (n : ℕ) (b : ℝ) (cols : Finset ℕ) (g : Bool×Bool) : ℝ :=
  guardedEnergy n b (cols.filter fun c => label n c = g)

private theorem energy_mode_le {n : ℕ} {b : ℝ} {k : Cell} {terminal : ℕ → ℤ}
    {includeEmpty : Bool} (height : 0 < logReference n) (large : 3 ≤ cutoff n)
    (cols : Finset ℕ) (covered : cols ⊆ tailColsAt n b terminal k includeEmpty)
    (mode : Bool) (read : ∀ m ∈ cols, (label n m).1 = mode) :
    guardedEnergy n b cols ≤ (modeWeight mode)^2*(∑ m ∈ cols,1/(m:ℝ)^2) := by
  unfold guardedEnergy
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  have z := guarded_norm_mode height large (covered hm)
  rw [read m hm] at z
  rw [norm_div,Complex.norm_natCast]
  exact (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right z (Nat.cast_nonneg _)) 2).trans_eq (by ring)

private theorem long_reciprocal_mass {n : ℕ} {b : ℝ} {k : Cell} {terminal : ℕ → ℤ}
    {includeEmpty : Bool} (large : 3 ≤ cutoff n)
    (li : 0 < k.1) (cols : Finset ℕ) (covered : cols ⊆ tailColsAt n b terminal k includeEmpty) :
    ∑ m ∈ cols,1/(m:ℝ)^2 ≤ 1/(4*((2^k.1:ℕ):ℝ)) := by
  let M : ℕ := 2^k.1
  have mp : 0 < M := by unfold M; positivity
  have eve : Even M := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero li.ne'
    exact ⟨2^j,by unfold M; rw [hj,pow_succ]; ring⟩
  exact ScoreSieveOddReciprocalMomentExperiment.odd_square_reciprocal_sum cols mp eve
    (fun m hm => by
      have z := long_read_at large (covered hm)
      exact ⟨(mem_Ico.mp z.2.2.1).1,(mem_Ico.mp z.2.2.1).2,z.2.2.2.1⟩)

/-- In a physical dyadic long box, the reciprocal energy of arbitrary
retained columns obeys the same four-group bound. -/
theorem guarded_groups_norm {n : ℕ} {b : ℝ} {k : Cell} {terminal : ℕ → ℤ}
    {includeEmpty : Bool} (height : 0 < logReference n) (large : 3 ≤ cutoff n)
    (li : 0 < k.1) (cols : Finset ℕ) (covered : cols ⊆ tailColsAt n b terminal k includeEmpty) :
    (∑ g : Bool×Bool, sqrt (4*((2^k.1:ℕ):ℝ)*groupedEnergy n b cols g)) ≤ 1.644 := by
  let M : ℕ := 2^k.1
  let I (g : Bool×Bool) := cols.filter fun c => label n c = g
  let E (g : Bool×Bool) := ∑ m ∈ I g,1/(m:ℝ)^2
  have mass := long_reciprocal_mass large li cols covered
  have scaled : 4*(M:ℝ)*(∑ m ∈ cols,1/(m:ℝ)^2) ≤ 1 := by
    have a := mul_le_mul_of_nonneg_left mass (by positivity : 0 ≤ 4*(M:ℝ))
    rwa [mul_one_div_cancel (by positivity : 4*(M:ℝ) ≠ 0)] at a
  have norm := HeadTailDisjointAudit.grouped_reciprocal_norm cols I (label n) (scale:=4*(M:ℝ))
    (by positivity) (fun g m hm => mem_filter.mp hm)
  have perGroup (g : Bool×Bool) : groupedEnergy n b cols g ≤ (modeWeight g.1)^2*E g := by
    exact energy_mode_le height large (I g) (fun _ hm => covered (mem_filter.mp hm).1) g.1
      (fun _ hm => congrArg Prod.fst (mem_filter.mp hm).2)
  calc
    _ ≤ ∑ g : Bool×Bool, modeWeight g.1*sqrt (4*(M:ℝ)*E g) := by
      apply sum_le_sum
      intro g _
      have step := sqrt_le_sqrt (mul_le_mul_of_nonneg_left (perGroup g) (by positivity : 0 ≤ 4*(M:ℝ)))
      change _ ≤ _ at step
      refine step.trans_eq ?_
      rw [show 4*(M:ℝ)*((modeWeight g.1)^2*E g) = (modeWeight g.1)^2*(4*(M:ℝ)*E g) by ring,
        sqrt_mul (sq_nonneg _),sqrt_sq (positiveWeight g.1).le]
    _ ≤ 1.644*sqrt (4*(M:ℝ)*(∑ m ∈ cols,1/(m:ℝ)^2)) := norm
    _ ≤ _ := by
      simpa only [sqrt_one,mul_one] using
        mul_le_mul_of_nonneg_left (sqrt_le_sqrt scaled) (by norm_num : (0:ℝ)≤1.644)

theorem guarded_eta_half {n : ℕ} {b : ℝ} {k : Cell} {terminal : ℕ → ℤ}
    {includeEmpty : Bool} (height : 0 < logReference n) (large : 3 ≤ cutoff n)
    (li : 0 < k.1) (cols : Finset ℕ) (covered : cols ⊆ tailColsAt n b terminal k includeEmpty) :
    (∑ g : Bool×Bool, sqrt (((2^k.1:ℕ):ℝ)*groupedEnergy n b cols g)) ≤ 0.822 := by
  have pull (g : Bool×Bool) :
      sqrt (4*((2^k.1:ℕ):ℝ)*groupedEnergy n b cols g) =
        2*sqrt (((2^k.1:ℕ):ℝ)*groupedEnergy n b cols g) := by
    rw [mul_assoc,sqrt_mul (by norm_num)]
    norm_num
  have cap := guarded_groups_norm height large li cols covered
  simp_rw [pull,←mul_sum] at cap
  linarith only [cap]

/-- The two-mode norm retains the full guarded reciprocal energy within
each mode and pays the two parity labels by one Cauchy inequality. -/
theorem guarded_two_mode_norm {n : ℕ} {b : ℝ} {k : Cell} {terminal : ℕ → ℤ}
    {includeEmpty : Bool} (height : 0 < logReference n) (large : 3 ≤ cutoff n)
    (li : 0 < k.1) (cols : Finset ℕ) (covered : cols ⊆ tailColsAt n b terminal k includeEmpty) :
    (∑ mode : Bool, sqrt (2*((2^k.1:ℕ):ℝ)*
      guardedEnergy n b (cols.filter fun c => (label n c).1 = mode))) ≤ 0.822 := by
  let M : ℕ := 2^k.1
  let I (mode : Bool) := cols.filter fun c => (label n c).1 = mode
  let E (mode : Bool) := ∑ m ∈ I mode,1/(m:ℝ)^2
  have mass := long_reciprocal_mass large li cols covered
  have scaled : 2*(M:ℝ)*(∑ m ∈ cols,1/(m:ℝ)^2) ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left mass (by positivity : 0 ≤ 2*(M:ℝ))).trans_eq ?_
    unfold M
    field_simp
    norm_num
  have norm := HeadTailDisjointAudit.labelled_quadratic_norm
    (univ : Finset Bool) cols I (fun c => (label n c).1) (fun m => 1/(m:ℝ)^2) modeWeight
    (scale:=2*(M:ℝ)) (by positivity) (fun _ _ => by positivity) (fun _ _ _ hm => mem_filter.mp hm)
  have weights : (∑ mode : Bool, modeWeight mode^2) = (0.896:ℝ)^2+0.74^2 := by
    simp [modeWeight,add_comm]
  calc
    _ ≤ ∑ mode : Bool, modeWeight mode*sqrt (2*(M:ℝ)*E mode) := by
      apply sum_le_sum
      intro mode _
      have step := energy_mode_le height large (I mode) (fun _ hm => covered (mem_filter.mp hm).1)
        mode (fun _ hm => (mem_filter.mp hm).2)
      refine (sqrt_le_sqrt (mul_le_mul_of_nonneg_left step (by positivity : 0 ≤ 2*(M:ℝ)))).trans_eq ?_
      rw [show 2*(M:ℝ)*((modeWeight mode)^2*E mode) = (modeWeight mode)^2*(2*(M:ℝ)*E mode) by ring,
        sqrt_mul (sq_nonneg _),sqrt_sq (positiveWeight mode).le]
    _ ≤ sqrt ((0.896:ℝ)^2+0.74^2)*sqrt (2*(M:ℝ)*(∑ m ∈ cols,1/(m:ℝ)^2)) := by
      rw [weights] at norm
      exact norm
    _ ≤ sqrt ((0.896:ℝ)^2+0.74^2)*sqrt (1/2) :=
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt scaled) (sqrt_nonneg _)
    _ ≤ _ := by
      rw [←sqrt_mul (by positivity)]
      exact (sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩

#print axioms short_harmonic_half
#print axioms guarded_eta_half
#print axioms guarded_two_mode_norm

end
end OppermannP2.CompleteSincShellTransport
