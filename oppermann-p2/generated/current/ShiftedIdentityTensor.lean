import OccupiedBoxGeometry
import WeightedOddTent
import OppermannP2.Analytic.HeadTail.HeadTailBoxKernelAudit

/-! The improved identity price for the physical discrepancy tensor.
Only the box's dimensions, odd support, density and reciprocal energy
enter the estimate. The comparison masks act on this tensor afterwards. -/
namespace OppermannP2.ShiftedIdentityTensor

open Finset Real LegendreP2.Comparison TentTailCount
open LegendreP2.FullScore (Cell)
open ScoreSieveFrequencyBoxExperiment (diagonal positive)
open ScoreSievePhysicalAxes (ordinarySet)
open EulerScoreLaw (law)
open ScoreSieveCoprime (dividedAxis)
open HeadTailBoxKernel (divided_axis_identity)

noncomputable section

def diagonalPrice (M N : ℕ) (r : ℝ) : ℝ :=
  let Q := (M:ℝ)*N/r
  (6.27/4)*diagonal M N (1/(4*M))*Q^(1/2:ℝ)*min 1 (((11/5:ℝ)*Q)^(3/2:ℝ))

def positivePrice (M N : ℕ) (X r rho : ℝ) : ℝ :=
  (24.6/2)*positive M N (X/2) (1/(4*M)) rho*((M:ℝ)*N/r)^(5/4:ℝ)

def boxPrice (M N : ℕ) (X r rho : ℝ) : ℝ :=
  r*(diagonalPrice M N r+positivePrice M N X r rho+
    ImprovedIdentityInverse.normalizedPrice M N X r rho)

def energyPrice (M N : ℕ) (X r rho E : ℝ) : ℝ :=
  r*ImprovedIdentityInverse.normalizedEnergyPrice M N X r rho E

def weightedEnergyPrice (P N : ℕ) (X r rho E : ℝ) : ℝ :=
  let M := 2*P
  let Q := (M:ℝ)*N/r
  r/2*(6.27*WeightedOddBlock.diagonalBase P N E*WeightedOddTent.cutoffRoot N (1+5*Q)*
      Q^(1/2:ℝ)*min 1 (((11/5:ℝ)*Q)^(3/2:ℝ)) +
    6.27*sqrt 2*ImprovedFrequencyBlockPowers.inverseBase M N (X/2) E rho*Q^(1/2:ℝ) +
    15.2*ImprovedFrequencyBlockPowers.threeQuartersPrice M N (X/2) E rho*Q^(3/4:ℝ) +
    24.6*positive M N (X/2) E rho*Q^(5/4:ℝ))

theorem energy_eq_box (M N : ℕ) (X r rho E : ℝ) (mp : 0 < M) (E0 : 0 ≤ E) :
    energyPrice M N X r rho E = sqrt (4*M*E)*boxPrice M N X r rho := by
  have cast0 : 0 < (M:ℝ) := Nat.cast_pos.mpr mp
  have scale : ((4:ℝ)*M*E)*(1/(4*M)) = E := by
    field_simp [cast0.ne']
  have core := ImprovedIdentityInverse.normalized_energy_scale M N X r rho (1/(4*M))
    (c:=4*M*E) (by positivity)
  rw [scale] at core
  unfold energyPrice
  rw [core]
  unfold boxPrice diagonalPrice positivePrice ImprovedIdentityInverse.normalizedEnergyPrice
    ImprovedIdentityInverse.normalizedPrice
  ring

theorem boxPrice_nonneg (M N : ℕ) {X r rho : ℝ}
    (mp : 0 < M) (np : 0 < N) (xp : 0 < X) (rp : 0 < r) (rho0 : 0 ≤ rho) :
    0 ≤ boxPrice M N X r rho := by
  unfold boxPrice diagonalPrice positivePrice diagonal positive
  rw [ImprovedIdentityInverse.normalized_price_eq M N mp np xp rp]
  positivity

/-- For every reference height from eight, the occupied-area cutoff
puts each physical modulus before the left endpoint of the window. -/
theorem moduli_below_center {X : ℝ} {M N A : ℕ} (xp : 0 < X)
    (height : 8 ≤ log X) (mp : 0 < M) (np : 0 < N)
    (area : log (M:ℝ)+log (N:ℝ) ≤ (11/20:ℝ)*log X) (center : X/2 ≤ A) : 4*M*N ≤ A := by
  have mr : (0:ℝ) < M := Nat.cast_pos.mpr mp
  have nr : (0:ℝ) < N := Nat.cast_pos.mpr np
  have four : log (4:ℝ) = 2*log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    norm_num
  have cap : (4:ℝ)*M*N ≤ X/2 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity : (4:ℝ)*M ≠ 0) nr.ne',log_mul (by norm_num : (4:ℝ) ≠ 0) mr.ne',
      log_div xp.ne' (by norm_num : (2:ℝ) ≠ 0),four]
    linarith only [Real.log_two_lt_d9,area,height]
  exact_mod_cast cap.trans center

/-- Place a Fourier rectangle onto the physical discrepancy tensor before
charging the comparison masks. -/
private theorem tensor_from_rectangle {n A B M N : ℕ} {price : ℝ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (height : 8 ≤ logReference n) (mp : 0 < M) (np : 0 < N)
    (I J : Finset ℕ) (longBox : I ⊆ Ico M (2*M)) (shortBox : J ⊆ Ico N (2*N))
    (longOdd : ∀ m ∈ I, Odd m) (shortOdd : ∀ d ∈ J, Odd d)
    (degree : log (M:ℝ)+log (N:ℝ) ≤ (11/20:ℝ)*logReference n)
    (estimate : ∀ (a b : ℕ → ℂ) (stop : ℕ → ℕ),
      (∀ m ∈ I, ‖a m‖ ≤ 1) → (∀ d ∈ J, ‖b d‖ ≤ 1) →
      (∀ m ∈ I, ∀ d ∈ J, 0 < m*d ∧ Odd (m*d) ∧ m*d ≤ A) →
      (reference n/2)/2 ≤ (A:ℝ)/2 → ((A:ℝ)+2*halfRadius (B-A))/2 ≤ reference n/2 →
      ‖MonotoneGateBlockFourierAudit.rectangle (B-A) A 1 I J a b stop‖ ≤ price) :
    Bounded (dividedAxis J 1) (dividedAxis I 1)
      (fun d m => (ScoreSieveOddTent.discrepancy (B-A) A (d*m):ℂ)) price := by
  have xp : 0 < reference n := by positivity
  obtain ⟨tl,tu⟩ := PrefixRectangle.actual_window_scale (fold:=1) hn ha hab hb (by decide)
  have low : (reference n/2)/2 ≤ (A:ℝ)/2 := by simpa only [mul_one,Nat.cast_ofNat] using tl
  have up : ((A:ℝ)+2*halfRadius (B-A))/2 ≤ reference n/2 := by
    simpa only [mul_one,Nat.cast_ofNat] using tu
  have center : reference n/2 ≤ A := (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp low
  have area := moduli_below_center xp height mp np degree center
  have fits (m : ℕ) (hm : m ∈ I) (d : ℕ) (hd : d ∈ J) :
      0 < m*d ∧ Odd (m*d) ∧ m*d ≤ A := by
    obtain ⟨ml,mu⟩ := mem_Ico.mp (longBox hm)
    obtain ⟨dl,du⟩ := mem_Ico.mp (shortBox hd)
    refine ⟨Nat.mul_pos (mp.trans_le ml) (np.trans_le dl),Nat.odd_mul.mpr ⟨longOdd m hm,shortOdd d hd⟩,?_⟩
    exact (Nat.mul_le_mul mu.le du.le).trans (by calc
      (2*M)*(2*N) = 4*M*N := by ring
      _ ≤ A := area)
  rw [divided_axis_identity,divided_axis_identity]
  intro a b au bu
  let stop := fun _ : ℕ => 2*M
  have raw := estimate b a stop bu au fits low up
  unfold MonotoneGateBlockFourierAudit.rectangle at raw
  have on (m : ℕ) (hm : m ∈ I) (d : ℕ) :
      MonotoneGateBlockFourierAudit.gatedCoeff stop a m d = a d := by
    unfold MonotoneGateBlockFourierAudit.gatedCoeff stop
    rw [ite_eq_left (mem_Ico.mp (longBox hm)).2]
  have eq : (∑ m ∈ I, ∑ d ∈ J,
      b m * MonotoneGateBlockFourierAudit.gatedCoeff stop a m d *
        (ScoreSieveOddTent.discrepancy (B-A) A (1*(m*d)):ℂ)) =
      ∑ m ∈ I, ∑ d ∈ J,
        a d*b m*(ScoreSieveOddTent.discrepancy (B-A) A (d*m):ℂ) := by
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro d _
    rw [on m hm,one_mul,mul_comm m d,mul_comm (b m) (a d)]
  rw [eq,sum_comm] at raw
  exact raw

theorem tensor_energy {n A B M N : ℕ} {rho E : ℝ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 8 ≤ logReference n) (mp : 0 < M) (np : 0 < N)
    (I J : Finset ℕ) (longBox : I ⊆ Ico M (2*M)) (shortBox : J ⊆ Ico N (2*N))
    (longOdd : ∀ m ∈ I, Odd m) (shortOdd : ∀ d ∈ J, Odd d)
    (degree : log (M:ℝ)+log (N:ℝ) ≤ (11/20:ℝ)*logReference n)
    (recip : (∑ m ∈ I,1/(m:ℝ)^2) ≤ E)
    (density : (J.card:ℝ) ≤ rho*N) (rho0 : 0 ≤ rho) :
    Bounded (dividedAxis J 1) (dividedAxis I 1)
      (fun d m => (ScoreSieveOddTent.discrepancy (B-A) A (d*m):ℂ))
      (energyPrice M N (reference n) (halfRadius (B-A):ℝ) rho E) := by
  apply tensor_from_rectangle hn ha hab hb height mp np I J longBox shortBox longOdd shortOdd degree
  intro a b stop au bu fits lo up
  exact ImprovedIdentityInverse.rectangle_energy_price wide mp np (by positivity) I J a b stop longBox
    (fun d hd => ⟨(mem_Ico.mp (shortBox hd)).1,(mem_Ico.mp (shortBox hd)).2,shortOdd d hd⟩)
    recip density rho0 au bu fits lo up

/-- The actual identity tensor with the short reciprocals retained at
frequency matches. Off the matching locus it uses the original price. -/
theorem tensor_weighted_energy {n A B P N : ℕ} {rho E : ℝ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 8 ≤ logReference n) (pp : 0 < P) (size : 16 ≤ N) (even : Even N)
    (I J : Finset ℕ) (longBox : I ⊆ Ico (2*P) (2*(2*P))) (shortBox : J ⊆ Ico N (2*N))
    (longOdd : ∀ m ∈ I, Odd m) (shortOdd : ∀ d ∈ J, Odd d)
    (degree : log ((2*P:ℕ):ℝ)+log (N:ℝ) ≤ (11/20:ℝ)*logReference n)
    (recip : (∑ m ∈ I,1/(m:ℝ)^2) ≤ E)
    (density : (J.card:ℝ) ≤ rho*N) (rho0 : 0 ≤ rho) :
    Bounded (dividedAxis J 1) (dividedAxis I 1)
      (fun d m => (ScoreSieveOddTent.discrepancy (B-A) A (d*m):ℂ))
      (weightedEnergyPrice P N (reference n) (halfRadius (B-A):ℝ) rho E) := by
  apply tensor_from_rectangle hn ha hab hb height (by omega) (by omega) I J longBox shortBox longOdd shortOdd degree
  intro a b stop au bu fits lo up
  have long : I ⊆ Ico (2*P) (4*P) := by
    simpa only [← mul_assoc,show (2:ℕ)*2=4 by decide] using longBox
  have raw := WeightedOddTent.rectangle_price (fold:=1) (X:=reference n/2) wide (by decide) pp size even
    (by positivity) I J a b stop long longOdd
    (fun d hd => ⟨(mem_Ico.mp (shortBox hd)).1,(mem_Ico.mp (shortBox hd)).2,shortOdd d hd⟩)
    recip density rho0 au bu (by simpa only [one_mul] using fits)
    (by simpa only [mul_one,Nat.cast_ofNat,Nat.cast_one] using lo)
    (by simpa only [mul_one,Nat.cast_ofNat,Nat.cast_one] using up)
  dsimp only at raw
  have radius : 2*((halfRadius (B-A):ℝ)/2) = ↑(halfRadius (B-A)) := by ring
  simpa only [weightedEnergyPrice,mul_one,Nat.cast_ofNat,radius,mul_assoc] using raw

theorem tensor {n A B M N : ℕ} {rho : ℝ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 8 ≤ logReference n) (mp : 0 < M) (np : 0 < N)
    (I J : Finset ℕ) (longBox : I ⊆ Ico M (2*M)) (shortBox : J ⊆ Ico N (2*N))
    (longOdd : ∀ m ∈ I, Odd m) (shortOdd : ∀ d ∈ J, Odd d)
    (degree : log (M:ℝ)+log (N:ℝ) ≤ (11/20:ℝ)*logReference n)
    (recip : (∑ m ∈ I,1/(m:ℝ)^2) ≤ (1:ℝ)/(4*(M:ℝ)))
    (density : (J.card:ℝ) ≤ rho*N) (rho0 : 0 ≤ rho) :
    Bounded (dividedAxis J 1) (dividedAxis I 1)
      (fun d m => (ScoreSieveOddTent.discrepancy (B-A) A (d*m):ℂ))
      (boxPrice M N (reference n) (halfRadius (B-A):ℝ) rho) := by
  exact tensor_energy hn ha hab hb wide height mp np I J longBox shortBox longOdd shortOdd
    degree recip density rho0

#print axioms energy_eq_box
#print axioms tensor_energy
#print axioms tensor_weighted_energy
#print axioms tensor

end
end OppermannP2.ShiftedIdentityTensor
