import WeightedOddEnergyTent
import ShiftedIdentityTensor

namespace OppermannP2.WeightedOddEnergyTensor

open Finset Real LegendreP2.Comparison TentTailCount
open ScoreSieveCoprime (dividedAxis)
open HeadTailBoxKernel (divided_axis_identity)
open ShiftedIdentityTensor (weightedEnergyPrice)

noncomputable section

theorem price_nonneg (P N : ℕ) {X r rho E : ℝ} (r0 : 0 ≤ r) (rho0 : 0 ≤ rho) :
    0 ≤ weightedEnergyPrice P N X r rho E := by
  unfold weightedEnergyPrice WeightedOddBlock.diagonalBase WeightedOddTent.cutoffRoot
    ImprovedFrequencyBlockPowers.threeQuartersPrice ImprovedFrequencyBlockPowers.inverseBase
    ScoreSieveFrequencyBoxExperiment.positive
  positivity

theorem price_scale (P N : ℕ) (X r rho E : ℝ) {c : ℝ} (c0 : 0 ≤ c) :
    weightedEnergyPrice P N X r rho (c*E) = sqrt c*weightedEnergyPrice P N X r rho E := by
  let M := 2*P
  have d : WeightedOddBlock.diagonalBase P N (c*E)=sqrt c*WeightedOddBlock.diagonalBase P N E := by
    unfold WeightedOddBlock.diagonalBase
    rw [show c*E*P/(4*(N:ℝ))=c*(E*P/(4*(N:ℝ))) by ring,sqrt_mul c0]
  have p : ScoreSieveFrequencyBoxExperiment.positive M N (X/2) (c*E) rho =
      sqrt c*ScoreSieveFrequencyBoxExperiment.positive M N (X/2) E rho := by
    unfold ScoreSieveFrequencyBoxExperiment.positive
    rw [show c*E*32*sqrt (2*(X/2)/(M*N))=c*(E*32*sqrt (2*(X/2)/(M*N))) by ring,sqrt_mul c0]
    ring
  have i : ImprovedFrequencyBlockPowers.inverseBase M N (X/2) (c*E) rho =
      sqrt c*ImprovedFrequencyBlockPowers.inverseBase M N (X/2) E rho := by
    unfold ImprovedFrequencyBlockPowers.inverseBase
    rw [mul_assoc c,sqrt_mul c0]
    ring
  unfold weightedEnergyPrice ImprovedFrequencyBlockPowers.threeQuartersPrice
  dsimp only
  rw [d,p,i]
  ring

private theorem from_rectangle {n A B M N : ℕ} {price : ℝ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (height : 8 ≤ logReference n) (mp : 0 < M) (np : 0 < N)
    (I J : Finset ℕ) (β : ℕ → ℂ) (longBox : I ⊆ Ico M (2*M)) (shortBox : J ⊆ Ico N (2*N))
    (longOdd : ∀ m ∈ I, Odd m) (shortOdd : ∀ d ∈ J, Odd d)
    (degree : log (M:ℝ)+log (N:ℝ) ≤ (11/20:ℝ)*logReference n)
    (estimate : ∀ (a b : ℕ → ℂ) (stop : ℕ → ℕ),
      (∀ m ∈ I, ‖a m‖ ≤ 1) → (∀ d ∈ J, ‖b d‖ ≤ 1) →
      (∀ m ∈ I, ∀ d ∈ J, 0 < m*d ∧ Odd (m*d) ∧ m*d ≤ A) →
      (reference n/2)/2 ≤ (A:ℝ)/2 → ((A:ℝ)+2*halfRadius (B-A))/2 ≤ reference n/2 →
      ‖MonotoneGateBlockFourierAudit.rectangle (B-A) A 1 I J (fun m => β m*a m) b stop‖ ≤ price) :
    Bounded (dividedAxis J 1) (dividedAxis I 1)
      (fun d m => β m*(ScoreSieveOddTent.discrepancy (B-A) A (d*m):ℂ)) price := by
  have xp : 0 < reference n := by positivity
  obtain ⟨tl,tu⟩ := PrefixRectangle.actual_window_scale (fold:=1) hn ha hab hb (by decide)
  have low : (reference n/2)/2 ≤ (A:ℝ)/2 := by simpa only [mul_one,Nat.cast_ofNat] using tl
  have up : ((A:ℝ)+2*halfRadius (B-A))/2 ≤ reference n/2 := by
    simpa only [mul_one,Nat.cast_ofNat] using tu
  have center : reference n/2 ≤ A := (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp low
  have area := ShiftedIdentityTensor.moduli_below_center xp height mp np degree center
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
      (β m*b m) * MonotoneGateBlockFourierAudit.gatedCoeff stop a m d *
        (ScoreSieveOddTent.discrepancy (B-A) A (1*(m*d)):ℂ)) =
      ∑ m ∈ I, ∑ d ∈ J,
        a d*b m*(β m*(ScoreSieveOddTent.discrepancy (B-A) A (d*m):ℂ)) := by
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro d _
    rw [on m hm,one_mul,mul_comm m d]
    ring
  rw [eq,sum_comm] at raw
  exact raw

theorem tensor_energy {n A B P N : ℕ} {rho E : ℝ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 8 ≤ logReference n) (pp : 0 < P) (size : 16 ≤ N) (even : Even N)
    (I J : Finset ℕ) (β : ℕ → ℂ) (longBox : I ⊆ Ico (2*P) (2*(2*P))) (shortBox : J ⊆ Ico N (2*N))
    (longOdd : ∀ m ∈ I, Odd m) (shortOdd : ∀ d ∈ J, Odd d)
    (degree : log ((2*P:ℕ):ℝ)+log (N:ℝ) ≤ (11/20:ℝ)*logReference n)
    (recip : (∑ m ∈ I,‖β m/(m:ℂ)‖^2) ≤ E)
    (density : (J.card:ℝ) ≤ rho*N) (rho0 : 0 ≤ rho) :
    Bounded (dividedAxis J 1) (dividedAxis I 1)
      (fun d m => β m*(ScoreSieveOddTent.discrepancy (B-A) A (d*m):ℂ))
      (weightedEnergyPrice P N (reference n) (halfRadius (B-A):ℝ) rho E) := by
  apply from_rectangle hn ha hab hb height (by omega) (by omega) I J β longBox shortBox longOdd shortOdd degree
  intro a b stop au bu fits lo up
  have long : I ⊆ Ico (2*P) (4*P) := by
    simpa only [← mul_assoc,show (2:ℕ)*2=4 by decide] using longBox
  have ac := (WeightedOddEnergyTent.unit_probe_energy I β a au).trans recip
  have raw := WeightedOddEnergyTent.rectangle_price (fold:=1) (X:=reference n/2) wide (by decide) pp size even
    (by positivity) I J (fun m => β m*a m) b stop long longOdd
    (fun d hd => ⟨(mem_Ico.mp (shortBox hd)).1,(mem_Ico.mp (shortBox hd)).2,shortOdd d hd⟩)
    ac density rho0 bu (by simpa only [one_mul] using fits)
    (by simpa only [mul_one,Nat.cast_ofNat,Nat.cast_one] using lo)
    (by simpa only [mul_one,Nat.cast_ofNat,Nat.cast_one] using up)
  dsimp only at raw
  have radius : 2*((halfRadius (B-A):ℝ)/2) = ↑(halfRadius (B-A)) := by ring
  simpa only [weightedEnergyPrice,mul_one,Nat.cast_ofNat,radius,mul_assoc] using raw

#print axioms tensor_energy
#print axioms price_scale

end
end OppermannP2.WeightedOddEnergyTensor
