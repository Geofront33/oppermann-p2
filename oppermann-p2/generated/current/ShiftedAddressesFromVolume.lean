import ShiftedAddresses
import OppermannP2.Analytic.ScoreSieveDirectedTranscendentals

/-! The physical address tests use the volume bound and a positive log.
Comparison Fourier prices can use a larger padded domain without changing the tests. -/

namespace OppermannP2.ShiftedAddresses


open Real Finset TentTailCount HeadTailLowCuts ScoreSieveWordMasks
open ScoreSievePhysicalAxes (ordinarySet mem_ordinarySet)
open ScoreSieveLevels (base marked marked_le_base gridLevel)
open ScoreSieveMarked (grossHeight)
open ScoreSieveShiftedAssembly (capAt)
open EulerScoreLaw ScoreSieveFirstLayer
open Volume (sieveVolume sieveVolume_pos)
open ScoreSieveKeyCode (code)
open HeadTailAddresses (keyLimit addressSize addressLimit residualLeft residualRight residual_exact)
open LegendreP2.NestedGeometry («after»)

noncomputable section

theorem volume_lower {n : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 124 ≤ logReference n) :
    (14/25:ℝ) < sieveVolume (cutoff n)*((31/250:ℝ)*logReference n) := by
  have large : (2:ℝ)^22 ≤ cutoff n := by
    rw [← Real.exp_log (by positivity : (0:ℝ)<(2:ℝ)^22),Real.log_pow]
    apply Real.exp_le_exp.mpr
    norm_num
    linarith only [Real.log_two_lt_d9,height]
  have bound := ExplicitPrimeEstimates.density theta large
  rwa [show Real.log (cutoff n) = (31/250 : ℝ)*logReference n from Real.log_exp _] at bound

theorem ordinary_keys_of_volume {n : ℕ}
    (lower : (14/25:ℝ) ≤ sieveVolume (cutoff n)*((31/250)*logReference n)) {terminal : ℕ → ℤ}
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p) :
    ∀ p ∈ ordinarySet (reference n), actualKey terminal p < keyLimit n := by
  intro p hp
  obtain ⟨prime, large, below⟩ := mem_ordinarySet.mp hp
  obtain ⟨w,positive,member⟩ := choices p hp
  exact code_lt_padding_of_volume lower prime large below member positive

theorem column_cuts_of_volume {n : ℕ}
    (height : 1 ≤ logReference n)
    (lower : (14/25:ℝ) ≤ sieveVolume (cutoff n)*((31/250)*logReference n)) {terminal : ℕ → ℤ}
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (checked : Bool) (level : ℕ) (levelFit : level ≤ base (logReference n))
    (mark cap : ℝ) (mid : List ℕ) (nonempty : mid ≠ [])
    (ordinary : ∀ p ∈ mid, p ∈ ordinarySet (reference n))
    (ordered : mid.Pairwise (fun p q => actualKey terminal q ≤ actualKey terminal p)) :
    let key := actualKey terminal
    let P := ordinarySet (reference n)
    let D := addressLimit n
    top key mid + 1 < D ∧ bot key mid + 1 < D ∧
    ∃ upper < D, ∃ lower < D, ∀ (head pivot : ℕ) (rest : List ℕ),
      head ∈ P → pivot ∈ P → (∀ p ∈ rest, p ∈ P) →
      (head :: pivot :: rest).Pairwise (fun p q => key q ≤ key p) →
      ((([head] ++ mid ++ (pivot :: rest)).Pairwise (fun p q => key q ≤ key p) ∧
        HeadTailPhysical.Route mark cap
          (⟨[head],mid,pivot::rest,rfl⟩ : ScoreSieveScoreGeometry.Pieces ([head]++mid++pivot::rest)) ∧
        LegendreP2.NestedWeights.accepted (fun l q => l-charge q) (fun l q => terminal q < l) (level : ℤ)
          checked ([head] ++ mid ++ (pivot :: rest))) ↔
      (top key mid ≤ key head ∧ key head < upper) ∧
        (lower ≤ key pivot ∧ key pivot < bot key mid + 1) ∧
        fits mark cap mid ∧
        residualLeft n terminal («after» (!checked) mid) head (pivot :: rest) < residualRight n level mid) := by
  intro key P D
  have keys := ordinary_keys_of_volume lower choices
  have dEq : D = keyLimit n + 4 := addressLimit_eq height
  have dPos : 0 < keyLimit n := Nat.lt_ceil.mpr (by
    rw [Nat.cast_zero]
    linarith only [height])
  obtain ⟨topBound,botBound⟩ := seam_addresses dPos (fun p hp => keys p (ordinary p hp))
  obtain ⟨upper,upBound,lower,loBound,read⟩ := tail_with_intervals P
    (fun p hp => (mem_ordinarySet.mp hp).1) keys choices checked level mark cap mid ordinary ordered
    (top key mid) (bot key mid) (top_iff ordered) (fun k _ => bottom_iff nonempty ordered k)
  refine ⟨by dsimp only [key]; omega,by dsimp only [key]; omega,upper,by omega,lower,by omega,?_⟩
  intro head pivot rest h p all sort
  simpa only [residual_exact levelFit, Nat.lt_succ_iff] using read head pivot rest h p all sort

def paddedSize (n : ℕ) : ℝ := max 1000000 (addressSize n)
def paddedLimit (n : ℕ) : ℕ := ⌈paddedSize n⌉₊

theorem padded (n : ℕ) : Padding (paddedLimit n) (paddedSize n) :=
  ⟨le_max_left ..,rfl⟩

theorem addressLimit_le_paddedLimit (n : ℕ) : addressLimit n ≤ paddedLimit n :=
  Nat.ceil_mono (le_max_right ..)

theorem padded_cost_growth {n : ℕ} {anchor : ℝ}
    (positive : 0 < anchor) (height : anchor ≤ logReference n)
    (initial : 1104*anchor+4 ≤ 1000000) :
    ScoreSieveWordMasks.comparisonCost (paddedSize n) ≤ 5.441*(logReference n/anchor) := by
  let y := logReference n/anchor
  have y1 : 1 ≤ y := (one_le_div positive).mpr height
  have yPos : 0 < y := zero_lt_one.trans_le y1
  have scale : logReference n = anchor*y := by
    dsimp only [y]
    field_simp
  have size : paddedSize n ≤ 1000000*y := by
    apply max_le
    · linarith only [y1]
    · unfold addressSize
      rw [scale]
      have mul := mul_le_mul_of_nonneg_right initial yPos.le
      linarith only [mul,y1]
  have paddedPositive : 0 < paddedSize n := (by norm_num : (0:ℝ)<1000000).trans_le (le_max_left ..)
  have bound := Real.log_le_log paddedPositive size
  rw [Real.log_mul (by norm_num : (1000000:ℝ)≠0) yPos.ne'] at bound
  open ScoreSieveDirectedTranscendentals in
  have logCap : Real.log 1000000 ≤ 13.815625 := by
    have checked := (log_bounds (1000000:ℚ) 19 20 (by decide)).2
    norm_num only [Rat.cast_ofNat] at checked
    have budget : logUpper 1000000 19 20 ≤ (13.815625:ℚ) := by decide +kernel
    have realBudget := (Rat.cast_le (K:=ℝ)).mpr budget
    exact checked.trans (by simpa only [show ((13.815625:ℚ):ℝ)=13.815625 by norm_num] using realBudget)
  have concave := Real.log_le_sub_one_of_pos yPos
  change 1.02+0.32*Real.log (paddedSize n) ≤ 5.441*y
  linarith only [bound,logCap,concave,y1]

#print axioms volume_lower
#print axioms ordinary_keys_of_volume
#print axioms column_cuts_of_volume
#print axioms addressLimit_le_paddedLimit
#print axioms padded_cost_growth

end
end OppermannP2.ShiftedAddresses
