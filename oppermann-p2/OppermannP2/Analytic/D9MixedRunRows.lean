import OppermannP2.Analytic.D9RunBoolean
import OppermannP2.Analytic.D9RunReceiptsHeight

/-! Combine the geometric prefix with an independently priced terminal group. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget D9Terminal
open BrunMarkedAdapter (sieveSign)
open HighMarkedRosser (upperModuli weight)
open HalfTable (halfTableVolume)
open LegendreP2.DyadicBlockMachine.PriceWords (supportWord)
open LegendreP2.DyadicPrimeMass (Theta4)
open private D9Terminal.unitWeight from OppermannP2.Analytic.D9TerminalSpatial
open private RunReceipt.checkedPriceBool RunReceipt.checkedPriceBool_iff from
  OppermannP2.Analytic.D9RunBoolean

/-- Check precisely the bits in the half-open interval from the current
start through the supplied endpoint. The same geometry and directed prices
as for an entire row apply to every run in the prefix. -/
def RunReceipt.checkPrefix (price : ℤ → ℕ) (profile : ℕ → ℕ → ℕ)
    (i a j past : ℕ) : List RunReceipt → ℕ → Bool
  | [], first => decide (first = past)
  | run :: rest, first => decide (run.start = first) &&
      RunReceipt.checkedPriceBool run price profile i a j &&
      checkPrefix price profile i a j past rest run.stop

theorem RunReceipt.checkPrefix_sound_height {entries : Array PowerEntry}
    {lookup price : ℤ → ℕ}
    (saved : ∀ m, price m = registryWord entries lookup m)
    (registry : checkPowerRegistry entries = true) (profile : ℕ → ℕ → ℕ)
    {anchor : Anchor} {i L H j n A past first : ℕ} {runs : List RunReceipt}
    (check : checkPrefix price profile i (4*L) j past runs first = true)
    (theta : Theta4) (wide : 160 ≤ anchor.cutoff) (hi : i ∈ anchor.bits)
    (hn : 1999 ≤ n) (side : A = n^2 ∨ A = n*(n+1)) (later : L ≤ H)
    (height : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4)
    (densities : ∀ r < lastBit j+1, ((moduliInBit anchor j r).card:ℝ) ≤
      value (supportWord profile ((j+3)/4) j r) * (2:ℝ)^r) :
    first ≤ past ∧
      (∑ r ∈ Ico first past, |halfTentRectangle n A (moduliInBit anchor j r)
        (primesInBit anchor i) sieveSign (D9Terminal.unitWeight anchor i)| /
          sqrt ((n:ℝ)^2+2*n)) ≤
        heightDecay (4*L) (4*H) * value (runs.map RunReceipt.debit).sum := by
  let loss (r : ℕ) := |halfTentRectangle n A (moduliInBit anchor j r)
    (primesInBit anchor i) sieveSign (D9Terminal.unitWeight anchor i)| / sqrt ((n:ℝ)^2+2*n)
  change first ≤ past ∧ (∑ r ∈ Ico first past, loss r) ≤
    heightDecay (4*L) (4*H) * value (runs.map RunReceipt.debit).sum
  induction runs generalizing first with
  | nil =>
    have ends : first = past := by simpa only [checkPrefix, decide_eq_true_eq] using check
    simp [ends, value]
  | cons run rest ih =>
    simp only [checkPrefix, Bool.and_eq_true, and_assoc, decide_eq_true_eq,
      RunReceipt.checkedPriceBool_iff] at check
    obtain ⟨starts, quoted, next⟩ := check
    have legal : run.checked entries lookup profile i (4*L) j := by
      simpa only [RunReceipt.checkedPrice, RunReceipt.checked, RunReceipt.method,
        Method.withPrice_eq saved] using quoted
    have fit : run.stop ≤ lastBit j+1 := legal.2.1
    have left := RunReceipt.sound_height registry lookup profile legal theta wide hi hn side later height
      (fun r hr => densities r ((mem_Ico.mp hr).2.trans_le fit))
    change (∑ r ∈ Ico run.start run.stop, loss r) ≤
      heightDecay (4*L) (4*H) * value run.debit at left
    obtain ⟨ends, right⟩ := ih next
    have startsBeforeStop : run.start ≤ run.stop := Nat.le_add_right _ _
    refine ⟨starts ▸ startsBeforeStop.trans ends, ?_⟩
    rw [← starts, ← sum_Ico_consecutive loss startsBeforeStop ends]
    exact (add_le_add left right).trans_eq (by simp [value, add_div, mul_add])

/-- Round the transfer of the prefix once, then add the terminal group
priced directly at the target height. -/
theorem marked_sound_of_two_parts_height {anchor : Anchor} {n A i j cut L H p t : ℕ}
    (theta : Theta4) (wide : 160 ≤ anchor.cutoff) (hi : i ∈ anchor.bits)
    (hn : 1999 ≤ n) (level : 9 ≤ j) (cutFits : cut ≤ lastBit j+1) (higher : L ≤ H)
    (early : (∑ r ∈ Ico 0 cut, |halfTentRectangle n A (moduliInBit anchor j r)
      (primesInBit anchor i) sieveSign (D9Terminal.unitWeight anchor i)| /
        sqrt ((n:ℝ)^2+2*n)) ≤ heightDecay (4*L) (4*H)*value p)
    (terminal : (∑ r ∈ Ico cut (lastBit j+1), |halfTentRectangle n A (moduliInBit anchor j r)
      (primesInBit anchor i) sieveSign (D9Terminal.unitWeight anchor i)| /
        sqrt ((n:ℝ)^2+2*n)) ≤ value t) :
    |halfTentRectangle n A (upperModuli anchor.cutoff j) (primesInBit anchor i) sieveSign
        (weight anchor.mark)| ≤
      value (productWord (markWord anchor i)
        (productWord (normalizationWord anchor) (productWord (heightWord (H-L)) p+t))) *
          halfTableVolume n anchor.cutoff := by
  let loss (r : ℕ) := |halfTentRectangle n A (moduliInBit anchor j r)
    (primesInBit anchor i) sieveSign (D9Terminal.unitWeight anchor i)| / sqrt ((n:ℝ)^2+2*n)
  have actual_prefix : (∑ r ∈ Ico 0 cut, loss r) ≤ value (productWord (heightWord (H-L)) p) :=
    early.trans ((mul_le_mul_of_nonneg_right (heightWord_sound higher)
      (by unfold value; positivity)).trans (productWord_sound _ _))
  apply marked_sound_of_total theta wide hn hi level
  rw [show Icc 0 (lastBit j)=Ico 0 (lastBit j+1) by ext r; simp]
  rw [← sum_Ico_consecutive loss (Nat.zero_le cut) cutFits]
  exact (add_le_add actual_prefix terminal).trans_eq (by simp [value,add_div])

#print axioms RunReceipt.checkPrefix_sound_height
#print axioms marked_sound_of_two_parts_height

end OppermannP2.D9CoarseProfile
