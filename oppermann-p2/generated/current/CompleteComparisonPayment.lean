import CompleteSincShellRay
import ShiftedAddresses
import Batteries.Tactic.OpenPrivate

/-! The comparison and volume costs are independent of the chosen long
axis. A single formula applies at any anchor up to 1077. -/

namespace OppermannP2.CompleteComparisonPayment

open Real
open TentTailCount (logReference)
open TailHeight (height2 height2_log)
open ShiftedTailTransport (comparisonAddressSize)
open ScoreSieveWordMasks (comparisonCost)
open HeadTailBoxKernel (tailFee)
open CompleteSincShellRay (fee)
open private cost_nonneg fee_nonneg from CompleteSincShellRay

noncomputable section

def comparisonFee (n : ℕ) : ℝ := tailFee 1 (comparisonCost (comparisonAddressSize n))

theorem fee_growth_at {n : ℕ} {anchor : ℝ} (anchorPos : 0 < anchor) (anchorTop : anchor ≤ 1077)
    (height : anchor ≤ height2 n) :
    CompleteSincShellRay.fee n ≤ (1.644*5.441*11.882^2)*(height2 n/anchor)^3 := by
  let y := height2 n/anchor
  let J := comparisonCost (ShiftedAddresses.paddedSize n)
  have y1 : 1 ≤ y := (one_le_div anchorPos).2 height
  have j0 : 0 ≤ J := cost_nonneg n
  have log2p : 0 < log (2:ℝ) := log_pos (by norm_num)
  have padded : (1104:ℝ)*(anchor*log 2)+4 ≤ 1000000 := by
    have top := mul_le_mul_of_nonneg_right anchorTop log2p.le
    nlinarith only [top,log_two_lt_d9]
  have jcap := ShiftedAddresses.padded_cost_growth (n:=n) (anchor:=anchor*log 2)
    (mul_pos anchorPos log2p) (by rw [←height2_log]; gcongr) padded
  have divLog : logReference n/(anchor*log 2)=y := by
    rw [←height2_log]
    unfold y
    field_simp [anchorPos.ne',log2p.ne']
  rw [divLog] at jcap
  change J ≤ 5.441*y at jcap
  have inner : 2*J+1 ≤ 11.882*y := by linarith only [jcap,y1]
  change 1.644*(J*(2*J+1)^2) ≤ _
  calc
    _ ≤ 1.644*((5.441*y)*(11.882*y)^2) := by gcongr
    _ = _ := by unfold y; ring
theorem pay_with_log {n : ℕ} {r V B P c : ℝ} (Lp : 0 < logReference n)
    (r0 : 0 ≤ r) (B0 : 0 ≤ B) (volume : 0.56 ≤ V*((31/250:ℝ)*logReference n))
    (sumBound : P ≤ 1.644*B)
    (credit : ((31/250:ℝ)/0.56)*logReference n*fee n*B ≤ c) :
    tailFee 1 (comparisonCost (ShiftedTailTransport.comparisonAddressSize n))*r*P ≤ c*(r*V) := by
  let J := tailFee 1 (comparisonCost (ShiftedTailTransport.comparisonAddressSize n))
  have V0 : 0 ≤ V := (pos_of_mul_pos_left ((by norm_num : (0:ℝ)<0.56).trans_le volume) (by positivity)).le
  have Jread : 1.644*J = fee n := by
    unfold J fee ShiftedAddresses.paddedSize ShiftedTailTransport.comparisonAddressSize
    rw [max_comm]
  have J0 : 0 ≤ J := by
    have b := fee_nonneg n
    rw [←Jread] at b
    linarith only [b]
  have fit : 1 ≤ V*(((31/250:ℝ)/0.56)*logReference n) := by linarith only [volume]
  calc
    _ ≤ (J*r)*(1.644*B) := mul_le_mul_of_nonneg_left sumBound (mul_nonneg J0 r0)
    _ = r*fee n*B := by rw [←Jread]; ring
    _ ≤ (r*fee n*B)*(V*(((31/250:ℝ)/0.56)*logReference n)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left fit (mul_nonneg (mul_nonneg r0 (fee_nonneg n)) B0)
    _ = (((31/250:ℝ)/0.56)*logReference n*fee n*B)*(r*V) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right credit (mul_nonneg r0 V0)

#print axioms fee_growth_at
#print axioms pay_with_log

end
end OppermannP2.CompleteComparisonPayment
