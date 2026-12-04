import OppermannP2.Analytic.AdaptiveD9IntegratedReplay
import OppermannP2.Analytic.VariableD9MarkerBanks.Error

/-! Resume the archived width-1001 marker recurrence and cross the first
prime group whose reciprocal packet uses the integrated estimate. -/

namespace OppermannP2.AdaptiveD9IntegratedSample

open LegendreP2 DyadicRosserSchedule BlockSieve
open AdaptiveD9VariableOrders.Marker (mask orders masksCorrect)
open AdaptivePackedAdvance (advance advance_join)
open AdaptiveD9IntegratedReplay
open VariableD9MarkerBanks (errorCoefficients errorKind errorSeed)
open HalfTable.Packed (read)
open TailA8Repriced.NoFinitePsi (hybridPacket)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

private theorem same_packet {v : ℕ} (hi : v ≤ 100) : hybridPacket v = packet v := by
  simp only [hybridPacket,widePacket,ite_eq_right (by omega : ¬(101 ≤ v ∧ v ≤ 248)),
    ite_eq_left (by omega : v ≤ 248)]

private theorem prefix_checked :
    advance 1001 (mask 1001) coefficient AdaptiveD9IntegratedReplay.errorKind 0 96 errorSeed =
      some VariableD9MarkerBanks.Error.row96 := by
  have same := AdaptiveD9WidePairReplay.advance_agrees (K:=1001) (start:=0) (count:=96)
    (leftMask:=mask 1001) (rightMask:=mask 1001) (leftCoeff:=coefficient) (rightCoeff:=errorCoefficients)
    (leftKind:=AdaptiveD9IntegratedReplay.errorKind) (rightKind:=VariableD9MarkerBanks.errorKind) errorSeed
    (fun v _ hv => by
      have p := same_packet (show v ≤ 100 by omega)
      refine ⟨rfl,congrArg (·.ell) p,?_⟩
      unfold AdaptiveD9IntegratedReplay.errorKind VariableD9MarkerBanks.errorKind
        AdaptivePackedFirstError.outputKind
      rw [p])
  exact same.trans VariableD9MarkerBanks.Error.through96

checkD9Tail% 1001, 96, 101, 1, (mask 1001), coefficient, AdaptiveD9IntegratedReplay.errorKind,
  VariableD9MarkerBanks.Error.row96

theorem checked :
    advance 1001 (mask 1001) coefficient AdaptiveD9IntegratedReplay.errorKind 0 101 errorSeed = some row101 :=
  advance_join 1001 (mask 1001) coefficient AdaptiveD9IntegratedReplay.errorKind 0 96 5
    errorSeed VariableD9MarkerBanks.Error.row96 row101 prefix_checked through101

theorem signed101 :
    AdaptiveBracket.direction true * (AdaptiveSupport.harmonic (AdaptiveReplay.rows orders 101 true 844) -
      V (AdaptiveReplay.primePrefix 101)) ≤
      V (AdaptiveReplay.primePrefix 101) * AdaptiveWords.value (read row101 true 844) := by
  have initial : ∀ b i, i < 1001 → read errorSeed b i = error orders 0 b i := by
    intro b i _
    cases b <;> simp [errorSeed,AdaptivePackedFirstError.seed,HalfTable.Packed.read,HalfTable.Packed.lane,
      error,LegendreP2.FiniteSieve.SimdWords.digit]
  have equality := error_readout checked initial
    (fun v lo hi b k _ inside => masksCorrect lo (show v ≤ 215 by omega) inside b k)
    true 844 (by decide)
  exact Eq.mp (congrArg (fun raw => AdaptiveBracket.direction true *
    (AdaptiveSupport.harmonic (AdaptiveReplay.rows orders 101 true 844)-V (AdaptiveReplay.primePrefix 101))
    ≤ V (AdaptiveReplay.primePrefix 101)*AdaptiveWords.value raw) equality.symm)
      (error_sound orders (by decide : 101 ≤ limit) true 844)

theorem error_word : HalfTable.Packed.read row101 true 844 = 11388431 := by
  decide +kernel

#print axioms error_word
#print axioms signed101

end OppermannP2.AdaptiveD9IntegratedSample
