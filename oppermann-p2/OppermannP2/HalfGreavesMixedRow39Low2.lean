import OppermannP2.HalfGreavesMixedRow39Low1

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow39

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11775997893 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 140706890902 :=
  @joinLow rowCost 1536 0 512 64 128930893009 11775997893 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11052817863 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 151759708765 :=
  @joinLow rowCost 1536 0 576 64 140706890902 11052817863 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10414338011 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 162174046776 :=
  @joinLow rowCost 1536 0 640 64 151759708765 10414338011 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9847836949 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 172021883725 :=
  @joinLow rowCost 1536 0 704 64 162174046776 9847836949 throughLow704 low704

end OppermannP2.HalfGreaves.MixedFamily.MixedRow39
