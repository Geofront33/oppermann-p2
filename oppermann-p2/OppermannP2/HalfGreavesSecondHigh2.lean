import OppermannP2.HalfGreavesSecondHigh1

namespace OppermannP2.HalfGreaves.Reduced.Second

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc secondCost 3200 128 (276295613541, 32360657126) = (283510942406, 38241514486) := by decide +kernel
theorem throughHigh3200 : highAcc secondCost 3200 1152 (0,0) = (283510942406, 38241514486) :=
  @joinHigh secondCost 3200 128 1024 (0,0) (276295613541, 32360657126) (283510942406, 38241514486) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc secondCost 3072 128 (283510942406, 38241514486) = (290540623671, 44407715172) := by decide +kernel
theorem throughHigh3072 : highAcc secondCost 3072 1280 (0,0) = (290540623671, 44407715172) :=
  @joinHigh secondCost 3072 128 1152 (0,0) (283510942406, 38241514486) (290540623671, 44407715172) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc secondCost 2944 128 (290540623671, 44407715172) = (299955215385, 50891346525) := by decide +kernel
theorem throughHigh2944 : highAcc secondCost 2944 1408 (0,0) = (299955215385, 50891346525) :=
  @joinHigh secondCost 2944 128 1280 (0,0) (290540623671, 44407715172) (299955215385, 50891346525) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc secondCost 2816 128 (299955215385, 50891346525) = (308242008343, 57721708239) := by decide +kernel
theorem throughHigh2816 : highAcc secondCost 2816 1536 (0,0) = (308242008343, 57721708239) :=
  @joinHigh secondCost 2816 128 1408 (0,0) (299955215385, 50891346525) (308242008343, 57721708239) throughHigh2944 high2816

end OppermannP2.HalfGreaves.Reduced.Second
