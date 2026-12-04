import OppermannP2.Analytic.AdaptivePackedMarkedHarmonics
import OppermannP2.HalfTableSecondD9Mark

/-! The physical side of all 192 marked bits can be read from the one
already checked cofactor table. -/

namespace OppermannP2.AdaptivePackedMarkedPhysical

open Finset
open AdaptivePackedMarkedHarmonics (archive)
open HalfTable.Packed.FirstD9 (physicalMarkWord)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem all_physical :
    ∀ t : Fin 192, physicalMarkWord (47+t.val) = (archive (47+t.val)).physical := by
  decide +kernel

theorem physical_at {i : ℕ} (hi : i ∈ Icc 47 238) :
    physicalMarkWord i = (archive i).physical := by
  obtain ⟨lo, hi⟩ := mem_Icc.mp hi
  have h := all_physical ⟨i-47, by omega⟩
  rwa [show 47+(i-47) = i by omega] at h

end OppermannP2.AdaptivePackedMarkedPhysical
