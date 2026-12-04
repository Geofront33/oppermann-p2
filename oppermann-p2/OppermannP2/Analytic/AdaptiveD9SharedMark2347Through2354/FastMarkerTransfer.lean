import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.Data

namespace OppermannP2.AdaptiveD9SharedMark2347Through2354

open AdaptiveD9CompactRows.MarkersAt239 (markerBank)
open WeightedFirstMarkedData (Column)

attribute [local irreducible] columns

theorem fastMark_sound {i : ℕ} (checked : FastMarkCondition i) : MarkCondition i := by
  have transfer (selection : Option Column) :
      (match selection with
       | none => True
       | some col => AdaptiveD9CompactMarkerBank.Extended.FastChecked markerBank 2347 i col) →
      (match selection with
       | none => True
       | some col => AdaptiveD9CompactMarkerBank.Extended.Checked markerBank 2347 i col) := by
    cases selection with
    | none => exact id
    | some col => exact AdaptiveD9CompactMarkerBank.Extended.FastChecked.sound
  exact transfer (columns i) checked

end OppermannP2.AdaptiveD9SharedMark2347Through2354
