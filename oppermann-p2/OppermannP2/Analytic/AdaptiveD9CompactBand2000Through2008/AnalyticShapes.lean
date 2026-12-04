import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.Data

/-! Range and size checks for the shared analytic marker plan. -/

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

noncomputable section

def storedRectangles : ℕ := (markerData.toList.map fun candidate =>
  match candidate with
  | none => 0
  | some col => col.modulusEnd-col.early).sum

theorem stored_rectangles : storedRectangles=7738 := by decide +kernel

#print axioms stored_rectangles

end
end OppermannP2.AdaptiveD9CompactBand2000Through2008
