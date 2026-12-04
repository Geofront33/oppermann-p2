import OppermannP2.HalfGreavesInitial40Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial40

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1152 0 64 = 30990230898 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1152 0 64 = 30990230898 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1152 64 64 = 30821624039 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1152 0 128 = 61811854937 :=
  @joinLow rowCost 1152 0 64 64 30990230898 30821624039 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1152 128 64 = 27980103750 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1152 0 192 = 89791958687 :=
  @joinLow rowCost 1152 0 128 64 61811854937 27980103750 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1152 192 64 = 27433905958 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1152 0 256 = 117225864645 :=
  @joinLow rowCost 1152 0 192 64 89791958687 27433905958 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Initial40
