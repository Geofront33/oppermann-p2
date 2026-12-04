import OppermannP2.HalfTerminalQuadraticPackedUnitWindowPlan
import OppermannP2.HalfTerminalQuadraticPackedUnitSpread

namespace OppermannP2.HalfTerminalQuadratic.PackedUnitReplay.LateWindowBenchmark

open LegendreP2 LegendreP2.FiniteSieve PackedUnitTileConstruct PackedUnitCompactWords
open PackedUnitSuffixSound (readSuffix)
open CompressedSchedule (level priorAt markedAt weight)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 55000
set_option exponentiation.threshold 30000000
noncomputable section

private def routes7557 : ℕ → Bool → List PackedUnitThin.Run
  | 0,true => [⟨26491,.truncation 0⟩,⟨34048,.fallback⟩]
  | 0,false => [⟨19840,.truncation 1⟩,⟨34048,.fallback⟩]
  | 1,true => [⟨27397,.truncation 0⟩,⟨34048,.fallback⟩]
  | 1,false => [⟨19239,.truncation 1⟩,⟨19840,.neighbor⟩,⟨20784,.truncation 1⟩,⟨34048,.fallback⟩]
  | 2,true => [⟨28341,.truncation 0⟩,⟨34048,.fallback⟩]
  | 2,false => [⟨34048,.fallback⟩]
  | 3,true => [⟨34048,.fallback⟩]
  | 3,false => [⟨34048,.fallback⟩]
  | _,_ => []
private def routes7561 : ℕ → Bool → List PackedUnitThin.Run
  | 0,true => [⟨26487,.truncation 0⟩,⟨34048,.fallback⟩]
  | 0,false => [⟨19832,.truncation 1⟩,⟨34048,.fallback⟩]
  | 1,true => [⟨27393,.truncation 0⟩,⟨34048,.fallback⟩]
  | 1,false => [⟨19231,.truncation 1⟩,⟨19832,.neighbor⟩,⟨20776,.truncation 1⟩,⟨34048,.fallback⟩]
  | 2,true => [⟨28337,.truncation 0⟩,⟨34048,.fallback⟩]
  | 2,false => [⟨34048,.fallback⟩]
  | 3,true => [⟨34048,.fallback⟩]
  | 3,false => [⟨34048,.fallback⟩]
  | _,_ => []
private def routes7565 : ℕ → Bool → List PackedUnitThin.Run
  | 0,true => [⟨26483,.truncation 0⟩,⟨34048,.fallback⟩]
  | 0,false => [⟨19824,.truncation 1⟩,⟨34048,.fallback⟩]
  | 1,true => [⟨27389,.truncation 0⟩,⟨34048,.fallback⟩]
  | 1,false => [⟨19223,.truncation 1⟩,⟨19824,.neighbor⟩,⟨20768,.truncation 1⟩,⟨34048,.fallback⟩]
  | 2,true => [⟨28333,.truncation 0⟩,⟨34048,.fallback⟩]
  | 2,false => [⟨34048,.fallback⟩]
  | 3,true => [⟨34048,.fallback⟩]
  | 3,false => [⟨34048,.fallback⟩]
  | _,_ => []
private def routes7569 : ℕ → Bool → List PackedUnitThin.Run
  | 0,true => [⟨13279,.truncation 0⟩,⟨34048,.fallback⟩]
  | 0,false => [⟨13279,.truncation 1⟩,⟨34048,.fallback⟩]
  | 1,true => [⟨34048,.fallback⟩]
  | 1,false => [⟨34048,.fallback⟩]
  | 2,true => [⟨34048,.fallback⟩]
  | 2,false => [⟨34048,.fallback⟩]
  | 3,true => [⟨34048,.fallback⟩]
  | 3,false => [⟨34048,.fallback⟩]
  | _,_ => []
private def plan : List PlannedStage := [⟨3200,routes7557⟩,⟨3201,routes7561⟩,⟨3202,routes7565⟩,⟨3203,routes7569⟩]
private def anchor0 := PackedUnitSpread.expand false 20781
  (unitCompactWindowColumn% "anchor.bin" 20781 0)
private def anchor1 := PackedUnitSpread.expand false 20781
  (unitCompactWindowColumn% "anchor.bin" 20781 1)
private def anchor2 := PackedUnitSpread.expand true 20781
  (unitCompactWindowColumn% "anchor.bin" 20781 2)
private def anchor3 := PackedUnitSpread.expand true 20781
  (unitCompactWindowColumn% "anchor.bin" 20781 3)
private def anchor4 := PackedUnitSpread.expand true 20781
  (unitCompactWindowColumn% "anchor.bin" 20781 4)
private def anchor5 := PackedUnitSpread.expand true 20781
  (unitCompactWindowColumn% "anchor.bin" 20781 5)
private def anchor6 := PackedUnitSpread.expand true 20781
  (unitCompactWindowColumn% "anchor.bin" 20781 6)
private def anchor7 := PackedUnitSpread.expand true 20781
  (unitCompactWindowColumn% "anchor.bin" 20781 7)
private def anchor8 := PackedUnitSpread.expand true 20781
  (unitCompactWindowColumn% "anchor.bin" 20781 8)
private def anchor9 := PackedUnitSpread.expand true 20781
  (unitCompactWindowColumn% "anchor.bin" 20781 9)
def anchor : PackedStage := ⟨⟨anchor0,anchor1⟩,⟨anchor2,anchor3⟩,⟨anchor4,anchor5⟩,⟨anchor6,anchor7⟩,⟨anchor8,anchor9⟩⟩
private def endpoint0 := PackedUnitSpread.expand false 12
  (unitCompactWindowColumn% "endpoint.bin" 12 0)
private def endpoint1 := PackedUnitSpread.expand false 12
  (unitCompactWindowColumn% "endpoint.bin" 12 1)
private def endpoint2 := PackedUnitSpread.expand true 12
  (unitCompactWindowColumn% "endpoint.bin" 12 2)
private def endpoint3 := PackedUnitSpread.expand true 12
  (unitCompactWindowColumn% "endpoint.bin" 12 3)
private def endpoint4 := PackedUnitSpread.expand true 12
  (unitCompactWindowColumn% "endpoint.bin" 12 4)
private def endpoint5 := PackedUnitSpread.expand true 12
  (unitCompactWindowColumn% "endpoint.bin" 12 5)
private def endpoint6 := PackedUnitSpread.expand true 12
  (unitCompactWindowColumn% "endpoint.bin" 12 6)
private def endpoint7 := PackedUnitSpread.expand true 12
  (unitCompactWindowColumn% "endpoint.bin" 12 7)
private def endpoint8 := PackedUnitSpread.expand true 12
  (unitCompactWindowColumn% "endpoint.bin" 12 8)
private def endpoint9 := PackedUnitSpread.expand true 12
  (unitCompactWindowColumn% "endpoint.bin" 12 9)
def endpoint : PackedStage := ⟨⟨endpoint0,endpoint1⟩,⟨endpoint2,endpoint3⟩,⟨endpoint4,endpoint5⟩,⟨endpoint6,endpoint7⟩,⟨endpoint8,endpoint9⟩⟩
theorem checked : runWindows 13267 12 anchor (programs 3200 plan)=some endpoint :=
  checkPackedUnit% "native late-window candidates" (some endpoint)

private theorem valid : planned 3200 plan := by
  exact ⟨by decide,by decide,by decide +kernel,by decide,rfl,by decide,by decide,by decide +kernel,by decide,rfl,by decide,by decide,by decide +kernel,by decide,rfl,by decide,by decide,by decide +kernel,by decide,rfl,trivial⟩

theorem conditional_sound {n A lo hi : ℕ} {old : TerminalWords}
    (prior : old.Sound Grid.Q n A lo (level 3200) false (priorAt 0) (markedAt 3200) weight)
    (anchorMatches : old.SameWindow (readSuffix 13267 anchor) 13267 34048)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31552) (side : A=n^2 ∨ A=n*(n+1)) :
    ∃ state : TerminalWords,state.Sound Grid.Q n A lo (level 3204) false (priorAt 0) (markedAt 3204) weight ∧
      state.SameWindow (readSuffix 13267 endpoint) 13267 13279 :=
  runWindows_sound (by decide) (by decide) valid checked prior anchorMatches large fits band scope side

#print axioms conditional_sound

end
end OppermannP2.HalfTerminalQuadratic.PackedUnitReplay.LateWindowBenchmark
