import OppermannP2.HalfTerminalQuadraticRebate800WideStageSeed
import OppermannP2.FiniteTerminalWide.Batch6To70
import OppermannP2.FiniteTerminalWide.Batch70To198
import OppermannP2.FiniteTerminalWide.Batch198To326
import OppermannP2.FiniteTerminalWide.Batch326To454
import OppermannP2.FiniteTerminalWide.Batch454To582
import OppermannP2.FiniteTerminalWide.Batch582To710
import OppermannP2.FiniteTerminalWide.Batch710To838
import OppermannP2.FiniteTerminalWide.Batch838To966
import OppermannP2.FiniteTerminalWide.Batch966To1094
import OppermannP2.FiniteTerminalWide.Batch1094To1216
import OppermannP2.FiniteTerminalWide.Batch1216To1288
import OppermannP2.FiniteTerminalWide.Batch1288To1416
import OppermannP2.FiniteTerminalWide.Batch1416To1544
import OppermannP2.FiniteTerminalWide.Batch1544To1672
import OppermannP2.FiniteTerminalWide.Batch1672To1800
import OppermannP2.FiniteTerminalWide.Batch1800To1928

/-! The verified early stock states and the shared checkpoint at stage 1928. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover

open Rebate800WideRows

set_option Elab.async false

theorem stock64_prefixStageAnchor : WideCoveredStages 25000 0 1929 ∧
    WideAnchor 1928 Rebate800OrdinaryScanReads1926To1928.packed := by
  have archive : WideCertifiedBlock 25000 6 1928
      Rebate800OrdinaryScan2To6.packed Rebate800OrdinaryScanReads1926To1928.packed :=
    Batch6To70.replay
    |>.append Batch70To198.replay
    |>.append Batch198To326.replay
    |>.append Batch326To454.replay
    |>.append Batch454To582.replay
    |>.append Batch582To710.replay
    |>.append Batch710To838.replay
    |>.append Batch838To966.replay
    |>.append Batch966To1094.replay
    |>.append Batch1094To1216.replay
    |>.append Batch1216To1288.replay
    |>.append Batch1288To1416.replay
    |>.append Batch1416To1544.replay
    |>.append Batch1544To1672.replay
    |>.append Batch1672To1800.replay
    |>.append Batch1800To1928.replay
  have anchored := archive wide_anchor6
  refine ⟨?_, anchored.2⟩
  intro n A lo hi large fits band scope side slot first last
  exact first_seven_wide.append anchored.1 large fits band scope side slot first last

#print axioms stock64_prefixStageAnchor

end OppermannP2.HalfTerminalQuadratic.ExtendedCover
