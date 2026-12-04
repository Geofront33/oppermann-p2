import OppermannP2.FiniteTerminalHead.VerifiedPrefix

/-! The physical stock state at the beginning of the new middle observations. -/

namespace OppermannP2.HalfTerminalQuadratic.StockContinuation

open OrdinaryPackedRuns
open Rebate800StageReads (AnchorSound CertifiedBlock)
open private block60 knownAnchor from OppermannP2.FiniteTerminalHead.VerifiedPrefix

set_option Elab.async false
set_option maxRecDepth 55000

noncomputable def physicalWords1920 : PackedState := Rebate800OrdinaryScanReads1918To1920.packed

theorem physicalAnchor1920 : AnchorSound 1920 physicalWords1920 := by
  have verified : CertifiedBlock 25000 134 1920 Rebate800OrdinaryBoundary134.packed physicalWords1920 :=
    block60
    |>.append Rebate800OrdinaryScanReads1896To1898.block
    |>.append Rebate800OrdinaryScanReads1898To1900.block
    |>.append Rebate800OrdinaryScanReads1900To1902.block
    |>.append Rebate800OrdinaryScanReads1902To1904.block
    |>.append Rebate800OrdinaryScanReads1904To1906.block
    |>.append Rebate800OrdinaryScanReads1906To1908.block
    |>.append Rebate800OrdinaryScanReads1908To1910.block
    |>.append Rebate800OrdinaryScanReads1910To1912.block
    |>.append Rebate800OrdinaryScanReads1912To1914.block
    |>.append Rebate800OrdinaryScanReads1914To1916.block
    |>.append Rebate800OrdinaryScanReads1916To1918.block
    |>.append Rebate800OrdinaryScanReads1918To1920.block
  intro n A lo hi large fits band scope side
  exact (verified knownAnchor).2 large fits band scope side

end OppermannP2.HalfTerminalQuadratic.StockContinuation
