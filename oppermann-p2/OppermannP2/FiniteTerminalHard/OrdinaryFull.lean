import OppermannP2.FiniteTerminalHard.OrdinaryThrough2336

/-! The same hard scan serves the entire ordinary replay, including intermediate
prefixes that were not exported as literals. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial

open LegendreP2.FiniteSieve.Packed (Pair)

set_option Elab.async false
set_option maxRecDepth 60000

private theorem through1280 :
    packedHardScan 0 1280 HardReplay.Through1600.output = some OrdinaryThrough1280.output :=
  @packedHardScan_join 0 1216 64 HardReplay.Through1600.output
    OrdinaryThrough1216.output OrdinaryThrough1280.output
    OrdinaryThrough1216.packed OrdinaryThrough1280.checked

private theorem through1344 :
    packedHardScan 0 1344 HardReplay.Through1600.output = some OrdinaryThrough1344.output :=
  @packedHardScan_join 0 1280 64 HardReplay.Through1600.output
    OrdinaryThrough1280.output OrdinaryThrough1344.output
    through1280 OrdinaryThrough1344.checked

private theorem through1408 :
    packedHardScan 0 1408 HardReplay.Through1600.output = some OrdinaryThrough1408.output :=
  @packedHardScan_join 0 1344 64 HardReplay.Through1600.output
    OrdinaryThrough1344.output OrdinaryThrough1408.output
    through1344 OrdinaryThrough1408.checked

private theorem through1472 :
    packedHardScan 0 1472 HardReplay.Through1600.output = some OrdinaryThrough1472.output :=
  @packedHardScan_join 0 1408 64 HardReplay.Through1600.output
    OrdinaryThrough1408.output OrdinaryThrough1472.output
    through1408 OrdinaryThrough1472.checked

private theorem through1536 :
    packedHardScan 0 1536 HardReplay.Through1600.output = some OrdinaryThrough1536.output :=
  @packedHardScan_join 0 1472 64 HardReplay.Through1600.output
    OrdinaryThrough1472.output OrdinaryThrough1536.output
    through1472 OrdinaryThrough1536.checked

private theorem through1600 :
    packedHardScan 0 1600 HardReplay.Through1600.output = some OrdinaryThrough1600.output :=
  @packedHardScan_join 0 1536 64 HardReplay.Through1600.output
    OrdinaryThrough1536.output OrdinaryThrough1600.output
    through1536 OrdinaryThrough1600.checked

private theorem through1664 :
    packedHardScan 0 1664 HardReplay.Through1600.output = some OrdinaryThrough1664.output :=
  @packedHardScan_join 0 1600 64 HardReplay.Through1600.output
    OrdinaryThrough1600.output OrdinaryThrough1664.output
    through1600 OrdinaryThrough1664.checked

private theorem through1728 :
    packedHardScan 0 1728 HardReplay.Through1600.output = some OrdinaryThrough1728.output :=
  @packedHardScan_join 0 1664 64 HardReplay.Through1600.output
    OrdinaryThrough1664.output OrdinaryThrough1728.output
    through1664 OrdinaryThrough1728.checked

private theorem through1792 :
    packedHardScan 0 1792 HardReplay.Through1600.output = some OrdinaryThrough1792.output :=
  @packedHardScan_join 0 1728 64 HardReplay.Through1600.output
    OrdinaryThrough1728.output OrdinaryThrough1792.output
    through1728 OrdinaryThrough1792.checked

private theorem through1856 :
    packedHardScan 0 1856 HardReplay.Through1600.output = some OrdinaryThrough1856.output :=
  @packedHardScan_join 0 1792 64 HardReplay.Through1600.output
    OrdinaryThrough1792.output OrdinaryThrough1856.output
    through1792 OrdinaryThrough1856.checked

private theorem through1920 :
    packedHardScan 0 1920 HardReplay.Through1600.output = some OrdinaryThrough1920.output :=
  @packedHardScan_join 0 1856 64 HardReplay.Through1600.output
    OrdinaryThrough1856.output OrdinaryThrough1920.output
    through1856 OrdinaryThrough1920.checked

private theorem through1984 :
    packedHardScan 0 1984 HardReplay.Through1600.output = some OrdinaryThrough1984.output :=
  @packedHardScan_join 0 1920 64 HardReplay.Through1600.output
    OrdinaryThrough1920.output OrdinaryThrough1984.output
    through1920 OrdinaryThrough1984.checked

private theorem through2048 :
    packedHardScan 0 2048 HardReplay.Through1600.output = some OrdinaryThrough2048.output :=
  @packedHardScan_join 0 1984 64 HardReplay.Through1600.output
    OrdinaryThrough1984.output OrdinaryThrough2048.output
    through1984 OrdinaryThrough2048.checked

private theorem through2112 :
    packedHardScan 0 2112 HardReplay.Through1600.output = some OrdinaryThrough2112.output :=
  @packedHardScan_join 0 2048 64 HardReplay.Through1600.output
    OrdinaryThrough2048.output OrdinaryThrough2112.output
    through2048 OrdinaryThrough2112.checked

private theorem through2176 :
    packedHardScan 0 2176 HardReplay.Through1600.output = some OrdinaryThrough2176.output :=
  @packedHardScan_join 0 2112 64 HardReplay.Through1600.output
    OrdinaryThrough2112.output OrdinaryThrough2176.output
    through2112 OrdinaryThrough2176.checked

private theorem through2240 :
    packedHardScan 0 2240 HardReplay.Through1600.output = some OrdinaryThrough2240.output :=
  @packedHardScan_join 0 2176 64 HardReplay.Through1600.output
    OrdinaryThrough2176.output OrdinaryThrough2240.output
    through2176 OrdinaryThrough2240.checked

private theorem through2304 :
    packedHardScan 0 2304 HardReplay.Through1600.output = some OrdinaryThrough2304.output :=
  @packedHardScan_join 0 2240 64 HardReplay.Through1600.output
    OrdinaryThrough2240.output OrdinaryThrough2304.output
    through2240 OrdinaryThrough2304.checked

private theorem through2336 :
    packedHardScan 0 2336 HardReplay.Through1600.output = some OrdinaryThrough2336.output :=
  @packedHardScan_join 0 2304 32 HardReplay.Through1600.output
    OrdinaryThrough2304.output OrdinaryThrough2336.output
    through2304 OrdinaryThrough2336.checked


theorem ordinaryHard_full : packedHardScan 0 2336 HardReplay.Through1600.output =
    some OrdinaryThrough2336.output := through2336

theorem ordinaryHard_at_stage {j : ℕ} (within : j ≤ 2336) :
    ∃ w : Pair, packedHardScan 0 j HardReplay.Through1600.output = some w ∧ HardAgrees j w := by
  obtain ⟨w, checked⟩ := packedHardScan_prefix within ordinaryHard_full
  exact ⟨w, checked, by simpa only [Nat.zero_add] using packedHardScan_sound ordinaryHard_seed checked⟩

#print axioms ordinaryHard_full
#print axioms ordinaryHard_at_stage

end OppermannP2.HalfTerminalQuadratic.Rebate800Initial
