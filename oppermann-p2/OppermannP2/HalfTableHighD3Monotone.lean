import OppermannP2.HalfTableAddressMonotone
import OppermannP2.HalfTableHighD3Stages.HighQuarterSeed
import OppermannP2.HalfTableHighD3Stages.HighQuarterSeed664

/-! The two quarter-table seeds give monotonicity at any checked cutoff. -/

namespace OppermannP2.HalfTable.Packed

set_option Elab.async false
set_option maxRecDepth 60000
set_option exponentiation.threshold 10000000

theorem high_quarter_seed_mono : AddressMonotone 7229 (read HighQuarterSeed.output) := by
  apply read_address_mono <;> decide +kernel

theorem high_quarter_seed664_mono : AddressMonotone 7229 (read HighQuarterSeed664.output) := by
  apply read_address_mono <;> decide +kernel

theorem high_quarter_mono_from88 {count : ℕ} {words : Rows}
    (steps : runQuarter4 7229 88 count HighQuarterSeed.output=some words) :
    AddressMonotone 28913 (expandQuarter words) :=
  expand_address_mono (runQuarter4_address_mono high_quarter_seed_mono steps)

theorem high_quarter_mono_from664 {count : ℕ} {words : Rows}
    (steps : runQuarter4 7229 664 count HighQuarterSeed664.output=some words) :
    AddressMonotone 28913 (expandQuarter words) :=
  expand_address_mono (runQuarter4_address_mono high_quarter_seed664_mono steps)

#print axioms high_quarter_mono_from88
#print axioms high_quarter_mono_from664

end OppermannP2.HalfTable.Packed
