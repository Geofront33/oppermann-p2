import OppermannP2.HalfJointImplicitBandPrices

/-! The existing reference tape, with no state reconstruction in fee computations. -/

namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredReference

open LegendreP2.FiniteSieve

set_option Elab.async false
set_option maxRecDepth 30000

def words : BuchstabRead.Words := refinedFeeQuotes% "joint-implicit15-26412-fees.bin", 24120

def price (k : ℕ) : ℕ := words.cell (4*(k/4)-1920)

end OppermannP2.HalfJoint.ImplicitJoint.CenteredReference
