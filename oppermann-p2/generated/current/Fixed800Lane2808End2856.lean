import Fixed800Lane2808End2848

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane2808End2856

def state : State := ⟨⟨sharedWord% "Fixed800State2856-hard-up.bin", sharedWord% "Fixed800State2856-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State2856-mark-up.bin", sharedWord% "Fixed800State2856-mark-neg.bin"⟩,
  sharedWord% "Fixed800State2856-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 2848 Fixed800Lane2808End2848.state 8 = some state :=
  packedCheck% "extended groups 2848–2856 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 2808 Fixed800Anchor2808.state 48 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    2808 40 8 Fixed800Anchor2808.state Fixed800Lane2808End2848.state state Fixed800Lane2808End2848.checked batch

end Fixed800Lane2808End2856
