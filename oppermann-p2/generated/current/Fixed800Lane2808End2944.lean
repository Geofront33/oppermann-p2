import Fixed800Lane2808End2936

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane2808End2944

def state : State := ⟨⟨sharedWord% "Fixed800State2944-hard-up.bin", sharedWord% "Fixed800State2944-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State2944-mark-up.bin", sharedWord% "Fixed800State2944-mark-neg.bin"⟩,
  sharedWord% "Fixed800State2944-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 2936 Fixed800Lane2808End2936.state 8 = some state :=
  packedCheck% "extended groups 2936–2944 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 2808 Fixed800Anchor2808.state 136 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    2808 128 8 Fixed800Anchor2808.state Fixed800Lane2808End2936.state state Fixed800Lane2808End2936.checked batch

end Fixed800Lane2808End2944
