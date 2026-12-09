import Fixed800Lane3088End3200

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3088End3208

def state : State := ⟨⟨sharedWord% "Fixed800State3208-hard-up.bin", sharedWord% "Fixed800State3208-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3208-mark-up.bin", sharedWord% "Fixed800State3208-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3208-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3200 Fixed800Lane3088End3200.state 8 = some state :=
  packedCheck% "extended groups 3200–3208 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3088 Fixed800Anchor3088.state 120 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3088 112 8 Fixed800Anchor3088.state Fixed800Lane3088End3200.state state Fixed800Lane3088End3200.checked batch

end Fixed800Lane3088End3208
