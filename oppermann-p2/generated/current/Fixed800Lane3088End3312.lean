import Fixed800Lane3088End3304

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3088End3312

def state : State := ⟨⟨sharedWord% "Fixed800State3312-hard-up.bin", sharedWord% "Fixed800State3312-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3312-mark-up.bin", sharedWord% "Fixed800State3312-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3312-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3304 Fixed800Lane3088End3304.state 8 = some state :=
  packedCheck% "extended groups 3304–3312 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3088 Fixed800Anchor3088.state 224 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3088 216 8 Fixed800Anchor3088.state Fixed800Lane3088End3304.state state Fixed800Lane3088End3304.checked batch

end Fixed800Lane3088End3312
