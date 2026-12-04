import OppermannP2.HalfTerminalFiveLimitBank

/-! Archive through the last stage used by the five-column witness tape. -/

namespace OppermannP2.HalfTerminalFive.LimitArchive

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0

noncomputable def bank : CeilingBank := fiveLimitBank% "data/handoff-2026-12-03/five/limits" 0 2429

noncomputable def limits (i : ℕ) : Limits := (bank.get i).toLimits

end OppermannP2.HalfTerminalFive.LimitArchive
