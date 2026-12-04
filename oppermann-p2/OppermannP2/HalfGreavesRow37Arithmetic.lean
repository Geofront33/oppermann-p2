import OppermannP2.HalfGreavesRow37Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


open Row37Pilot (profile)

abbrev rowIndex : Fin 1 := ⟨0, by decide⟩
noncomputable def rowCost := cost profile .eight bounds rowIndex

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37
