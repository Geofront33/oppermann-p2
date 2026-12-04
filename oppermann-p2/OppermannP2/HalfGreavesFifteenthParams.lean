import OppermannP2.HalfGreavesReducedWords

namespace OppermannP2.HalfGreaves.Reduced.Fifteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


def row : Row := ⟨8832,8960,12,5⟩

theorem valid : Valid row := by constructor <;> decide

end OppermannP2.HalfGreaves.Reduced.Fifteenth
