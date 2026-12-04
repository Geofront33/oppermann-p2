import OppermannP2.HalfGreavesReducedWords

namespace OppermannP2.HalfGreaves.Reduced.Twelfth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


def row : Row := ⟨8448,8576,12,4⟩

theorem valid : Valid row := by constructor <;> decide

end OppermannP2.HalfGreaves.Reduced.Twelfth
