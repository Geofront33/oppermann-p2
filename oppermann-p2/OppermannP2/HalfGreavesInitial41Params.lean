import OppermannP2.HalfGreavesReducedWords

namespace OppermannP2.HalfGreaves.Reduced.Initial41

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


def row : Row := ⟨5248,5376,9,4⟩

theorem valid : ValidLow row := by constructor <;> decide

end OppermannP2.HalfGreaves.Reduced.Initial41
