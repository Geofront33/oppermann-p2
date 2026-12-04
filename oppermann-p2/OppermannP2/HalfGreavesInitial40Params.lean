import OppermannP2.HalfGreavesReducedWords

namespace OppermannP2.HalfGreaves.Reduced.Initial40

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


def row : Row := ⟨5120,5248,9,4⟩

theorem valid : ValidLow row := by constructor <;> decide

end OppermannP2.HalfGreaves.Reduced.Initial40
