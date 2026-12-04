import OppermannP2.HalfGreavesReducedWords

namespace OppermannP2.HalfGreaves.Reduced.Tenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


def row : Row := ⟨8192,8320,12,3⟩

theorem valid : Valid row := by constructor <;> decide

end OppermannP2.HalfGreaves.Reduced.Tenth
