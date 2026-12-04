import Mathlib.Data.Int.Basic

namespace OppermannP2.HalfTerminalFive

def referenceAddress (lo k : ℕ) : ℕ := 33536-lo+(k+1)

def referenceResidual (address : ℕ) : ℤ := (33121:ℤ)-(address:ℤ)

end OppermannP2.HalfTerminalFive
