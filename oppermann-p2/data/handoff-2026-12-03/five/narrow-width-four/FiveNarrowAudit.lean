import FiveSharedRows146To441

open OppermannP2

example {n : ℕ} (band : InFiniteScore 28320 29504 n) : HoldsAt n :=
  FiveSharedRows146To441.holdsAt band

#print axioms FiveSharedRows146To441.holdsAt
