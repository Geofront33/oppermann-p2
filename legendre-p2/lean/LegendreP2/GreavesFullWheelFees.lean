module

public import LegendreP2.GreavesWheelFar
public import LegendreP2.GreavesWheelBandData

@[expose] public section

namespace LegendreP2.Greaves.Wheel.Full
open FiniteSieve

def index (x : ℕ) := 64*Grid.Q/x

def positive (x : ℕ) : ℤ :=
  if 0 < index x ∧ index x<boundMax then (table.get (index x)).high else farPositive x
def negative (x : ℕ) : ℤ :=
  if 0 < index x ∧ index x<boundMax then -((table.get (index x)).low:ℤ) else farNegative x

def seed (xs : ℕ→ℕ) : Table := ⟨fun s=>positive (xs s), fun s=>negative (xs s)⟩

end LegendreP2.Greaves.Wheel.Full
