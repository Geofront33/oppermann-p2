module

public import LegendreP2.GreavesWheelBands
public import LegendreP2.GreavesWheelInputs
public import LegendreP2.Grid

@[expose] public section

namespace LegendreP2.Greaves.Wheel.Full
open Lean Elab Term
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def boundMax : ℕ := 295680
def far : Band :=
  ⟨Grid.Q*(16*480*2310^2-19545600)/(16*2310^3),
    Elementary.up (Grid.Q*(16*480*2310^2+19515360)) (16*2310^3)⟩

theorem checked_join (a b k : ℕ) (t s : Bands)
    (shape : decide (a<k ∧ k≤b)=true) (edge : decide ((t.get (k-1)).covers (s.get k))=true)
    (hl : t.check Grid.Q lower upper a (k-1)=true) (hr : s.check Grid.Q lower upper k b=true) :
    (Bands.split k t s).check Grid.Q lower upper a b=true := by
  simp only [Bands.check,shape,edge,hl,hr,Bool.true_and]

end LegendreP2.Greaves.Wheel.Full
