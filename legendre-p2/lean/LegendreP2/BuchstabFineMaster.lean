module

public import LegendreP2.BuchstabFineReadout
public import LegendreP2.GreavesFirstHard

@[expose] public section

namespace LegendreP2.BuchstabTwoCut.Fine
open FiniteSieve Greaves
noncomputable section

/-- Successive half-bit cutoffs use the first 576 hard cells, the eight
32-score cells and the first sixteen 64-score analytic cells. -/
def groups (i : ℕ) : List Group :=
  ((First.hard.take (min (544+16*i) 576)).map First.Descriptor.group ++
    (First.narrow.take (min (2*(i-2)) 8)).map First.Descriptor.group) ++ First.broader.take (i-6)

def master (i : ℕ) := (groups i).foldl (fun t g=>step Grid.Q First.top g t) First.baseTable

end
end LegendreP2.BuchstabTwoCut.Fine
