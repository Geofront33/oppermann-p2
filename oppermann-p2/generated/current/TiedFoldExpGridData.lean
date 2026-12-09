import Mathlib.Data.Nat.Sqrt

/-! Integer operations for the outward exponential grid and its finite reciprocal moments. -/

namespace OppermannP2.ScoreSieveCoprime.ExpGrid

def gridScale : ℕ := 10^14
def startIndex : ℕ := 16000
def startEdge : ℕ×ℕ := (298095798675866641,298095798723538128)
def stepFactor : ℕ×ℕ := (100050012502083,100050012502084)

def advance (x : ℕ×ℕ) : ℕ×ℕ :=
  (x.1*stepFactor.1/gridScale,(x.2*stepFactor.2+gridScale-1)/gridScale)

def edge : ℕ → ℕ×ℕ
  | 0 => startEdge
  | k+1 => advance (edge k)

def bins : ℕ := 6181
def limit : ℕ := 65536
def wheel : ℕ :=
  64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230

def binFirst (a : ℕ×ℕ) : ℕ := max 4001 (a.1/gridScale+1)
def binLast (a : ℕ×ℕ) : ℕ := (advance a).2/gridScale

def survivors (a : ℕ×ℕ) : List ℕ :=
  (List.range' (binFirst a) (binLast a+1-binFirst a)).filter (fun p => decide (p.Coprime wheel))

def paidBin (a : ℕ×ℕ) : List ℕ :=
  if 2 ≤ (survivors a).length then (survivors a).filter (fun p => decide (p<limit)) else []

def sumOverBins (price : ℕ→ℕ) : ℕ → (ℕ×ℕ) → ℕ
  | 0, _ => 0
  | i+1, a => ((paidBin a).map price).sum+sumOverBins price i (advance a)


def massScale : ℕ := 10^18
def price32 (p : ℕ) : ℕ := let r := Nat.sqrt (p^3); (massScale+r-1)/r
def price94 (p : ℕ) : ℕ := let r := Nat.sqrt (Nat.sqrt (p^9)); (massScale+r-1)/r

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem ticks32 : sumOverBins price32 bins startEdge = 789666794457905 := by decide +kernel
theorem ticks94 : sumOverBins price94 bins startEdge = 493505505619 := by decide +kernel

#print axioms ticks32
#print axioms ticks94

end OppermannP2.ScoreSieveCoprime.ExpGrid
