module

public import LegendreP2.FiniteBands

@[expose] public section

namespace LegendreP2.FiniteSieve

/-- Precompute the exact lower score once for every prime below 2²². -/
def scoreList (ps : List ℕ) := ps.map (fun p => (p,smallScore p))

/-- The cached list may be reused by all 854 rows. -/
def smallCached (t : Table) (Y z : ℕ) (scored : List (ℕ×ℕ)) :=
  (scored.map fun (p,k) => if z≤p then directCost t Y p (k+1) k else 0).sum

theorem smallCached_eq (t : Table) (Y z : ℕ) (ps : List ℕ) (hn : ps.Nodup)
    (complete : ∀ p, p∈ps ↔ p<2^22 ∧ p.Prime) :
    smallCached t Y z (scoreList ps) = smallCost t Y z := by
  have h : ps.toFinset=Nat.primesBelow (2^22) := by ext p; simp [complete,Nat.mem_primesBelow]
  unfold smallCost smallSet
  rw [←h,Finset.sum_filter,List.sum_toFinset _ hn]
  simp [smallCached,scoreList,List.map_map,Function.comp_def]

def cachedNet (e z : ℕ) (scored : List (ℕ×ℕ)) :=
  let t := row e (autoBins z)
  baseCost t e - smallCached t (Y e) z scored - tailCost t (e-2906) - squareCost Grid.Q z e

theorem cachedNet_eq (e z : ℕ) (ps : List ℕ) (hn : ps.Nodup)
    (complete : ∀ p, p∈ps ↔ p<2^22 ∧ p.Prime) :
    cachedNet e z (scoreList ps) = net e z (autoBins z) := by
  unfold cachedNet net
  dsimp only
  rw [smallCached_eq _ _ _ _ hn complete]

/-- A loop over finitely many rows; the ranked prime list is evaluated once. -/
def cachedPass (ps : List ℕ) : Bool :=
  let a := scoreList ps
  (List.range 854).all fun i =>
    let e := 4096+8*i
    decide (0<cachedNet e (2^exponent e) a)

theorem cachedPass_eq (ps : List ℕ) (hn : ps.Nodup)
    (complete : ∀ p, p∈ps ↔ p<2^22 ∧ p.Prime) : cachedPass ps = allPassed := by
  simp only [cachedPass,allPassed,passed,cachedNet_eq _ _ _ hn complete]

end LegendreP2.FiniteSieve
