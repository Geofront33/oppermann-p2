import OppermannP2.Analytic.AdaptivePairD6Words

/-! Reconstruct the archived D6 spatial word by directed integer operations. -/

namespace OppermannP2.AdaptivePairSpatialWord

open BrunBudget AdaptivePairD6Words

abbrev height : ℕ := 1956

def rectangleAt (a : ℕ) (primeAxis : Bool) (p t rho tau : ℕ) : Option ℕ :=
  if 4*diagonalNumerator p t p a ≤ 128 ∧ positiveNumerator p t p a ≤ 128 ∧
    negativeNumerator p t p a ≤ 128 then
    some (if primeAxis then leftWord p t a rho tau else rightWord p t a rho tau)
  else none

def smaller : Option ℕ → Option ℕ → Option ℕ
  | none, y => y
  | x, none => x
  | some x, some y => some (min x y)

def prefixPriceAt (a p t rho tau : ℕ) : Option ℕ :=
  let left := (rectangleAt a true p t rho tau).map (fun w => scaleWord w 867 1000)
  smaller left (rectangleAt a false t p tau rho)

def twoBitsAt (a p t rho tau : ℕ) : Option ℕ := do
  let half := ceilDiv tau 2
  let loL := rectangleAt a true p t rho tau
  let hiL := rectangleAt a true p (t+1) rho half
  let loR := rectangleAt a false t p tau rho
  let hiR := rectangleAt a false (t+1) p half rho
  let lo ← smaller loL loR
  let hi ← smaller hiL hiR
  let bothL := do
    let lo ← loL
    let hi ← hiL
    some (scaleWord (lo+hi) (72*867) 100000)
  let bothR := do
    let lo ← loR
    let hi ← hiR
    some (scaleWord (lo+hi) 72 100)
  smaller (some (lo+hi)) (smaller bothL bothR)

def tailCostAt (a p q level : ℕ) (support : ℕ → ℕ) : List ℕ → Option ℕ
  | [] => some 0
  | k::ks => do
    let rest ← tailCostAt a p q level support ks
    let density := support k
    if density = 0 then some rest else
      let priced ← twoBitsAt a p (q+level/4-k) (primeWord p) (productWord (primeWord q) density)
      some (priced+rest)

def spatialAt (a p q level : ℕ) (support : ℕ → ℕ) : Option ℕ := do
  let pref ← prefixPriceAt a p (q+level/4-15) (primeWord p) (primeWord q)
  let tail ← tailCostAt a p q level support (List.Ico 1 16)
  some (productWord (fractionWord (62*190) 100) (scaleWord pref 7 2+tail))

abbrev rectangle := rectangleAt height
abbrev prefixPrice := prefixPriceAt height
abbrev twoBits := twoBitsAt height
abbrev tailCost := tailCostAt height
abbrev spatial := spatialAt height

end OppermannP2.AdaptivePairSpatialWord
