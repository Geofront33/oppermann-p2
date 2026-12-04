import OppermannP2.Analytic.D9CoarseRegistry

/-! Construct the legal rectangle parameters directly from the shape and
look up only the requested rectangle's powers. -/

namespace OppermannP2.D9CoarseProfile

open Finset BrunBudget D9Terminal

def Method.legalShape (m : Method) (i r a : ℕ) : Method :=
  match m with
  | .early => if 43+2*(r+i)+2 ≤ a/4 then .early else .direct 0 0
  | .ordinary shift powers => .ordinary (min shift r) powers
  | .prime shift powers lag =>
    if 2 ≤ i then .prime (min (max shift 1) (min i 4096)) powers lag else .direct 0 0
  | method => method

theorem Method.legalShape_valid (m : Method) (i r a : ℕ) : (m.legalShape i r a).validShape i r a := by
  cases m with
  | early =>
    by_cases small : 43+2*(r+i)+2 ≤ a/4 <;> simp [Method.legalShape, Method.validShape, Method.valid, small]
  | direct => trivial
  | d6 => trivial
  | ordinary => exact min_le_right _ _
  | prime =>
    by_cases iLo : 2 ≤ i
    · simp only [Method.legalShape, ite_eq_left iLo, Method.validShape]
      refine ⟨iLo,le_min (le_max_right _ _) (le_min (by omega) (by decide)),?_,?_⟩
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    · simp [Method.legalShape, iLo, Method.validShape]

/-- Construct a certified method at a single index, using the decoder's
default shape when no entry was supplied. -/
def constructedMethod (entries : Array PowerEntry) (lookup : ℤ → ℕ)
    (decode : Array ℕ → Method) (words : Array (Array ℕ)) (skip i r a : ℕ) : Method :=
  let shape := if r < skip then .early else decode (words[r-skip]?.getD #[])
  (shape.legalShape i r a).withRegistry entries lookup i r a

theorem constructedMethod_valid {entries : Array PowerEntry} (checked : checkPowerRegistry entries=true)
    (lookup : ℤ → ℕ) (decode : Array ℕ → Method) (words : Array (Array ℕ)) (skip i r a : ℕ) :
    (constructedMethod entries lookup decode words skip i r a).valid i r a :=
  Method.valid_with_registry checked lookup (Method.legalShape_valid _ _ _ _)

#print axioms constructedMethod_valid

end OppermannP2.D9CoarseProfile
