import OppermannP2.Analytic.D9CoarseEarlyPrefix

/-! Pack the shape words of each mark into a numeral so that the kernel can
retrieve each method directly with a shift. -/

namespace OppermannP2.D9CoarseProfile

open BrunBudget

private def defaultPowers : Powers := ⟨0,0,0,0⟩

def unpackShape (packed index : ℕ) : Method :=
  let word := packed >>> (40*index)
  let shift := (word >>> 8) % 2^32
  match word % 256 with
  | 0 => .direct 0 0
  | 1 => .d6 false defaultPowers
  | 2 => .d6 true defaultPowers
  | 3 => .ordinary shift defaultPowers
  | _ => .prime shift defaultPowers 0

def packedMethodAt (entries : Array PowerEntry) (lookup : ℤ → ℕ) (packed skip i r a : ℕ) : Method :=
  let shape := if r < skip then Method.early else unpackShape packed (r-skip)
  (shape.legalShape i r a).withRegistry entries lookup i r a

theorem packedMethodAt_valid {entries : Array PowerEntry} (checked : checkPowerRegistry entries=true)
    (lookup : ℤ → ℕ) (packed skip i r a : ℕ) : (packedMethodAt entries lookup packed skip i r a).valid i r a :=
  Method.valid_with_registry checked lookup (Method.legalShape_valid _ _ _ _)

theorem packedMethodAt_early {entries : Array PowerEntry} {lookup : ℤ → ℕ}
    {packed skip i r height : ℕ} (inside : r < skip) (fits : skip ≤ (height-1)/2+1-(i+22)) :
    packedMethodAt entries lookup packed skip i r (4*height)=.early := by
  have bound : 43+2*(r+i)+2 ≤ height := by omega
  simp [packedMethodAt,inside,Method.legalShape,bound,Method.withRegistry]

open Lean Elab Term in
elab "packedShapeRows% " path:str first:num count:num : term => do
  let data ← IO.FS.readBinFile path.getString
  let little := fun pos bytes =>
    (List.range bytes).foldl (fun value k => value+((data.get! (pos+k)).toNat <<< (8*k))) 0
  let start := first.getNat
  let stop := start+count.getNat
  unless 8 ≤ data.size do throwError "incomplete rectangle shape header"
  let rows := little 0 4
  let header := 4*(rows+2)
  unless stop ≤ rows && header ≤ data.size do throwError "rectangle shapes out of range"
  let mut packed : Array Nat := #[]
  for i in [start:stop] do
    let low := little (4*(i+1)) 4
    let high := little (4*(i+2)) 4
    unless low ≤ high && header+5*high ≤ data.size do throwError "invalid rectangle shape offsets"
    let word := (List.range (high-low)).foldl (fun w k =>
      w + (little (header+5*(low+k)) 5 <<< (40*k))) 0
    packed := packed.push word
  return toExpr packed

#print axioms packedMethodAt_valid
#print axioms packedMethodAt_early

end OppermannP2.D9CoarseProfile
