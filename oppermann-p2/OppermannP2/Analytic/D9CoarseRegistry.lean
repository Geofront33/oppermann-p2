import OppermannP2.Analytic.BrunPowerRegistry
import OppermannP2.Analytic.D9CoarseCheck
import Lean

/-! The same certified power registry supplies every marked rectangle in a band. -/

namespace OppermannP2.D9CoarseProfile

open BrunBudget D9Terminal

def Method.validShape (m : Method) (i r a : ℕ) : Prop :=
  match m with
  | .early => Method.early.valid i r a
  | .direct .. | .d6 .. => True
  | .ordinary shift _ => shift ≤ r
  | .prime shift _ _ => 2 ≤ i ∧ 1 ≤ shift ∧ shift ≤ i ∧ shift ≤ 4096

instance (m : Method) (i r a : ℕ) : Decidable (m.validShape i r a) := by
  cases m <;> unfold Method.validShape <;> infer_instance

def Method.withRegistry (m : Method) (entries : Array PowerEntry) (lookup : ℤ → ℕ)
    (i r a : ℕ) : Method :=
  match m with
  | .early => .early
  | .direct .. =>
    let exponent := 8*((i:ℤ)+r)-a
    .direct (registryWord entries lookup (exponent*4)) (registryWord entries lookup (exponent*8))
  | .d6 false _ => .d6 false (registryPowers entries lookup r i r a)
  | .d6 true _ => .d6 true (registryPowers entries lookup i r i a)
  | .ordinary shift _ => .ordinary shift (registryPowers entries lookup r i shift a)
  | .prime shift _ _ =>
    .prime shift (registryPowers entries lookup i r shift a) (registryWord entries lookup (-(shift:ℤ)*4))

theorem Method.valid_with_registry {entries : Array PowerEntry}
    (checked : checkPowerRegistry entries=true) (lookup : ℤ → ℕ) {m : Method} {i r a : ℕ}
    (shape : m.validShape i r a) : (m.withRegistry entries lookup i r a).valid i r a := by
  cases m with
  | early => exact shape
  | direct =>
    have diagonal := registryWord_at_denominator (d:=8) (k:=4) checked lookup (8*((i:ℤ)+r)-a)
      (by decide) (by decide)
    have quadratic := registryWord_at_denominator (d:=4) (k:=8) checked lookup (8*((i:ℤ)+r)-a)
      (by decide) (by decide)
    have exponent : 8*((i:ℤ)+r)-a=4*(2*((i:ℤ)+r))-a := by ring
    have quadratic_bound : PowerWord (4*(2*((i:ℤ)+r))-a) 4
        (registryWord entries lookup ((8*((i:ℤ)+r)-a)*8)) := by rwa [←exponent]
    exact ⟨diagonal,quadratic_bound⟩
  | d6 onPrime _ =>
    cases onPrime
    · exact registryPowers_sound checked lookup r i r a
    · exact registryPowers_sound checked lookup i r i a
  | ordinary shift _ => exact ⟨shape,registryPowers_sound checked lookup r i shift a⟩
  | prime shift _ _ =>
    obtain ⟨meets,one,shift_le,span⟩ := shape
    have lag := registryWord_at_denominator (d:=8) (k:=4) checked lookup (-(shift:ℤ))
      (by decide) (by decide)
    exact ⟨meets,one,shift_le,span,registryPowers_sound checked lookup i r shift a,lag⟩

def Row.validShape (entry : Row) (i j a : ℕ) : Prop :=
  9 ≤ j ∧ entry.skip+entry.tail.size=lastBit j+1 ∧
    (entry.skip=0 ∨ Method.early.valid i (entry.skip-1) a) ∧
    ∀ k : Fin entry.tail.size, (entry.tail[k]).validShape i (entry.skip+k.val) a

instance (entry : Row) (i j a : ℕ) : Decidable (entry.validShape i j a) := by
  unfold Row.validShape
  infer_instance

def Row.withRegistry (entry : Row) (entries : Array PowerEntry) (lookup : ℤ → ℕ) (i a : ℕ) : Row :=
  ⟨entry.skip,Array.ofFn fun k : Fin entry.tail.size =>
    entry.tail[k].withRegistry entries lookup i (entry.skip+k.val) a⟩

theorem Row.check_with_registry {entries : Array PowerEntry} (checked : checkPowerRegistry entries=true)
    (lookup : ℤ → ℕ) {entry : Row} {i j a : ℕ} (shape : entry.validShape i j a) :
    (entry.withRegistry entries lookup i a).check i j a := by
  obtain ⟨level,count,early,tail⟩ := shape
  refine ⟨level,?_,early,?_⟩
  · simpa only [Row.withRegistry,Array.size_ofFn] using count
  · intro k
    have inside : k.val < entry.tail.size := by
      simpa only [Row.withRegistry,Array.size_ofFn] using k.isLt
    let input : Fin entry.tail.size := ⟨k.val,inside⟩
    have valid := Method.valid_with_registry checked lookup (tail input)
    have get : (entry.withRegistry entries lookup i a).tail[k] =
        entry.tail[input].withRegistry entries lookup i (entry.skip+k.val) a := by
      let f : Fin entry.tail.size → Method := fun q =>
        entry.tail[q].withRegistry entries lookup i (entry.skip+q.val) a
      have fits : k.val < (Array.ofFn f).size := k.isLt
      change (Array.ofFn f)[k.val]'fits = f input
      exact Array.getElem_ofFn (f:=f) fits
    rw [get]
    exact valid

open Lean Elab Term in
/-- Decode only the requested rectangle shapes. Each record stores its
method and shift, with all directed powers supplied by the registry. -/
elab "coarseShapeWords% " path:str first:num count:num : term => do
  let data ← IO.FS.readBinFile path.getString
  let little := fun position length =>
    (List.range length).foldl (fun word k => word+((data.get! (position+k)).toNat <<< (8*k))) 0
  unless 8 ≤ data.size do throwError "incomplete rectangle shape header"
  let rows := little 0 4
  let header := 4*(rows+2)
  let start := first.getNat
  let stop := start+count.getNat
  unless header ≤ data.size && stop ≤ rows do throwError "rectangle shape range is out of bounds"
  let mut groups : Array (Array (Array Nat)) := #[]
  for i in [start:stop] do
    let low := little (4*(i+1)) 4
    let high := little (4*(i+2)) 4
    unless low ≤ high && header+5*high ≤ data.size do throwError "invalid rectangle shape offsets"
    let words := (Array.range (high-low)).map fun k =>
      let offset := header+5*(low+k)
      #[little offset 1,little (offset+1) 4]
    groups := groups.push words
  return toExpr groups

#print axioms Method.valid_with_registry
#print axioms Row.check_with_registry

end OppermannP2.D9CoarseProfile
