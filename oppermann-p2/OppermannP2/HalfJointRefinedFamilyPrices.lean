import OppermannP2.HalfJointRefinedFamilyTables
import OppermannP2.HalfJointFirstRefinedPrices
import LegendreP2.JointRefinedLookup
import LegendreP2.JointStreamAffine

namespace OppermannP2.HalfJoint.RefinedFamily

open LegendreP2 FiniteSieve BuchstabRead
open LegendreP2.Joint (linear)
open LegendreP2.Joint.Packed (amount bias view)
open LegendreP2.Joint.Packed.Refined (columns represented snapshot level)
open Lean Elab Term Meta
open private quoteTree trace from OppermannP2.HalfJointFirstPrices

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option compiler.relaxedMetaCheck true

noncomputable section

def height (hi : ℕ) : ℕ := hi-336

def address (G : Geometry) (k : ℕ) : ℕ := G.offset+(k+4)/4

def raw (Y i x k : ℕ) : ℤ :=
  let c := columns i
  ((c.marked.cell x:ℤ)-bias) + linear ((Y:ℤ)-k-amount 0 x) (c.positive.cell x) (-(c.lower.cell x:ℤ))

theorem readout {i : ℕ} (bounded : i ≤ 386) (Y x k : ℕ) :
    raw Y i x k = Joint.Packed.Stream.cap (snapshot i) Y k x := by
  have data := represented i bounded
  simp only [raw,Joint.Packed.Stream.cap,Words.cell_eq,data.1,data.2.1,data.2.2,view]

def admissible (G : Geometry) (hi : ℕ) (picked price : ℕ → ℕ) (k : ℕ) : Prop :=
  picked k ≤ 372 ∧ level (picked k) ≤ k ∧ 2*level (picked k)+height hi ≤ 2*hi ∧
    raw (height hi) (picked k) (address G k) k ≤ (height hi:ℤ)*price k

instance (G : Geometry) (hi : ℕ) (picked price : ℕ → ℕ) (k : ℕ) :
    Decidable (admissible G hi picked price k) := by unfold admissible; infer_instance

def check (G : Geometry) (hi : ℕ) (picked price : ℕ → ℕ) (start length : ℕ) : Bool :=
  (List.range' start length).all (fun k => decide (admissible G hi picked price k))

theorem check_cover {G : Geometry} {hi : ℕ} {picked price : ℕ → ℕ} {start length : ℕ}
    (checked : check G hi picked price start length = true) {k : ℕ}
    (lo : start ≤ k) (upper : k < start+length) : admissible G hi picked price k :=
  of_decide_eq_true (List.all_eq_true.mp checked k (List.mem_range'_1.mpr ⟨lo,upper⟩))

theorem check_join {G : Geometry} {hi : ℕ} {picked price : ℕ → ℕ} {start left right : ℕ}
    (before : check G hi picked price start left = true)
    (after : check G hi picked price (start+left) right = true) :
    check G hi picked price start (left+right) = true := by
  unfold check at *
  rw [← List.range'_append_1,List.all_append,before,after,Bool.true_and]

private def readQuotes (filename : String) (count : ℕ) : TermElabM (Array ℕ) := do
  let some dir := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing source directory"
  let bytes ← IO.FS.readBinFile (dir / ".." / "data" / filename)
  unless bytes.size = 5*count do
    throwError "invalid refined fee data length"
  return (Array.range count).map fun i => Id.run do
    let mut value := 0
    for j in [:5] do
      value := value ||| (bytes[5*i+j]!.toNat <<< (8*j))
    return value

elab "refinedFeeQuotes% " file:str "," count:num : term => do
  let data ← readQuotes file.getString count.getNat
  return quoteTree data 0 count.getNat

elab "refinedFeeScan% " input:term "," file:str "," count:num : term => do
  let functionType ← mkArrow (Lean.mkConst ``Nat) (Lean.mkConst ``Nat)
  let f ← elabTermAndSynthesize input (some functionType)
  let data ← readQuotes file.getString count.getNat
  let length := count.getNat-768
  let mut tail : ℕ×ℕ := (0,0)
  let mut states := Array.replicate (length+1) tail
  for j in [:length] do
    let k := length-1-j
    let mx := max data[768+k]! tail.1
    tail := (mx,tail.2+Elementary.up mx (2816+k))
    states := states.set! k tail
  trace ((← getCurrNamespace) ++ `refinedPriceScan) f states 0 length

theorem word_of_scan {Y : ℕ} {f : ℕ → ℕ} {result : ℕ×ℕ} {small : ℕ}
    (scan : ScanCert (fun k => f (2816+k)) 0 (Y-2816) (0,0) result)
    (bank : BuchstabTwoCut.smallFee f (SimdReadData.flatBins 16) = small) :
    markWord 16 Y f = small+(result.2+Elementary.up (400000*result.1) ((69*22)^3)) := by
  unfold ScanCert at scan
  rw [scanFrom_zero] at scan
  simp only [markWord,BuchstabTwoCut.highFee,←SimdReadData.flatBins_eq (k:=16)
    (by decide) (by decide),bank,scan]

end
end OppermannP2.HalfJoint.RefinedFamily
