import OppermannP2.Analytic.D9RunReceipts
import Lean

/-! Concatenate checked runs to cover the entire modulus axis. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget D9Terminal
open BrunMarkedAdapter (sieveSign)
open HighMarkedRosser (upperModuli weight)
open HalfTable (halfTableVolume)
open LegendreP2.DyadicBlockMachine.PriceWords (supportWord)
open LegendreP2.DyadicPrimeMass (Theta4)
open private D9Terminal.unitWeight from OppermannP2.Analytic.D9TerminalSpatial

def RunReceipt.checkedRow (entries : Array PowerEntry) (lookup : ℤ→ℕ) (profile : ℕ→ℕ→ℕ)
    (i a j : ℕ) : List RunReceipt → ℕ → Prop
  | [], first => first=lastBit j+1
  | head::tail, first => head.start=first ∧ head.checked entries lookup profile i a j ∧
      checkedRow entries lookup profile i a j tail head.stop

instance RunReceipt.checkedRowDecidable (entries : Array PowerEntry) (lookup : ℤ→ℕ) (profile : ℕ→ℕ→ℕ)
    (i a j : ℕ) : (receipts : List RunReceipt) → (first : ℕ) → Decidable (checkedRow entries lookup profile i a j receipts first)
  | [], first => inferInstanceAs (Decidable (first=lastBit j+1))
  | head::tail, first => by
    letI := checkedRowDecidable entries lookup profile i a j tail head.stop
    simp only [checkedRow]
    infer_instance

def RunReceipt.spatialWord (anchor : Anchor) (i : ℕ) (receipts : List RunReceipt) : ℕ :=
  productWord (markWord anchor i) (productWord (normalizationWord anchor) (receipts.map RunReceipt.debit).sum)

theorem RunReceipt.checkedRow_sound {entries : Array PowerEntry} (registry : checkPowerRegistry entries=true)
    (lookup : ℤ→ℕ) (profile : ℕ→ℕ→ℕ) {anchor : Anchor} {i a j n A : ℕ}
    {receipts : List RunReceipt} {first : ℕ} (check : checkedRow entries lookup profile i a j receipts first)
    (theta : Theta4) (wide : 160 ≤ anchor.cutoff) (hi : i∈anchor.bits) (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^a≤(n^2+2*n)^4)
    (densities : ∀ r<lastBit j+1, ((moduliInBit anchor j r).card:ℝ) ≤
      value (supportWord profile ((j+3)/4) j r)*(2:ℝ)^r) :
    (∑ r∈Ico first (lastBit j+1), |halfTentRectangle n A (moduliInBit anchor j r)
      (primesInBit anchor i) sieveSign (D9Terminal.unitWeight anchor i)|/sqrt ((n:ℝ)^2+2*n)) ≤
        value (receipts.map RunReceipt.debit).sum := by
  let loss (r : ℕ) := |halfTentRectangle n A (moduliInBit anchor j r)
    (primesInBit anchor i) sieveSign (D9Terminal.unitWeight anchor i)|/sqrt ((n:ℝ)^2+2*n)
  change (∑ r∈Ico first (lastBit j+1),loss r) ≤ _
  induction receipts generalizing first with
  | nil =>
    have eq : first=lastBit j+1 := check
    simp [eq,value]
  | cons head tail ih =>
    obtain ⟨aligned,valid,rest⟩ := check
    have cap : head.stop ≤ lastBit j+1 := valid.2.1
    have left := RunReceipt.sound registry lookup profile valid theta wide hi hn side height (fun r hr =>
      densities r ((mem_Ico.mp hr).2.trans_le cap))
    change (∑ r∈Ico head.start head.stop,loss r) ≤ value head.debit at left
    have right := ih rest
    have leStop : head.start ≤ head.stop := Nat.le_add_right _ _
    rw [←aligned, ←sum_Ico_consecutive loss leStop cap]
    exact (add_le_add left right).trans_eq (by simp [value,add_div])

theorem RunReceipt.spatialWord_sound {entries : Array PowerEntry} (registry : checkPowerRegistry entries=true)
    (lookup : ℤ→ℕ) (profile : ℕ→ℕ→ℕ) {anchor : Anchor} {i a j n A : ℕ} {receipts : List RunReceipt}
    (check : checkedRow entries lookup profile i a j receipts 0)
    (theta : Theta4) (wide : 160 ≤ anchor.cutoff) (hi : i∈anchor.bits) (validLevel : 9 ≤ j)
    (hn : 1999 ≤ n) (side : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^a≤(n^2+2*n)^4)
    (densities : ∀ r<lastBit j+1, ((moduliInBit anchor j r).card:ℝ) ≤
      value (supportWord profile ((j+3)/4) j r)*(2:ℝ)^r) :
    |halfTentRectangle n A (upperModuli anchor.cutoff j) (primesInBit anchor i) sieveSign (weight anchor.mark)| ≤
      value (spatialWord anchor i receipts)*halfTableVolume n anchor.cutoff := by
  apply marked_sound_of_total theta wide hn hi validLevel
  have interval : Icc 0 (lastBit j)=Ico 0 (lastBit j+1) := by
    ext r
    simp only [mem_Icc,mem_Ico]
    omega
  rw [interval]
  exact checkedRow_sound registry lookup profile check theta wide hi hn side height densities

open Lean Elab Term in
/-- Read the directed shapes and root certificates for a block of marked bits. -/
elab "runRows% " path:str first:num count:num : term => do
  let start := first.getNat
  let stop := start+count.getNat
  let mut rows : Array (Array (Array Nat)) := Array.replicate (stop-start) #[]
  for line in (←IO.FS.readFile path.getString).splitOn "\n" do
    if line.isEmpty then continue
    let words ← (line.splitOn " ").mapM fun word =>
      match word.toNat? with
      | some x => pure x
      | none => throwError "invalid run receipt word"
    let some i := words[0]? | throwError "missing marked bit in run receipt"
    if start ≤ i && i < stop then
      let raw := words.drop 1 |>.toArray
      unless raw.size=11 do throwError "invalid run receipt length"
      rows := rows.modify (i-start) (·.push raw)
  return toExpr rows

/-- Each receipts's words are proposals, checked by `checkedRow` before use. -/
def RunReceipt.decode (w : Array ℕ) : RunReceipt :=
  let word (i : ℕ) := w[i]?.getD 0
  ⟨word 0,word 1,word 2,word 3,word 4,word 5,⟨word 6,word 7,word 8,word 9,word 10⟩⟩

#print axioms RunReceipt.spatialWord_sound

end OppermannP2.D9CoarseProfile
