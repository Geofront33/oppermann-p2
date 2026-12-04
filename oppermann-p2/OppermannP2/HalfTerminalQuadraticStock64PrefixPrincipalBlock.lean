import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalScan

/-! Assemble checked score pages into one physical prefix coefficient certificate. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open Lean Elab Term

set_option Elab.async false

structure PrincipalBlock (first count : ℕ) where
  hard : ℕ
  intercept : ℕ
  hard_checked : scanPrincipal true first count = hard
  intercept_checked : scanPrincipal false first count = intercept
  low_positive : ∀ j, first ≤ j → j < first+count → j < 1216 → prefixPositive (principalScore j) = true

def PrincipalBlock.append {first left right : ℕ} (a : PrincipalBlock first left)
    (b : PrincipalBlock (first+left) right) : PrincipalBlock first (left+right) where
  hard := a.hard+b.hard
  intercept := a.intercept+b.intercept
  hard_checked := by rw [scanPrincipal_append, a.hard_checked, b.hard_checked]
  intercept_checked := by rw [scanPrincipal_append, a.intercept_checked, b.intercept_checked]
  low_positive := by
    intro j lower upper small
    by_cases early : j < first+left
    · exact a.low_positive j lower early small
    · exact b.low_positive j (by omega) (by omega) small

theorem low_positive_of_page {first count : ℕ}
    (checked : (List.range' first (min count (1216-first))).all
      (fun j => prefixPositive (principalScore j)) = true) :
    ∀ j, first ≤ j → j < first+count → j < 1216 → prefixPositive (principalScore j) = true := by
  intro j lower upper small
  have within : j < first+min count (1216-first) := by omega
  exact List.all_eq_true.mp checked j (List.mem_range'_1.mpr ⟨lower, within⟩)

private def readPageWord (bytes : ByteArray) (first : ℕ) : ℕ := Id.run do
  let mut value := 0
  for i in [:99*32] do
    value := value + (bytes[first+i]!.toNat <<< (8*i))
  return value

elab "principalPageWords%" : term => do
  let some source := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing stock prefix certificate directory"
  let file := source / "../data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/affine-path-scout/stock64/head-affine192/prefix-principal-pages.bin"
  let bytes ← IO.FS.readBinFile file
  unless bytes.size == 30*2*99*32 do throwError "incorrect packed prefix coefficient tape length"
  let mut cells := #[]
  for i in [:30] do
    let left := mkRawNatLit (readPageWord bytes (i*2*99*32))
    let right := mkRawNatLit (readPageWord bytes ((i*2+1)*99*32))
    cells := cells.push (← Meta.mkAppM ``Prod.mk #[left,right])
  Meta.mkArrayLit (← Meta.mkAppM ``Prod #[mkConst ``Nat,mkConst ``Nat]) cells.toList

def principalPageWords : Array (ℕ × ℕ) := principalPageWords%

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
