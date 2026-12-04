import OppermannP2.HalfTablePacked
import LegendreP2.ProofNumeral

/-! Chunked kernel replay for the packed D3 table. Elaboration may compute
candidate checkpoint values. Each equality is checked by kernel conversion,
and the final proof combines the consecutive equalities. -/

namespace OppermannP2.HalfTable.Packed
open LegendreP2
open Lean Meta Elab Command

private theorem runSmall_append (K top start a b : ℕ) (w : Rows) :
    runSmall K top start (a + b) w =
      (runSmall K top start a w).bind (runSmall K top (start + a) b) := by
  induction b with
  | zero => simp [runSmall]
  | succ b ih =>
    rw [Nat.add_succ, runSmall.eq_2, ih, Option.bind_assoc]
    congr 1
    funext x
    rw [runSmall.eq_2]
    simp only [Nat.add_assoc]

private theorem runWide_append (K start a b : ℕ) (w : Rows) :
    runWide K start (a + b) w =
      (runWide K start a w).bind (runWide K (start + a) b) := by
  induction b with
  | zero => simp [runWide]
  | succ b ih =>
    rw [Nat.add_succ, runWide.eq_2, ih, Option.bind_assoc]
    congr 1
    funext x
    rw [runWide.eq_2, Nat.add_assoc start a b]

theorem runSmall_join (K top start a b : ℕ) (w x y : Rows)
    (h₁ : runSmall K top start a w = some x)
    (h₂ : runSmall K top (start + a) b x = some y) :
    runSmall K top start (a + b) w = some y := by
  simpa only [runSmall_append, h₁, Option.bind_some] using h₂

theorem runWide_join (K start a b : ℕ) (w x y : Rows)
    (h₁ : runWide K start a w = some x)
    (h₂ : runWide K (start + a) b x = some y) :
    runWide K start (a + b) w = some y := by
  simpa only [runWide_append, h₁, Option.bind_some] using h₂

theorem replay_join (K master steps first : ℕ) (w x y : Rows)
    (h₁ : seed K master first = some w)
    (h₂ : runSmall K CompletePrimes.limit 56 296 w = some x)
    (h₃ : runWide K 88 steps x = some y) :
    replay K master steps first = some y := by
  simp only [replay, h₁, h₂, h₃, Option.bind_some]

open LegendreP2.FiniteSieve.SimdWords (radix)

/-- Check a seed slice at its original address and concatenate the resulting
integer to the left of a previously checked slice. -/
theorem pack_join (f : ℕ → ℕ) (start a b x y : ℕ)
    (h₁ : pack f start a = some x) (h₂ : pack f (start + a) b = some y) :
    pack f start (a + b) = some (x + radix ^ a * y) := by
  induction a generalizing start x with
  | zero =>
    obtain rfl : x = 0 := by simpa [pack] using h₁.symm
    simpa using h₂
  | succ a ih =>
    simp only [pack, bind, Option.bind_eq_some_iff] at h₁
    obtain ⟨t, ht, last⟩ := h₁
    by_cases fit : f start < radix
    · have eq : f start + radix * t = x := by simpa only [ite_eq_left fit, Option.some.injEq] using last
      subst x
      have next : pack f (start + 1 + a) b = some y := by
        rw [show start + 1 + a = start + (a + 1) by omega]
        exact h₂
      have joined := ih (start + 1) t ht next
      rw [Nat.succ_add, pack.eq_2]
      simp only [bind, joined, Option.bind_some, ite_eq_left fit, Option.some.injEq, pow_succ]
      ring
    · simp only [ite_eq_right fit, reduceCtorEq] at last

theorem seed_join (K master first lo hi : ℕ)
    (hlo : pack (fun s => HalfWheelShortcut.seedError false master (first + s)) 0 K = some lo)
    (hhi : pack (fun s => HalfWheelShortcut.seedError true master (first + s)) 0 K = some hi) :
    seed K master first = some (lo, hi) := by
  simp only [seed, bind, pure, hlo, hhi, Option.bind_some]

private def pairExpr (w : Rows) : Expr :=
  let nat := mkConst ``Nat
  let word := fun n => ProofNumeral.encodeWith n 2048 ProofNumeral.fingerprintedLeaf
  mkApp4 (mkConst ``Prod.mk [.zero, .zero]) nat nat (word w.1) (word w.2)

private def declareRow (name : Name) (w : Rows) : TermElabM Expr := do
  addDecl (forceExpose := true) (.defnDecl {
    name, type := mkConst ``Rows, value := pairExpr w, levelParams := [],
    hints := .regular 1, safety := .safe })
  return mkConst name

private def declareCheck (name : Name) (lhs rhs proof : Expr) : TermElabM Expr := do
  addDecl (.thmDecl {name, type := ← mkEq lhs rhs, value := proof, levelParams := []})
  return mkConst name

private def someRow (row : Expr) : Expr :=
  mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Rows) row

private def someNat (word : Expr) : Expr :=
  mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Nat) word

private def declareWord (name : Name) (value : ℕ) : TermElabM Expr := do
  addDecl (forceExpose := true) (.defnDecl {
    name, type := mkConst ``Nat,
    value := ProofNumeral.encodeWith value 2048 ProofNumeral.fingerprintedLeaf,
    levelParams := [], hints := .regular 1, safety := .safe })
  return mkConst name

private partial def checkSeedSegment (f : ℕ → ℕ) (fExpr : Expr) (start count : ℕ)
    (ns : Name) : TermElabM (ℕ × Expr × Expr) := do
  let N := mkRawNatLit
  let run := fun a b => mkApp3 (mkConst ``pack) fExpr (N a) (N b)
  if count ≤ 64 then
    let some value := pack f start count | throwError "seed overflow at slice {start}, length {count}"
    let row ← declareWord (Name.str ns "word") value
    let checked ← declareCheck (Name.str ns "checked") (run start count) (someNat row)
      (← mkEqRefl (someNat row))
    return (value, row, checked)
  else
    let leftCount := count / 2
    let rightCount := count - leftCount
    let (left, leftWord, leftChecked) ← checkSeedSegment f fExpr start leftCount (Name.str ns "lo")
    let (right, rightWord, rightChecked) ← checkSeedSegment f fExpr (start + leftCount) rightCount
      (Name.str ns "hi")
    let value := left + radix ^ leftCount * right
    let row ← declareWord (Name.str ns "word") value
    let proof := mkAppN (mkConst ``pack_join)
      #[fExpr, N start, N leftCount, N rightCount, leftWord, rightWord, leftChecked, rightChecked]
    let checked ← declareCheck (Name.str ns "checked") (run start count) (someNat row) proof
    return (value, row, checked)

private def checkSeedLane (K master first : ℕ) (upper : Bool) (ns : Name) :
    TermElabM (ℕ × Expr × Expr) := do
  let N := mkRawNatLit
  let bool := mkConst (if upper then ``true else ``false)
  let f := fun s => HalfWheelShortcut.seedError upper master (first + s)
  let fExpr := mkLambda (Name.mkSimple "s") .default (mkConst ``Nat)
    (mkApp3 (mkConst ``HalfWheelShortcut.seedError) bool (N master)
      (mkApp2 (mkConst ``Nat.add) (N first) (.bvar 0)))
  checkSeedSegment f fExpr 0 K ns

private def declareSeed (K master first : ℕ) (ns : Name) : TermElabM (Rows × Expr × Expr) := do
  let N := mkRawNatLit
  let (lo, loWord, loCheck) ← checkSeedLane K master first false (Name.str ns "lowerSeed")
  let (hi, hiWord, hiCheck) ← checkSeedLane K master first true (Name.str ns "upperSeed")
  let value := (lo, hi)
  let row ← declareRow (Name.str ns "seedRow") value
  let run := mkApp3 (mkConst ``seed) (N K) (N master) (N first)
  let checked ← declareCheck (Name.str ns "seedChecked") run (someRow row)
    (mkAppN (mkConst ``seed_join) #[N K, N master, N first, loWord, hiWord, loCheck, hiCheck])
  return (value, row, checked)

/-- Check the wheel seed separately, in slices of 64 physical addresses. -/
elab "checkPackedSeed% " width:num ", " master:num ", " first:num : command => liftTermElabM do
  discard <| declareSeed width.getNat master.getNat first.getNat (← getCurrNamespace)

initialize registerTraceClass `Oppermann.packedD3

private def checkD3Rows (K master first steps stride : ℕ) (seedValue : Rows)
    (seedRow seedChecked : Expr) : TermElabM Unit := do
  unless 0 < K && 0 < stride do throwError "width and stride must be positive"
  let ns ← getCurrNamespace
  let nm := fun s : String => Name.str ns s
  let N := mkRawNatLit
  let small := fun a k row =>
    mkApp5 (mkConst ``runSmall) (N K) (mkConst ``CompletePrimes.limit) (N a) (N k) row
  let wide := fun a k row => mkApp4 (mkConst ``runWide) (N K) (N a) (N k) row
  let mut r := seedRow
  let mut w := seedValue
  let mut done := 0
  let mut smallChecked ← mkEqRefl (someRow seedRow)
  while done < 296 do
    let count := min stride (296 - done)
    let last := done + count
    let some next := runSmall K CompletePrimes.limit (56 + done) count w
      | throwError "packed overflow at small checkpoint {last}"
    let nextRow ← declareRow (nm s!"smallRow{last}") next
    let check ← declareCheck (nm s!"smallStep{last}") (small (56 + done) count r) (someRow nextRow)
      (← mkEqRefl (someRow nextRow))
    let chain := mkAppN (mkConst ``runSmall_join)
      #[N K, mkConst ``CompletePrimes.limit, N 56, N done, N count, seedRow, r, nextRow, smallChecked, check]
    smallChecked ← declareCheck (nm s!"smallChecked{last}") (small 56 last seedRow) (someRow nextRow) chain
    trace[Oppermann.packedD3] "Checked small block endpoint {56 + last}."
    done := last
    r := nextRow
    w := next
  let smallRow := r
  done := 0
  let mut wideChecked ← mkEqRefl (someRow smallRow)
  while done < steps do
    let count := min stride (steps - done)
    let last := done + count
    let some next := runWide K (88 + done) count w | throwError "packed overflow at wide checkpoint {last}"
    let nextRow ← declareRow (nm s!"wideRow{last}") next
    let check ← declareCheck (nm s!"wideStep{last}") (wide (88 + done) count r) (someRow nextRow)
      (← mkEqRefl (someRow nextRow))
    let chain := mkAppN (mkConst ``runWide_join)
      #[N K, N 88, N done, N count, smallRow, r, nextRow, wideChecked, check]
    wideChecked ← declareCheck (nm s!"wideChecked{last}") (wide 88 last smallRow) (someRow nextRow) chain
    trace[Oppermann.packedD3] "Checked wide block endpoint {88 + last}."
    done := last
    r := nextRow
    w := next
  let row ← declareRow (nm "output") w
  let replayCall := mkApp4 (mkConst ``replay) (N K) (N master) (N steps) (N first)
  let proof := mkAppN (mkConst ``replay_join)
    #[N K, N master, N steps, N first, seedRow, smallRow, r, seedChecked, smallChecked, wideChecked]
  discard <| declareCheck (nm "replay_checked") replayCall (someRow row) proof

/-- Propose checkpoint words with the evaluator, then submit each consecutive
block to kernel conversion. Width and offsets are the physical D3 addresses. -/
elab "checkPackedD3% " width:num ", " master:num ", " first:num ", " steps:num ", " stride:num :
    command => liftTermElabM do
  let (seedValue, seedRow, seedChecked) ← declareSeed width.getNat master.getNat first.getNat
    (← getCurrNamespace)
  trace[Oppermann.packedD3] "Checked the wheel seed at {width.getNat} addresses."
  checkD3Rows width.getNat master.getNat first.getNat steps.getNat stride.getNat
    seedValue seedRow seedChecked

/-- Restart from a named seed and its independently checked equality. -/
elab "checkPackedD3FromSeed% " width:num ", " master:num ", " first:num ", " steps:num ", " stride:num
    ", " row:term ", " checked:term : command => liftTermElabM do
  let N := mkRawNatLit
  let seedRow ← Term.elabTermAndSynthesize row (mkConst ``Rows)
  let seedCall := mkApp3 (mkConst ``seed) (N width.getNat) (N master.getNat) (N first.getNat)
  let seedChecked ← Term.elabTermAndSynthesize checked (← mkEq seedCall (someRow seedRow))
  -- Recreate the candidate rather than compiling the large stored expression.
  let candidate (upper : Bool) : Nat := Id.run do
    let mut word := 0
    for j in [:width.getNat] do
      let address := first.getNat + (width.getNat - (j+1))
      let digit := HalfWheelShortcut.seedError upper master.getNat address
      word := digit + radix * word
    return word
  let seedValue := (candidate false, candidate true)
  checkD3Rows width.getNat master.getNat first.getNat steps.getNat stride.getNat
    seedValue seedRow seedChecked

end OppermannP2.HalfTable.Packed
