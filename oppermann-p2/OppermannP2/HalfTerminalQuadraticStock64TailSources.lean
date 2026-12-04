import OppermannP2.HalfTerminalQuadraticStock64TailBudget

/-! Check that each stock64 tail line uses an archived ordinary route or the seed. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open Lean Elab Term
open Rebate800Initial (initial ordinaryReplay)
open Rebate800Routes (Run)
open Rebate800WideRows (WideRead WideCoveredStages)
open Rebate800FeeData (commonTailCap)
open private treeExpr from OppermannP2.HalfTerminalQuadraticSharedMomentVerified

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

private def little (bytes : ByteArray) (offset length : ℕ) : ℕ :=
  (List.range length).foldl (fun word i => word+(bytes[offset+i]!.toNat <<< (8*i))) 0

private def routeArchive : System.FilePath :=
  "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two"

/-- Pack fixed-width records as eight-byte lanes with the existing word tree loader. -/
elab "stockTailSourceTree%" routes:ident : term => do
  let stride := if routes.getId == `route then 6 else 4
  let count := if routes.getId == `route then 2456 else 22238
  let path := if routes.getId == `route then routeArchive / "common-tail-runs.bin"
    else routeArchive / "affine-path-scout/stock64/tail-sources.bin"
  let raw ← IO.FS.readBinFile path
  unless raw.size = stride*count do throwError "incorrect stock64 source map dimensions"
  let mut bytes := ByteArray.empty
  let mut lower := 0
  for i in [:count] do
    let offset := i*stride
    if routes.getId == `route then
      bytes := bytes.push (UInt8.ofNat lower) |>.push (UInt8.ofNat (lower >>> 8))
      lower := little raw offset 2
    for j in [:stride] do
      bytes := bytes.push raw[offset+j]!
    if routes.getId != `route then
      for _ in [:4] do bytes := bytes.push 0
  for _ in [:80*((count+9)/10)-bytes.size] do bytes := bytes.push 0
  return treeExpr bytes 0 ((count+9)/10)

private def packedRoutes : WordTree := stockTailSourceTree% route
private def packedSources : WordTree := stockTailSourceTree% source

private def halfword (tree : WordTree) (index field : ℕ) : ℕ :=
  (tree.lookup (index/10) >>> (64*(index%10)+16*field)) &&& (2^16-1)

private def routeAt (i : ℕ) : Run :=
  ⟨⟨halfword packedRoutes i 0, halfword packedRoutes i 1, halfword packedRoutes i 2⟩,
    halfword packedRoutes i 3⟩

private def routeFields (run : Run) : ℕ × ℕ × ℕ × ℕ :=
  (run.bounds.lower, run.bounds.upper, run.bounds.stage, run.offset)

private theorem packedRoutes_exact :
    ((List.range 2456).map fun i => routeFields (routeAt i)) =
      Rebate800OrdinaryTwoRoutes.runs.map routeFields := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem routeAt_mem {i : ℕ} (fit : i<2456) : routeAt i∈Rebate800OrdinaryTwoRoutes.runs := by
  have found : routeFields (routeAt i)∈(List.range 2456).map (fun i => routeFields (routeAt i)) :=
    List.mem_map.mpr ⟨i,List.mem_range.mpr fit,rfl⟩
  rw [packedRoutes_exact] at found
  obtain ⟨run, used, equal⟩ := List.mem_map.mp found
  have shape : routeAt i=run := by
    generalize routeAt i = target at equal ⊢
    rcases target with ⟨⟨lower,upper,stage⟩,offset⟩
    rcases run with ⟨⟨lower',upper',stage'⟩,offset'⟩
    simp only [routeFields, Prod.mk.injEq] at equal
    rcases equal with ⟨rfl,rfl,rfl,rfl⟩
    rfl
  exact shape.symm ▸ used

private def sourceIndex (q : ℕ) : ℕ := halfword packedSources (q-10950) 0
private def sourceCell (q : ℕ) : ℕ := halfword packedSources (q-10950) 1

private def SeedSource (q : ℕ) : Prop :=
  tailStage q=0 ∧
    initial.hard.pos (tailLine q).address = (tailLine q).hard ∧
    initial.marks 0 (tailLine q).address true ≤ (tailLine q).mark

private def OldSource (q : ℕ) (run : Run) (j : ℕ) : Prop :=
  tailStage q≠0 ∧ run.bounds.stage=tailStage q ∧ run.bounds.lower≤j ∧ j<run.bounds.upper ∧
    (tailLine q).address=10435+j+run.offset ∧
    commonTailCap 25000 j (tailLine q).hard - ((1+run.offset:ℕ):ℤ)*(tailLine q).hard ≤
      (tailLine q).mark

private noncomputable instance (q : ℕ) : Decidable (SeedSource q) := by
  unfold SeedSource
  infer_instance

private instance (q : ℕ) (run : Run) (j : ℕ) : Decidable (OldSource q run j) := by
  unfold OldSource
  infer_instance

private noncomputable def sourceCheck (index : ℕ) : Bool :=
  let q := 10950+index
  let route := sourceIndex q
  decide ((tailLine q).address ≤ terminalHigh) &&
    if route=65535 then decide (SeedSource q)
    else decide (route<2456 ∧ OldSource q (routeAt route) (sourceCell q))

private theorem checkedBlock (i : ℕ) (live : i < 44) :
    ((List.range' (512*i) (min 512 (22238-512*i))).all sourceCheck) = true := by
  interval_cases i <;> decide +kernel

private theorem checkedSource {q : ℕ} (left : 10950 ≤ q) (right : q < 33188) :
    sourceCheck (q-10950) = true := by
  let index := q-10950
  have number : index/512 < 44 := by dsimp [index]; omega
  have listed : index ∈ List.range' (512*(index/512)) (min 512 (22238-512*(index/512))) := by
    apply List.mem_range'_1.mpr
    have bound : index < 22238 := by dsimp [index]; omega
    have starts := Nat.div_mul_le_self index 512
    have total := Nat.mod_add_div index 512
    have remainder := Nat.mod_lt index (by decide : 0<512)
    omega
  exact List.all_eq_true.mp (checkedBlock (index/512) number) index listed

theorem tail_source {q : ℕ} (left : 10950 ≤ q) (right : q < 33188) :
    (tailLine q).address ≤ terminalHigh ∧
      (SeedSource q ∨ ∃ run∈Rebate800OrdinaryTwoRoutes.runs, ∃ j, OldSource q run j) := by
  have receipt := checkedSource left right
  have original : 10950+(q-10950)=q := by omega
  simp only [sourceCheck, original, Bool.and_eq_true, decide_eq_true_eq] at receipt
  refine ⟨receipt.1, ?_⟩
  have found := receipt.2
  split at found
  · exact Or.inl (of_decide_eq_true found)
  · obtain ⟨fit, source⟩ := of_decide_eq_true found
    exact Or.inr ⟨_,routeAt_mem fit,_,source⟩

/-- The remaining data obligation is exact hard agreement from the stock replay. -/
def TailHardReadouts : Prop :=
  ∀ q, 10950≤q → q<33188 → tailStage q≠0 →
    (ordinaryReplay (tailStage q)).hard.pos (tailLine q).address=(tailLine q).hard

theorem tail_read_of_hard {n A : ℕ} {i : Fin 99} {k : ℕ}
    (stages : WideCoveredStages 25000 0 2337) (hard : TailHardReadouts)
    (band : InFiniteScore (rowAt i).lo (rowAt i).hi n) (side : A=n^2 ∨ A=n*(n+1))
    (late : tailStart≤k) (live : k<(rowAt i).hi-400) :
    WideRead n A (rowAt i).lo (rowAt i).hi k (tailFee i k) := by
  obtain ⟨lo, order, upper, span, _⟩ := rowAt_bounds i
  have leftLimit : ∀ a : Fin 99, (rowAt a).lo ≤ 31292 := by decide +kernel
  let q := feeAddress (rowAt i).lo k 0
  have left : 10950≤q := by have := leftLimit i; dsimp [q,feeAddress,tailStart] at *; omega
  have right : q<33188 := by dsimp [q,feeAddress]; omega
  obtain ⟨readable, seed | ⟨run, used, j, old⟩⟩ := tail_source left right
  · obtain ⟨_, slope, mark⟩ := seed
    rw [tailFee_live i live]
    exact StockTailAffine.read_of_seed band lo (by omega) (by omega)
      (by simp [tailLine]) readable slope mark
  · obtain ⟨nonseed, stage, first, last, same, cap⟩ := old
    have within := (Rebate800OrdinaryTwoRoutes.parameters used).1
    have score := Rebate800Schedule.level_bound ((Rebate800Schedule.recordedStage_le _).trans within)
    have slope := hard q left right nonseed
    rw [←stage] at slope
    rw [tailFee_live i live]
    exact StockTailAffine.read_of_stock_cap stages band lo (by omega) upper (by omega) side
      used (Nat.zero_le _) (Nat.lt_succ_of_le within)
      (score.trans (by dsimp [tailStart] at late; omega))
      first last same (by simp [tailLine]) readable slope cap

#print axioms tail_source
#print axioms tail_read_of_hard

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
