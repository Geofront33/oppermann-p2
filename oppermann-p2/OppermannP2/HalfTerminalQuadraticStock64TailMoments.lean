import OppermannP2.HalfTerminalQuadraticStock64TailWords

/-! Two checked prefix sums provide the moments at every stock64 row. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open Lean Elab Term

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def momentAnchor (bank : Fin 2) : ℕ := if bank.val=0 then 29504 else 30398
def momentBase (bank : Fin 2) : ℕ := momentAnchor bank-22587

structure MomentPoint where
  position : ℕ
  intercept : SharedMoments
  slope : SharedMoments

elab "stock64MomentPoints%" bank:num : term => do
  let some source := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing stock64 source directory"
  let archive := source / ".." /
    "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/affine-path-scout/stock64"
  let data ← IO.FS.lines (archive / "tail-moments.tsv")
  let mut found := #[]
  for line in data do
    let some [b, position, a1, a2, a3, a4, av, h1, h2, h3, h4, hv] :=
      (line.splitOn "\t").mapM String.toNat?
      | throwError "invalid stock64 moment record {line}"
    if b = bank.getNat then
      let make (fields : Array ℕ) := mkAppN (mkConst ``SharedMoments.mk) (fields.map mkRawNatLit)
      found := found.push (mkApp3 (mkConst ``MomentPoint.mk) (mkRawNatLit position)
        (make #[a1, a2, a3, a4, av]) (make #[h1, h2, h3, h4, hv]))
  Meta.mkListLit (mkConst ``MomentPoint) found.toList

private def firstPoints : List MomentPoint := stock64MomentPoints% 0
private def secondPoints : List MomentPoint := stock64MomentPoints% 1

def momentPoints (bank : Fin 2) : List MomentPoint :=
  if bank.val=0 then firstPoints else secondPoints

private def zeroMoments : SharedMoments := ⟨0,0,0,0,0⟩
private def zeroPoint : MomentPoint := ⟨0,zeroMoments,zeroMoments⟩

private def scanOrigin (bank : Fin 2) : ℕ := ((momentPoints bank).headD zeroPoint).position
private def initialPoint (bank : Fin 2) : MomentPoint := ⟨scanOrigin bank, zeroMoments, zeroMoments⟩

def momentPoint (bank : Fin 2) (index : ℕ) : MomentPoint :=
  (momentPoints bank)[index]?.getD zeroPoint

private def checkStep (base : ℕ) (previous following : MomentPoint) : Bool :=
  let count := following.position-previous.position
  decide (previous.position ≤ following.position ∧
    previous.intercept.add (SharedMoments.sumFromAt base tailIntercept previous.position count) =
      following.intercept ∧
    previous.slope.add (SharedMoments.sumFromAt base tailSlope previous.position count) =
      following.slope)

private def checkChain (base : ℕ) : MomentPoint → List MomentPoint → Bool
  | _, [] => true
  | previous, following :: rest => checkStep base previous following && checkChain base following rest

private def Agrees (base origin : ℕ) (point : MomentPoint) : Prop :=
  origin ≤ point.position ∧
    SharedMoments.sumFromAt base tailIntercept origin (point.position-origin)=point.intercept ∧
    SharedMoments.sumFromAt base tailSlope origin (point.position-origin)=point.slope

private theorem checkStep_sound {base origin : ℕ} {previous next : MomentPoint}
    (earlier : Agrees base origin previous) (checked : checkStep base previous next = true) :
    Agrees base origin next := by
  obtain ⟨monotone, a, h⟩ := of_decide_eq_true checked
  obtain ⟨lower, aa, hh⟩ := earlier
  have length : next.position-origin=(previous.position-origin)+(next.position-previous.position) := by omega
  have seam : origin+(previous.position-origin)=previous.position := by omega
  refine ⟨lower.trans monotone, ?_, ?_⟩
  · rw [length, SharedMoments.sumFromAt_split, seam, aa, a]
  · rw [length, SharedMoments.sumFromAt_split, seam, hh, h]

private theorem checkChain_sound {base origin : ℕ} {previous target : MomentPoint}
    {following : List MomentPoint} (earlier : Agrees base origin previous)
    (checked : checkChain base previous following = true) (listed : target ∈ following) :
    Agrees base origin target := by
  induction following generalizing previous with
  | nil => simp at listed
  | cons next rest ih =>
    obtain ⟨nextStep, checkedRest⟩ := Bool.and_eq_true_iff.mp checked
    have now := checkStep_sound earlier nextStep
    rcases List.mem_cons.mp listed with same | later
    · exact same.symm ▸ now
    · exact ih now checkedRest later

private def lastPoint : MomentPoint → List MomentPoint → MomentPoint
  | previous, [] => previous
  | _, next :: rest => lastPoint next rest

private theorem checkChain_append {base : ℕ} {previous : MomentPoint}
    {first last : List MomentPoint}
    (early : checkChain base previous first = true)
    (late : checkChain base (lastPoint previous first) last = true) :
    checkChain base previous (first++last) = true := by
  induction first generalizing previous with
  | nil => exact late
  | cons next rest ih =>
    obtain ⟨step, checkedRest⟩ := Bool.and_eq_true_iff.mp early
    exact Bool.and_eq_true_iff.mpr ⟨step, ih checkedRest late⟩

private def chunk (bank : Fin 2) (i : ℕ) : Bool :=
  let points := momentPoints bank
  let boundary := 16*i
  checkChain (momentBase bank) (lastPoint (initialPoint bank) (points.take boundary))
    ((points.drop boundary).take 16)

private theorem firstChunks (i : ℕ) (live : i < 14) : chunk 0 i = true := by
  interval_cases i <;> decide +kernel

private theorem secondChunks (i : ℕ) (live : i < 17) : chunk 1 i = true := by
  interval_cases i <;> decide +kernel

private theorem checked_of_chunks (bank : Fin 2) (chunks : ℕ)
    (enough : (momentPoints bank).length ≤ 16*chunks)
    (allChunks : ∀ i < chunks, chunk bank i = true) :
    checkChain (momentBase bank) (initialPoint bank) (momentPoints bank) = true := by
  let points := momentPoints bank
  have prefixChecked (n : ℕ) (active : n ≤ chunks) :
      checkChain (momentBase bank) (initialPoint bank) (points.take (16*n)) = true := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ, List.take_add]
      exact checkChain_append (ih (by omega)) (allChunks n (by omega))
  simpa only [points, List.take_of_length_le enough] using prefixChecked chunks le_rfl

private theorem checked (bank : Fin 2) :
    checkChain (momentBase bank) (initialPoint bank) (momentPoints bank) = true := by
  fin_cases bank
  · exact checked_of_chunks 0 14 (by decide +kernel) firstChunks
  · exact checked_of_chunks 1 17 (by decide +kernel) secondChunks

private theorem agrees_at (bank : Fin 2) (index : ℕ) (live : index < (momentPoints bank).length) :
    Agrees (momentBase bank) (scanOrigin bank) (momentPoint bank index) := by
  have start : Agrees (momentBase bank) (scanOrigin bank) (initialPoint bank) := by
    simp [Agrees, initialPoint, SharedMoments.sumFromAt, zeroMoments]
  have listed : momentPoint bank index ∈ momentPoints bank := by
    simp [momentPoint, List.getElem?_eq_getElem live]
  exact checkChain_sound start (checked bank) listed

private def subtract (last earlier : SharedMoments) : SharedMoments :=
  ⟨last.first-earlier.first, last.second-earlier.second, last.third-earlier.third,
    last.fourth-earlier.fourth, last.variation-earlier.variation⟩

private theorem add_subtract (earlier added : SharedMoments) :
    subtract (earlier.add added) earlier = added := by
  cases earlier
  cases added
  simp [subtract, SharedMoments.add]

def interceptMoments (bank : Fin 2) (first last : ℕ) : SharedMoments :=
  subtract (momentPoint bank last).intercept (momentPoint bank first).intercept

def slopeMoments (bank : Fin 2) (first last : ℕ) : SharedMoments :=
  subtract (momentPoint bank last).slope (momentPoint bank first).slope

private theorem moment_slice {base origin lo hi : ℕ} {first last : SharedMoments} {raw : ℕ → ℕ}
    (lower : origin ≤ lo) (order : lo ≤ hi)
    (left : SharedMoments.sumFromAt base raw origin (lo-origin)=first)
    (right : SharedMoments.sumFromAt base raw origin (hi-origin)=last) :
    SharedMoments.sumFromAt (base+lo) (fun i => raw (lo+i)) 0 (hi-lo)=subtract last first := by
  rw [←SharedMoments.sumFromAt_shift]
  have length : hi-origin=(lo-origin)+(hi-lo) := by omega
  have seam : origin+(lo-origin)=lo := by omega
  rw [length, SharedMoments.sumFromAt_split, seam, left] at right
  rw [←right, add_subtract]

theorem moment_pair (bank : Fin 2) {first last lo hi : ℕ}
    (firstFits : first < (momentPoints bank).length) (lastFits : last < (momentPoints bank).length)
    (left : (momentPoint bank first).position=lo) (right : (momentPoint bank last).position=hi)
    (order : lo ≤ hi) :
    SharedMoments.sumFromAt (momentBase bank+lo) (fun i => tailIntercept (lo+i)) 0 (hi-lo) =
      interceptMoments bank first last ∧
    SharedMoments.sumFromAt (momentBase bank+lo) (fun i => tailSlope (lo+i)) 0 (hi-lo) =
      slopeMoments bank first last := by
  obtain ⟨start, a1, h1⟩ := agrees_at bank first firstFits
  obtain ⟨_, a2, h2⟩ := agrees_at bank last lastFits
  rw [left] at start a1 h1
  rw [right] at a2 h2
  exact ⟨moment_slice start order a1 a2, moment_slice start order h1 h2⟩

#print axioms moment_pair

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
