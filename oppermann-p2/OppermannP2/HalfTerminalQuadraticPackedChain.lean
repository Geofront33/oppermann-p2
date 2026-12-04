import OppermannP2.HalfTerminalQuadraticPackedCache

/-! Link independently checked, adjacent packed checkpoints to the physical sieve. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedChain

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.Simd.Cache (Masks make)
open LegendreP2.Joint.Packed (view)

set_option Elab.async false

structure Cursor where
  packed : PackedStage
  level : ℕ
  weight : ℕ
  initial : Bool

structure Entry where
  group : Group
  block : Finset ℕ
  packed : PackedStage

def Entry.cursor (entry : Entry) : Cursor :=
  ⟨entry.packed, entry.group.score, entry.group.score - 944, false⟩

/-- Each edge compares the computed result with the supplied next checkpoint. -/
def Edge (half coordinate : ℕ) (base : Pair) (masks : Masks)
    (old : Cursor) (entry : Entry) : Prop :=
  PackedCache.step half masks coordinate base old.packed entry.group old.initial old.level old.weight =
    some entry.packed

/-- Edge proofs may be checked independently. Each proof starts from its supplied predecessor. -/
def Checked (half coordinate : ℕ) (base : Pair) (masks : Masks) :
    Cursor → List Entry → Prop
  | _, [] => True
  | old, entry :: rest =>
    Edge half coordinate base masks old entry ∧ Checked half coordinate base masks entry.cursor rest

private instance : DecidableEq PackedStage := fun a b =>
  match a, b with
  | ⟨h, m0, m1, m2, m3⟩, ⟨h', m0', m1', m2', m3'⟩ =>
    if equal : h = h' ∧ m0 = m0' ∧ m1 = m1' ∧ m2 = m2' ∧ m3 = m3' then
      isTrue (by obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := equal; rfl)
    else
      isFalse (fun same => equal (by cases same; simp))

private def checkWith (half coordinate : ℕ) (base : Pair) (masks : Masks) :
    Cursor → List Entry → Bool
  | _, [] => true
  | old, entry :: rest =>
    decide (PackedCache.step half masks coordinate base old.packed entry.group old.initial old.level
      old.weight = some entry.packed) && checkWith half coordinate base masks entry.cursor rest

/-- Construct the masks once, then reuse them at every edge of the list. -/
def check (half coordinate : ℕ) (base : Pair) (old : Cursor) (entries : List Entry) : Bool :=
  let masks := make (half + 1)
  checkWith half coordinate base masks old entries

theorem check_iff {half coordinate : ℕ} {base : Pair} {old : Cursor} {entries : List Entry} :
    check half coordinate base old entries = true ↔
      Checked half coordinate base (make (half + 1)) old entries := by
  unfold check
  induction entries generalizing old with
  | nil => simp [checkWith, Checked]
  | cons entry rest ih =>
    simp only [checkWith, Checked, Edge, Bool.and_eq_true, decide_eq_true_eq, ih]

theorem edge_of_step {half coordinate : ℕ} {base : Pair} {old : Cursor} {entry : Entry}
    (step : PackedStage.step half (make (half + 1)) coordinate base old.packed entry.group
      old.initial old.level old.weight = some entry.packed) :
    Edge half coordinate base (make (half + 1)) old entry := by
  simpa only [Edge, PackedCache.step_eq] using step

/-- Each part of a list may be verified separately at its supplied boundary checkpoint. -/
theorem checked_append {half coordinate : ℕ} {base : Pair} {masks : Masks} {old : Cursor}
    {first tail : List Entry} :
    Checked half coordinate base masks old (first ++ tail) ↔
      Checked half coordinate base masks old first ∧
        Checked half coordinate base masks (first.foldl (fun _ entry => entry.cursor) old) tail := by
  induction first generalizing old with
  | nil => simp [Checked]
  | cons entry rest ih =>
    simp only [List.cons_append, Checked, List.foldl_cons, ih, and_assoc]

structure Model where
  n : ℕ
  A : ℕ
  lower : ℕ
  base : Finset ℕ
  weights : ℕ → ℝ
  hard : Table

structure Input (model : Model) (old : Cursor) (P : Finset ℕ) (entry : Entry) : Prop where
  cert : Greaves.GroupCertificate Grid.Q terminalHigh entry.block entry.group 1
  parity : 2 ∣ entry.group.score
  disjoint : Disjoint (model.base ∪ P) entry.block
  ordered : old.level ≤ entry.group.score
  rebate : 944 ≤ entry.group.score
  complete : entry.group.size * entry.group.score ≤ terminalHigh → entry.block.card = entry.group.size
  previous_le : old.weight ≤ entry.group.score - 944
  mark : ∀ p ∈ entry.block, model.weights p = (entry.group.score - 944 : ℕ)

def Inputs (model : Model) : Cursor → Finset ℕ → List Entry → Prop
  | _, _, [] => True
  | old, P, entry :: rest => Input model old P entry ∧ Inputs model entry.cursor (P ∪ entry.block) rest

def SoundAt (model : Model) (cur : Cursor) (P : Finset ℕ) : Prop :=
  (latticeFill model.hard cur.packed.read 2 cur.weight).Sound Grid.Q model.n model.A model.lower
    cur.level cur.initial model.base P model.weights

/-- All checkpoints are sound, including the initial one. The prime sets are cumulative unions. -/
def SoundTrace (model : Model) (old : Cursor) (P : Finset ℕ) (entries : List Entry) : Prop :=
  SoundAt model old P ∧
    match entries with
    | [] => True
    | entry :: rest => SoundTrace model entry.cursor (P ∪ entry.block) rest

theorem SoundTrace.drop_prefix {model : Model} {old : Cursor} {P : Finset ℕ} {first tail : List Entry}
    (sound : SoundTrace model old P (first ++ tail)) :
    SoundTrace model (first.foldl (fun _ entry => entry.cursor) old)
      (first.foldl (fun marked entry => marked ∪ entry.block) P) tail := by
  induction first generalizing old P with
  | nil => exact sound
  | cons entry rest ih =>
    change SoundAt model old P ∧ SoundTrace model entry.cursor (P ∪ entry.block) (rest ++ tail) at sound
    exact ih sound.2

theorem sound_of_checked {model : Model} {half coordinate : ℕ} {base : Pair}
    {old : Cursor} {P : Finset ℕ} {entries : List Entry}
    (top : terminalHigh = 2 * half + 1) (count : half + 1 ≤ 34176)
    (coordinates : ∀ i ≤ half, view coordinate i = i)
    (baseRead : Simd.Agrees Simd.words half (evenColumns model.hard) base)
    (baseBound : ∀ {d s}, TerminalCell model.lower model.base d s →
      HalfJoint.hardMass Grid.Q model.n model.A d model.base ≤ model.hard.pos s)
    (prior : SoundAt model old P) (primes : ∀ p ∈ model.base ∪ P, p.Prime)
    (weights : ∀ p ∈ P, 0 ≤ model.weights p ∧ model.weights p ≤ old.weight)
    (inputs : Inputs model old P entries)
    (checked : Checked half coordinate base (make (half + 1)) old entries) :
    SoundTrace model old P entries := by
  induction entries generalizing old P with
  | nil => exact ⟨prior, trivial⟩
  | cons entry rest ih =>
    obtain ⟨input, tailInputs⟩ := inputs
    obtain ⟨computed, tailChecks⟩ := checked
    rw [Edge, PackedCache.step_eq] at computed
    have next : SoundAt model entry.cursor (P ∪ entry.block) :=
      PackedStage.step_sound top count input.parity coordinates baseRead prior input.cert input.disjoint
        primes input.ordered input.rebate input.complete weights input.previous_le input.mark baseBound computed
    have nextPrimes : ∀ p ∈ model.base ∪ (P ∪ entry.block), p.Prime := by
      rw [← Finset.union_assoc]
      intro p hp
      rcases Finset.mem_union.mp hp with oldPrime | newPrime
      · exact primes p oldPrime
      · exact input.cert.primes p newPrime
    have nextWeights : ∀ p ∈ P ∪ entry.block, 0 ≤ model.weights p ∧ model.weights p ≤ entry.cursor.weight := by
      intro p hp
      rcases Finset.mem_union.mp hp with oldPrime | newPrime
      · exact ⟨(weights p oldPrime).1, (weights p oldPrime).2.trans (Nat.cast_le.mpr input.previous_le)⟩
      · rw [input.mark p newPrime]
        exact ⟨Nat.cast_nonneg _, le_rfl⟩
    exact ⟨prior, ih next nextPrimes nextWeights tailInputs tailChecks⟩

#print axioms check_iff
#print axioms edge_of_step
#print axioms checked_append
#print axioms SoundTrace.drop_prefix
#print axioms sound_of_checked

end OppermannP2.HalfTerminalQuadratic.PackedChain
