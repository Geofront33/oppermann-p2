import OppermannP2.HalfGreavesMixedWords

/-! Rows with a common score span can share the packed table before each
marked-fee readout, even if different rows request different analytic cutoffs. -/

namespace OppermannP2.HalfGreaves.MixedFamily

open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open FullExact (Row Valid start packetCount PacketMargin)
open MixedGroups (packedRun packedRun_master used masterPrefix masterAdvance extend_masterPrefix)
open SubpacketBound (Precision Bounds checkAt)
open CachedProfile (Request)

noncomputable section
set_option maxRecDepth 10000

structure Profile (size : ℕ) where
  row : Fin size → Row
  extra : Fin size → ℕ
  span : ℕ
  valid : ∀ i, Valid (row i)
  bits : ∀ i, (row i).bits = 12
  span_eq : ∀ i, (row i).hi-(row i).lo = span
  extra_le : ∀ i, extra i ≤ 60

def lane {size : ℕ} (p : Profile size) (q : Request size) : ℕ :=
  Master.lane (p.row q.row).lo (start (p.row q.row) q.packet)

def count {size : ℕ} (p : Profile size) (q : Request size) : ℕ :=
  used (p.row q.row) q.packet (p.extra q.row)

def column {size : ℕ} (p : Profile size) (c : ℕ) : List (Request size) :=
  (List.finRange size).filterMap fun i =>
    if c < packetCount (p.row i) then some ⟨i, packetCount (p.row i)-1-c⟩ else none

theorem request_mem {size : ℕ} {p : Profile size} {q : Request size}
    (legal : q.packet < packetCount (p.row q.row)) :
    q ∈ column p (packetCount (p.row q.row)-1-q.packet) := by
  apply List.mem_filterMap.mpr
  refine ⟨q.row, by simp, ?_⟩
  have index : packetCount (p.row q.row)-1-q.packet < packetCount (p.row q.row) := by omega
  have packet : packetCount (p.row q.row)-1-(packetCount (p.row q.row)-1-q.packet) = q.packet := by omega
  change (if _ < packetCount (p.row q.row) then some ⟨q.row, _⟩ else none) = some q
  rw [ite_eq_left index, packet]

def scanWith {size : ℕ} (p : Profile size)
    (accept : Request size → Pair → Bool) (address : ℕ) : ℕ → Pair → List (Request size) → Bool
  | _, _, [] => true
  | previous, state, q::qs =>
    if lane p q ≠ address ∨ count p q < previous then false else
    match masterAdvance p.span address previous (count p q-previous) state with
    | none => false
    | some next => accept q next && scanWith p accept address (count p q) next qs

theorem scanWith_sound {size : ℕ} {p : Profile size}
    {accept : Request size → Pair → Bool} {address previous : ℕ} {state : Pair} {qs : List (Request size)}
    (initial : masterPrefix p.span address previous = some state)
    (checked : scanWith p accept address previous state qs = true) :
    ∀ q ∈ qs, ∃ out, packedRun (p.row q.row) q.packet (p.extra q.row) = some out ∧ accept q out = true := by
  induction qs generalizing previous state with
  | nil => simp
  | cons q tail ih =>
    simp only [scanWith] at checked
    split at checked
    · contradiction
    next agree =>
      push Not at agree
      split at checked
      · contradiction
      next next ran =>
        simp only [Bool.and_eq_true] at checked
        obtain ⟨word, rest⟩ := checked
        have advanced := extend_masterPrefix initial ran
        rw [Nat.add_sub_of_le agree.2] at advanced
        intro request mem
        rcases List.mem_cons.mp mem with e | restMem
        · subst request
          have alignment := packedRun_master (p.valid q.row) (p.bits q.row) q.packet (p.extra q.row)
          rw [p.span_eq q.row] at alignment
          refine ⟨next, ?_, word⟩
          rw [alignment]
          change masterPrefix p.span (lane p q) (count p q) = _
          rw [agree.1, advanced]
        · exact ih advanced rest request restMem

def checkColumn {size : ℕ} (p : Profile size) (precision : Precision)
    (bounds : Bounds size) (c : ℕ) : Bool :=
  match column p c with
  | [] => true
  | q::qs =>
    scanWith p (fun r next => checkAt precision (p.row r.row) r.packet (bounds r.row r.packet) next)
      (lane p q) 0 (Master.source 12 (lane p q)) (q::qs)

theorem column_sound {size : ℕ} {p : Profile size} {precision : Precision}
    {bounds : Bounds size} {c : ℕ} (checked : checkColumn p precision bounds c = true)
    {q : Request size} (member : q ∈ column p c) :
    ∃ out, packedRun (p.row q.row) q.packet (p.extra q.row) = some out ∧
      checkAt precision (p.row q.row) q.packet (bounds q.row q.packet) out = true := by
  unfold checkColumn at checked
  cases shape : column p c with
  | nil => simp [shape] at member
  | cons first tail =>
    rw [shape] at checked member
    exact scanWith_sound (by rfl) checked q member

attribute [local irreducible] column checkColumn MixedPhysical.checkPacket

theorem row_of_columns (theta : Theta4) (root : ThetaRoot) {size : ℕ}
    {p : Profile size} {precision : Precision} {bounds : Bounds size} (i : Fin size)
    (checked : ∀ c < packetCount (p.row i), checkColumn p precision bounds c = true)
    (margin : PacketMargin (p.row i) (MixedPhysical.cost (p.row i) precision (bounds i)))
    {n : ℕ} (row : InFiniteScore (p.row i).lo (p.row i).hi n) : HoldsAt n := by
  apply MixedPhysical.row_of_packets theta root (p.valid i) (p.bits i) (p.extra_le i) _ margin row
  intro j legal
  let c := packetCount (p.row i)-1-j
  let q : Request size := ⟨i, j⟩
  have c_lt : c < packetCount (p.row i) := by unfold c; omega
  obtain ⟨out, ran, fee⟩ := column_sound (checked c c_lt) (request_mem (q:=q) legal)
  unfold MixedPhysical.checkPacket
  change (match packedRun (p.row q.row) q.packet (p.extra q.row) with
      | none => false
      | some out => checkAt precision (p.row q.row) q.packet (bounds q.row q.packet) out) = true
  rw [ran]
  exact fee

/-- Consecutive score rows can meet at nonintegral powers of two, such as
the half-steps in the 64-score family. -/
theorem score_chain {lo width size n : ℕ} (nonempty : 0 < size)
    (score : InFiniteScore lo (lo+width*size) n)
    (rows : ∀ i < size, InFiniteScore (lo+width*i) (lo+width*(i+1)) n → HoldsAt n) :
    HoldsAt n := by
  induction size with
  | zero => omega
  | succ size ih =>
    by_cases empty : size = 0
    · subst size
      exact rows 0 (by decide) (by simpa using score)
    by_cases early : (n+1)^128 ≤ 2^(lo+width*size)
    · exact ih (Nat.pos_of_ne_zero empty) ⟨score.1, early⟩
        (fun i hi => rows i (hi.trans (Nat.lt_succ_self size)))
    · exact rows size (Nat.lt_succ_self _) ⟨le_of_lt (lt_of_not_ge early), score.2⟩

end

end OppermannP2.HalfGreaves.MixedFamily
