import OppermannP2.HalfGreavesFullExactWords

/-! A column replays the common recurrence once and checks the row fee words
at the requested prefixes. The recorded data are fee words; intermediate
packed states are local to the checker. -/

namespace OppermannP2.HalfGreaves.FullExact

open LegendreP2
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open Reduced (Y Z)
open private n_large from OppermannP2.HalfGreavesRow

noncomputable section
set_option maxRecDepth 10000

abbrev FeeWords := Fin 36 → ℕ → ℕ

structure Request where
  row : Fin 36
  packet : ℕ

def Request.data (r : Request) : Row := firstFamilyRow r.row
def Request.lane (r : Request) : ℕ := Master.lane r.data.lo (start r.data r.packet)
def Request.count (r : Request) : ℕ := used r.data r.packet

def Request.expected (r : Request) (fees : FeeWords) : List ℕ :=
  (List.range 32).map (fun i => fees r.row (start r.data r.packet+i))

def Request.quoted (r : Request) (out : Pair) : List ℕ :=
  (List.range 32).map (fun i => quotePrice r.data r.packet (start r.data r.packet+i) out)

def Request.read (r : Request) : Option (List ℕ) := (packedRun r.data r.packet).map r.quoted

def column (bits index : ℕ) : List Request :=
  (List.finRange 36).filterMap fun i =>
    let r := firstFamilyRow i
    if r.bits = bits ∧ index < packetCount r then some ⟨i, packetCount r-1-index⟩ else none

def columnLane (index : ℕ) : ℕ := 3960-8*index

theorem requested_column {r : Request} (legal : r.packet < packetCount r.data) :
    r ∈ column r.data.bits (packetCount r.data-1-r.packet) := by
  apply List.mem_filterMap.mpr
  refine ⟨r.row, by simp, ?_⟩
  have index : packetCount r.data-1-r.packet < packetCount r.data := by omega
  have packet : packetCount r.data-1-(packetCount r.data-1-r.packet) = r.packet := by omega
  change (if r.data.bits = r.data.bits ∧ _ < packetCount r.data then
      some ⟨r.row, _⟩ else none) = some r
  rw [ite_eq_left ⟨rfl, index⟩]
  change some ⟨r.row, packetCount r.data-1-(packetCount r.data-1-r.packet)⟩ = some r
  rw [packet]

private theorem packetCount_le : ∀ i : Fin 36, packetCount (firstFamilyRow i) ≤ 316 := by
  decide +kernel

def scanWith (accept : Request → Pair → Bool) (bits lane : ℕ) : ℕ → Pair → List Request → Bool
  | _, _, [] => true
  | used, state, r::rs =>
    if r.data.bits ≠ bits ∨ r.lane ≠ lane ∨ r.count < used then false else
    match Master.advance bits 32 128 32 lane used (r.count-used) state with
    | none => false
    | some next => accept r next && scanWith accept bits lane r.count next rs

theorem scanWith_sound {accept : Request → Pair → Bool} {bits lane used : ℕ} {state : Pair} {rs : List Request}
    (initial : Master.replayPrefix bits 32 128 32 lane used = some state)
    (checked : scanWith accept bits lane used state rs = true) :
    ∀ r ∈ rs, ∃ out, packedRun r.data r.packet = some out ∧ accept r out = true := by
  induction rs generalizing used state with
  | nil => simp
  | cons r rs ih =>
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
        have advanced := Master.extend_prefix initial ran
        rw [Nat.add_sub_of_le agree.2.2] at advanced
        intro query mem
        rcases List.mem_cons.mp mem with e | tail
        · subst query
          have span : r.data.hi-r.data.lo = 128 := by simp [Request.data, firstFamilyRow]
          have alignment := packedRun_master (r:=r.data) (firstFamily_valid r.row) r.packet
          rw [span] at alignment
          refine ⟨next, ?_, word⟩
          rw [alignment]
          change Master.replayPrefix r.data.bits 32 128 32 r.lane r.count = _
          rw [agree.1, agree.2.1, advanced]
        · exact ih advanced rest query tail

def scan (fees : FeeWords) : ℕ → ℕ → ℕ → Pair → List Request → Bool :=
  scanWith (fun r next => decide (r.quoted next = r.expected fees))

def checkColumn (fees : FeeWords) (bits index : ℕ) : Bool :=
  let lane := columnLane index
  scan fees bits lane 0 (Master.source bits lane) (column bits index)

theorem from_column {fees : FeeWords} {bits index : ℕ} (checked : checkColumn fees bits index = true)
    {r : Request} (member : r ∈ column bits index) : r.read = some (r.expected fees) := by
  obtain ⟨next, ran, eq⟩ := scanWith_sound (by rfl) checked r member
  unfold Request.read
  rw [ran]
  exact congrArg some (of_decide_eq_true eq)

theorem from_columns {fees : FeeWords}
    (checked : ∀ bits, 9 ≤ bits → bits ≤ 11 → ∀ c < 316, checkColumn fees bits c = true)
    (r : Request) (legal : r.packet < packetCount r.data) : r.read = some (r.expected fees) := by
  let c := packetCount r.data-1-r.packet
  have c_lt : c < packetCount r.data := by dsimp [c]; omega
  have b₁ : r.data.bits ≤ 11 := by simp only [Request.data, firstFamilyRow]; split_ifs <;> decide
  exact from_column (checked r.data.bits (firstFamily_valid r.row).bitsMin b₁ c
    (c_lt.trans_le (packetCount_le r.row))) (requested_column legal)

theorem price_from_read {fees : FeeWords} {r : Request} {k : ℕ} (hk : Z r.data ≤ k) (hy : k < Y r.data)
    (packet : r.packet = (k-Z r.data)/32) (verified : r.read = some (r.expected fees)) :
    price r.data k = fees r.row k := by
  unfold Request.read at verified
  cases ran : packedRun r.data r.packet with
  | none => simp [ran] at verified
  | some out =>
    have exactWords : r.quoted out = r.expected fees := by simpa [ran] using verified
    have pass : packedRun r.data ((k-Z r.data)/32) = some out := by rwa [← packet]
    have ends := packet_edges hk
    rw [← packet] at ends
    have diff : k-start r.data r.packet < 32 := by unfold stop at ends; omega
    have equal := List.map_inj_left.mp (show
      (List.range 32).map (fun i => quotePrice r.data r.packet (start r.data r.packet+i) out) =
      (List.range 32).map (fun i => fees r.row (start r.data r.packet+i)) from exactWords) _
      (List.mem_range.mpr diff)
    have add : start r.data r.packet+(k-start r.data r.packet) = k := Nat.add_sub_of_le ends.1
    rw [add] at equal
    calc
      price r.data k = quotePrice r.data ((k-Z r.data)/32) k out :=
        quote_eq (firstFamily_valid r.row) hk hy pass
      _ = fees r.row k := by rwa [← packet]

def FeeMargins (fees : FeeWords) : Prop :=
  ∀ i : Fin 36, let r := firstFamilyRow i
    (0:ℤ) < ((baseWord r.lo r.bits*(Y r-256)/Y r:ℕ):ℤ) -
      replayMarkSum (Z r) (Y r) (fees i) - squareWords r.lo r.hi r.bits Grid.Q

/-- The exact-width band follows when all master columns and row margins pass. -/
theorem first_36_of_columns (theta : Theta4) (root : ThetaRoot) {fees : FeeWords}
    (checked : ∀ bits, 9 ≤ bits → bits ≤ 11 → ∀ c < 316, checkColumn fees bits c = true)
    (margin : FeeMargins fees) {n : ℕ}
    (lower : 2^55-1 ≤ n) (upper : n ≤ 2^91-1) : HoldsAt n := by
  apply first_36_of_rows _ lower upper
  intro i row
  have v := firstFamily_valid i
  have b0 := v.bitsMin
  have b1 := v.bitsMax
  apply row_of_cells theta root (bits:=(firstFamilyRow i).bits) v.loMin v.hiMax (by omega) (by omega)
    row (fees i)
  · intro a _ k kl ku p hp
    let r : Request := ⟨i, (k-Z (firstFamilyRow i))/32⟩
    have verify := from_columns checked r (packet_index kl ku)
    have fee := price_from_read (r:=r) kl ku rfl verify
    exact (prices v row (n_large v.loMin row) a k kl ku p hp).trans_eq
      (congrArg (fun x : ℕ => (x:ℝ)) fee)
  · exact margin i

end

end OppermannP2.HalfGreaves.FullExact
