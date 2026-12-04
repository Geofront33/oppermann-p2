import OppermannP2.HalfGreavesDescriptorCache
import OppermannP2.HalfGreavesFamilyBoundMargin

/-! A width-32 profile selects rows with one hard cutoff and one score span.
It uses the checked descriptor cache while keeping the earlier row profiles. -/

namespace OppermannP2.HalfGreaves.CachedProfile

open LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4)
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.Greaves.First (Descriptor)
open ExplicitPrimeEstimates (ThetaRoot)
open FullExact
open Reduced (Y Z)
open private n_large from OppermannP2.HalfGreavesRow

noncomputable section
set_option maxRecDepth 10000

structure Profile (size : ℕ) where
  row : Fin size → Row
  bits : ℕ
  valid : ∀ i, Valid (row i)
  commonBits : ∀ i, (row i).bits = bits
  span : ∀ i, (row i).hi-(row i).lo = 128

structure Request (size : ℕ) where
  row : Fin size
  packet : ℕ

def Request.lane {size : ℕ} (p : Profile size) (q : Request size) : ℕ :=
  Master.lane (p.row q.row).lo (start (p.row q.row) q.packet)

def Request.count {size : ℕ} (p : Profile size) (q : Request size) : ℕ :=
  used (p.row q.row) q.packet

theorem Request.count_le_groups {size : ℕ} (p : Profile size) (q : Request size) :
    q.count p ≤ (p.row q.row).groups := by
  unfold Request.count used
  split
  · exact min_le_left _ _
  · exact Nat.zero_le _

def column {size : ℕ} (p : Profile size) (index : ℕ) : List (Request size) :=
  (List.finRange size).filterMap fun i =>
    if index < packetCount (p.row i) then some ⟨i, packetCount (p.row i)-1-index⟩ else none

theorem request_mem {size : ℕ} {p : Profile size} {q : Request size}
    (legal : q.packet < packetCount (p.row q.row)) :
    q ∈ column p (packetCount (p.row q.row)-1-q.packet) := by
  apply List.mem_filterMap.mpr
  refine ⟨q.row, by simp, ?_⟩
  have index : packetCount (p.row q.row)-1-q.packet < packetCount (p.row q.row) := by omega
  have packet : packetCount (p.row q.row)-1-(packetCount (p.row q.row)-1-q.packet) = q.packet := by omega
  change (if _ < packetCount (p.row q.row) then some ⟨q.row, _⟩ else none) = some q
  rw [ite_eq_left index, packet]

def scanWith {size : ℕ} (p : Profile size) (entries : Array Descriptor)
    (accept : Request size → Pair → Bool) (lane : ℕ) : ℕ → Pair → List (Request size) → Bool
  | _, _, [] => true
  | used, state, q::qs =>
    if q.lane p ≠ lane ∨ q.count p < used then false else
    match DescriptorCache.advance entries p.bits 32 128 32 lane used (q.count p-used) state with
    | none => false
    | some next => accept q next && scanWith p entries accept lane (q.count p) next qs

theorem scanWith_sound {size : ℕ} {p : Profile size} {entries : Array Descriptor}
    (verified : DescriptorCache.Verified p.bits 32 entries)
    {accept : Request size → Pair → Bool} {lane used : ℕ} {state : Pair} {qs : List (Request size)}
    (initial : Master.replayPrefix p.bits 32 128 32 lane used = some state)
    (checked : scanWith p entries accept lane used state qs = true) :
    ∀ q ∈ qs, ∃ out, packedRun (p.row q.row) q.packet = some out ∧ accept q out = true := by
  induction qs generalizing used state with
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
        rw [DescriptorCache.advance_eq verified] at ran
        have advanced := Master.extend_prefix initial ran
        rw [Nat.add_sub_of_le agree.2] at advanced
        intro request mem
        rcases List.mem_cons.mp mem with e | restMem
        · subst request
          have alignment := packedRun_master (p.valid q.row) q.packet
          rw [p.span q.row, p.commonBits q.row] at alignment
          refine ⟨next, ?_, word⟩
          rw [alignment]
          change Master.replayPrefix p.bits 32 128 32 (q.lane p) (q.count p) = _
          rw [agree.1, advanced]
        · exact ih advanced rest request restMem

abbrev PacketBounds (size : ℕ) := Fin size → ℕ → ℕ

def cost {size : ℕ} (p : Profile size) (bounds : PacketBounds size) (i : Fin size) (k : ℕ) : ℕ :=
  bounds i ((k-Z (p.row i))/32)

def checkColumn {size : ℕ} (p : Profile size) (entries : Array Descriptor)
    (bounds : PacketBounds size) (index : ℕ) : Bool :=
  let lane := FullExact.columnLane index
  scanWith p entries (fun q next => decide (packetBound (p.row q.row) q.packet next ≤ bounds q.row q.packet))
    lane 0 (Master.source p.bits lane) (column p index)

theorem column_sound {size : ℕ} {p : Profile size} {entries : Array Descriptor}
    (verified : DescriptorCache.Verified p.bits 32 entries) {bounds : PacketBounds size} {index : ℕ}
    (checked : checkColumn p entries bounds index = true) {q : Request size}
    (member : q ∈ column p index) :
    ∃ out, packedRun (p.row q.row) q.packet = some out ∧
      packetBound (p.row q.row) q.packet out ≤ bounds q.row q.packet := by
  obtain ⟨out, ran, bounded⟩ := scanWith_sound verified (by rfl) checked q member
  exact ⟨out, ran, of_decide_eq_true bounded⟩

attribute [local irreducible] column checkColumn

theorem row_of_columns_with_prefix (prefixError : MarkPrefixBound) {size : ℕ} {p : Profile size}
    {entries : Array Descriptor} (verified : DescriptorCache.Verified p.bits 32 entries)
    {bounds : PacketBounds size} (i : Fin size)
    (checked : ∀ c < packetCount (p.row i), checkColumn p entries bounds c = true)
    (margin : PacketMargin (p.row i) (cost p bounds i))
    {n : ℕ} (row : InFiniteScore (p.row i).lo (p.row i).hi n) : HoldsAt n := by
  let r := p.row i
  have v := p.valid i
  have b0 : 9 ≤ r.bits := v.bitsMin
  have b1 : r.bits ≤ 12 := v.bitsMax
  apply row_of_cells_of_score_with_prefix prefixError (bits:=r.bits)
    (v.loMin.trans' (by decide)) v.hiMax (by omega) (by omega) row (cost p bounds i)
  · intro a _ k kl ku prime hp
    let j := (k-Z r)/32
    let q : Request size := ⟨i, j⟩
    have legal : j < packetCount r := packet_index kl ku
    let c := packetCount r-1-j
    have c_lt : c < packetCount r := by unfold c; omega
    have member : q ∈ column p c := request_mem (p:=p) (q:=q) legal
    obtain ⟨out, ran, bounded⟩ := column_sound (p:=p) (bounds:=bounds) (index:=c) (q:=q)
      verified (checked c c_lt) member
    have ends := packet_edges kl
    have hprice : price r k ≤ cost p bounds i k :=
      (quote_eq v kl ku ran).le.trans ((quote_le_packetBound ends.1 ends.2 out).trans bounded)
    apply (prices v row (n_large v.loMin row) a k kl ku prime hp).trans
    exact_mod_cast hprice
  · exact margin

theorem row_of_columns (theta : Theta4) (root : ThetaRoot) {size : ℕ} {p : Profile size}
    {entries : Array Descriptor} (verified : DescriptorCache.Verified p.bits 32 entries)
    {bounds : PacketBounds size} (i : Fin size)
    (checked : ∀ c < packetCount (p.row i), checkColumn p entries bounds c = true)
    (margin : PacketMargin (p.row i) (cost p bounds i))
    {n : ℕ} (row : InFiniteScore (p.row i).lo (p.row i).hi n) : HoldsAt n :=
  row_of_columns_with_prefix (mark_prefix_error theta root) verified i checked margin row

/-- The common cutoff and exact bank span for Greaves rows 21 through 36. -/
def row4096 (i : Fin 16) : Row :=
  let lo := 9600+128*i.val
  ⟨lo, lo+128, 12, 40⟩

theorem row4096_valid (i : Fin 16) : Valid (row4096 i) := by
  have hi := i.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [row4096, edgeAt, Z] <;> omega

def profile4096 : Profile 16 where
  row := row4096
  bits := 12
  valid := row4096_valid
  commonBits := fun _ => rfl
  span := by intro i; simp [row4096]

end

end OppermannP2.HalfGreaves.CachedProfile
