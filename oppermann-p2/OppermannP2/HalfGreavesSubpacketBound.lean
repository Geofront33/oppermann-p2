import OppermannP2.HalfGreavesCachedProfile

/-! Smaller fee intervals retain the same packed recurrence. A score's fee
is bounded by the largest first-score readout among its own four-score lanes. -/

namespace OppermannP2.HalfGreaves.SubpacketBound

open LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4)
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.Greaves.First (Descriptor)
open ExplicitPrimeEstimates (ThetaRoot)
open FullExact (Row start stop priceAt quotePrice packetCount packet_index packet_edges quote_eq prices PacketMargin)
open CachedProfile (Profile Request column request_mem scanWith scanWith_sound)
open Reduced (Y Z)
open Pilot (stored)
open private n_large from OppermannP2.HalfGreavesRow
open private le_foldr_max ceil_mono from OppermannP2.HalfGreavesFamilyBound

noncomputable section
set_option maxRecDepth 10000

inductive Precision
  | eight
  | sixteen
  | thirtyTwo

def Precision.width : Precision → ℕ
  | .eight => 8
  | .sixteen => 16
  | .thirtyTwo => 32

def Precision.slots (p : Precision) : ℕ := 32/p.width

def slot (p : Precision) (r : Row) (j k : ℕ) : ℕ := (k-start r j)/p.width

def firstScore (p : Precision) (r : Row) (j s : ℕ) : ℕ := start r j+p.width*s

theorem slot_lt (p : Precision) {r : Row} {j k : ℕ} (right : k < stop r j) :
    slot p r j k < p.slots := by
  unfold stop at right
  cases p <;> simp only [slot, Precision.slots, Precision.width] <;> omega

private theorem slot_edges (p : Precision) {r : Row} {j k : ℕ} (left : start r j ≤ k) :
    firstScore p r j (slot p r j k) ≤ k ∧
      k < firstScore p r j (slot p r j k)+p.width := by
  cases p <;> simp only [firstScore, slot, Precision.width] <;> omega

def laneBound (r : Row) (j a lanes : ℕ) (out : Pair) : ℕ :=
  ((List.range lanes).map (fun i => quotePrice r j (a+4*i) out)).foldr max 0

theorem quote_le_laneBound {r : Row} {j a k lanes : ℕ} (aligned : 4 ∣ a)
    (left : a ≤ k) (right : k < a+4*lanes) (out : Pair) :
    quotePrice r j k out ≤ laneBound r j a lanes out := by
  let i := (k-a)/4
  let first := a+4*i
  have range : i < lanes := by unfold i; omega
  have earlier : first ≤ k := by unfold first i; omega
  have addr : stored (k+1) = stored (first+1) := by unfold stored first i; omega
  have mono (cap : ℕ) : Elementary.up ((Y r-k)*cap) (Y r) ≤ Elementary.up ((Y r-first)*cap) (Y r) :=
    ceil_mono (Nat.mul_le_mul_right cap (Nat.sub_le_sub_left earlier _)) _
  have fee : quotePrice r j k out ≤ quotePrice r j first out := by
    unfold quotePrice priceAt
    simp only [addr]
    split
    · exact min_le_min (mono _) (mono _)
    · exact mono _
  exact fee.trans (le_foldr_max (List.mem_map.mpr ⟨i, List.mem_range.mpr range, rfl⟩))

def bound (p : Precision) (r : Row) (j s : ℕ) (out : Pair) : ℕ :=
  laneBound r j (firstScore p r j s) (p.width/4) out

theorem quote_le_bound (p : Precision) {r : Row} {j k : ℕ} (left : start r j ≤ k) (out : Pair) :
    quotePrice r j k out ≤ bound p r j (slot p r j k) out := by
  obtain ⟨lo, hi⟩ := slot_edges p left
  have aligned (s : ℕ) : 4 ∣ firstScore p r j s := by
    cases p <;> simp only [firstScore, Precision.width, start, Z] <;> omega
  have width : 4*(p.width/4) = p.width := by cases p <;> decide
  have right : k < firstScore p r j (slot p r j k)+4*(p.width/4) := by
    simpa only [width] using hi
  exact quote_le_laneBound (aligned _) lo right out

def checkAt (p : Precision) (r : Row) (j : ℕ) (words : ℕ → ℕ) (out : Pair) : Bool :=
  (List.range p.slots).all (fun s => decide (bound p r j s out ≤ words s))

theorem quote_le_of_checkAt {p : Precision} {r : Row} {j k : ℕ} {words : ℕ → ℕ} {out : Pair}
    (left : start r j ≤ k) (right : k < stop r j) (checked : checkAt p r j words out = true) :
    quotePrice r j k out ≤ words (slot p r j k) := by
  have h := List.all_eq_true.mp checked _ (List.mem_range.mpr (slot_lt p right))
  exact (quote_le_bound p left out).trans (of_decide_eq_true h)

abbrev Bounds (size : ℕ) := Fin size → ℕ → ℕ → ℕ

def cost {size : ℕ} (p : Profile size) (precision : Precision) (bounds : Bounds size)
    (i : Fin size) (k : ℕ) : ℕ :=
  let r := p.row i
  let j := (k-Z r)/32
  bounds i j (slot precision r j k)

def checkColumn {size : ℕ} (p : Profile size) (entries : Array Descriptor)
    (precision : Precision) (bounds : Bounds size) (index : ℕ) : Bool :=
  let lane := FullExact.columnLane index
  scanWith p entries (fun q out => checkAt precision (p.row q.row) q.packet (bounds q.row q.packet) out)
    lane 0 (Master.source p.bits lane) (column p index)

theorem column_sound {size : ℕ} {p : Profile size} {entries : Array Descriptor}
    (verified : DescriptorCache.Verified p.bits 32 entries) {precision : Precision} {bounds : Bounds size}
    {index : ℕ} (checked : checkColumn p entries precision bounds index = true) {q : Request size}
    (member : q ∈ column p index) :
    ∃ out, FullExact.packedRun (p.row q.row) q.packet = some out ∧
      checkAt precision (p.row q.row) q.packet (bounds q.row q.packet) out = true :=
  scanWith_sound verified (by rfl) checked q member

attribute [local irreducible] column checkColumn

theorem row_of_columns_with_prefix (prefixError : MarkPrefixBound) {size : ℕ} {p : Profile size}
    {entries : Array Descriptor} (verified : DescriptorCache.Verified p.bits 32 entries)
    {precision : Precision} {bounds : Bounds size} (i : Fin size)
    (checked : ∀ c < packetCount (p.row i), checkColumn p entries precision bounds c = true)
    (margin : PacketMargin (p.row i) (cost p precision bounds i))
    {n : ℕ} (row : InFiniteScore (p.row i).lo (p.row i).hi n) : HoldsAt n := by
  let r := p.row i
  have v := p.valid i
  have b0 : 9 ≤ r.bits := v.bitsMin
  have b1 : r.bits ≤ 12 := v.bitsMax
  apply row_of_cells_of_score_with_prefix prefixError (bits:=r.bits)
    (v.loMin.trans' (by decide)) v.hiMax (by omega) (by omega) row (cost p precision bounds i)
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
    have hprice : FullExact.price r k ≤ cost p precision bounds i k :=
      (quote_eq v kl ku ran).le.trans (quote_le_of_checkAt ends.1 ends.2 bounded)
    apply (prices v row (n_large v.loMin row) a k kl ku prime hp).trans
    exact_mod_cast hprice
  · exact margin

theorem row_of_columns (theta : Theta4) (root : ThetaRoot) {size : ℕ} {p : Profile size}
    {entries : Array Descriptor} (verified : DescriptorCache.Verified p.bits 32 entries)
    {precision : Precision} {bounds : Bounds size} (i : Fin size)
    (checked : ∀ c < packetCount (p.row i), checkColumn p entries precision bounds c = true)
    (margin : PacketMargin (p.row i) (cost p precision bounds i))
    {n : ℕ} (row : InFiniteScore (p.row i).lo (p.row i).hi n) : HoldsAt n :=
  row_of_columns_with_prefix (mark_prefix_error theta root) verified i checked margin row

end

end OppermannP2.HalfGreaves.SubpacketBound
