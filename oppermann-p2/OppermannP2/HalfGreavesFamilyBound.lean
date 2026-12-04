import OppermannP2.HalfGreavesFamilyReplay

/-! One upper fee per packet suffices for the mark sum. Each of the eight
four-score lanes is largest at its first score, so the check reads only
those eight words. The packed transitions are the existing master scan. -/

namespace OppermannP2.HalfGreaves.FullExact

open LegendreP2
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open Reduced (Y Z)
open Pilot (stored)
open private n_large from OppermannP2.HalfGreavesRow

noncomputable section
set_option maxRecDepth 10000

abbrev PacketBounds := Fin 36 → ℕ → ℕ

def packetBound (r : Row) (j : ℕ) (out : Pair) : ℕ :=
  ((List.range 8).map (fun i => quotePrice r j (start r j+4*i) out)).foldr max 0

private theorem le_foldr_max {x : ℕ} {xs : List ℕ} (h : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons a rest ih =>
    rcases List.mem_cons.mp h with e | h
    · rw [e, List.foldr_cons]
      exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem ceil_mono {a b : ℕ} (h : a ≤ b) (d : ℕ) : Elementary.up a d ≤ Elementary.up b d :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h d) 1)

theorem quote_le_packetBound {r : Row} {j k : ℕ} (left : start r j ≤ k) (right : k < stop r j)
    (out : Pair) : quotePrice r j k out ≤ packetBound r j out := by
  let i := (k-start r j)/4
  let first := start r j+4*i
  have aligned : 4 ∣ start r j := by unfold start Z; omega
  have range : i < 8 := by unfold i; unfold stop at right; omega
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
  apply fee.trans
  apply le_foldr_max
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr range, rfl⟩

def boundCost (bounds : PacketBounds) (i : Fin 36) (k : ℕ) : ℕ :=
  bounds i ((k-Z (firstFamilyRow i))/32)

def columnSlice (bits left right index : ℕ) : List Request :=
  (column bits index).filter (fun r => decide (left ≤ r.row.val ∧ r.row.val < right))

def checkBound (bounds : PacketBounds) (bits left right index : ℕ) : Bool :=
  let lane := columnLane index
  scanWith (fun r out => decide (packetBound r.data r.packet out ≤ bounds r.row r.packet))
    bits lane 0 (Master.source bits lane) (columnSlice bits left right index)

theorem bound_of_column {bounds : PacketBounds} {bits left right index : ℕ}
    (checked : checkBound bounds bits left right index = true) {r : Request}
    (member : r ∈ columnSlice bits left right index) :
    ∃ out, packedRun r.data r.packet = some out ∧ packetBound r.data r.packet out ≤ bounds r.row r.packet := by
  obtain ⟨out, ran, ok⟩ := scanWith_sound (by rfl) checked r member
  exact ⟨out, ran, of_decide_eq_true ok⟩

theorem row_from_bounds_with_prefix (prefixError : MarkPrefixBound) {bounds : PacketBounds}
    {left right : ℕ} (i : Fin 36) (il : left ≤ i.val) (ir : i.val < right)
    (checked : ∀ c < packetCount (firstFamilyRow i), checkBound bounds (firstFamilyRow i).bits left right c = true)
    (margin : (0:ℤ) < ((baseWord (firstFamilyRow i).lo (firstFamilyRow i).bits *
      (Y (firstFamilyRow i)-256)/Y (firstFamilyRow i) : ℕ):ℤ) -
      replayMarkSum (Z (firstFamilyRow i)) (Y (firstFamilyRow i)) (boundCost bounds i) -
      squareWords (firstFamilyRow i).lo (firstFamilyRow i).hi (firstFamilyRow i).bits Grid.Q)
    {n : ℕ} (row : InFiniteScore (firstFamilyRow i).lo (firstFamilyRow i).hi n) : HoldsAt n := by
  let r := firstFamilyRow i
  have v := firstFamily_valid i
  have b0 : 9 ≤ r.bits := v.bitsMin
  have b1 : r.bits ≤ 12 := v.bitsMax
  apply row_of_cells_of_score_with_prefix prefixError (bits:=r.bits)
    (v.loMin.trans' (by decide)) v.hiMax (by omega) (by omega) row (boundCost bounds i)
  · intro a _ k kl ku p hp
    let j := (k-Z r)/32
    let request : Request := ⟨i,j⟩
    have legal : j < packetCount r := packet_index kl ku
    let c := packetCount r-1-j
    have c_lt : c < packetCount r := by unfold c; omega
    have member : request ∈ columnSlice r.bits left right c := by
      apply List.mem_filter.mpr
      exact ⟨requested_column legal, decide_eq_true ⟨il, ir⟩⟩
    obtain ⟨out, ran, good⟩ := bound_of_column (checked c c_lt) member
    have ends := packet_edges kl
    have hprice : price r k ≤ boundCost bounds i k :=
      (quote_eq v kl ku ran).le.trans ((quote_le_packetBound ends.1 ends.2 out).trans good)
    apply (prices v row (n_large v.loMin row) a k kl ku p hp).trans
    exact_mod_cast hprice
  · exact margin

theorem row_from_bounds (theta : Theta4) (root : ThetaRoot) {bounds : PacketBounds}
    {left right : ℕ} (i : Fin 36) (il : left ≤ i.val) (ir : i.val < right)
    (checked : ∀ c < packetCount (firstFamilyRow i), checkBound bounds (firstFamilyRow i).bits left right c = true)
    (margin : (0:ℤ) < ((baseWord (firstFamilyRow i).lo (firstFamilyRow i).bits *
      (Y (firstFamilyRow i)-256)/Y (firstFamilyRow i) : ℕ):ℤ) -
      replayMarkSum (Z (firstFamilyRow i)) (Y (firstFamilyRow i)) (boundCost bounds i) -
      squareWords (firstFamilyRow i).lo (firstFamilyRow i).hi (firstFamilyRow i).bits Grid.Q)
    {n : ℕ} (row : InFiniteScore (firstFamilyRow i).lo (firstFamilyRow i).hi n) : HoldsAt n :=
  row_from_bounds_with_prefix (mark_prefix_error theta root) i il ir checked margin row

end

end OppermannP2.HalfGreaves.FullExact
