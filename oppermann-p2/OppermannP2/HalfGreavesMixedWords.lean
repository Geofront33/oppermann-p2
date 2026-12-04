import OppermannP2.HalfGreavesMixedPhysical

/-! A successful packed transition supplies the physical fee readout of the
mixed table. The rounded fee then fits the selected subpacket certificate. -/

namespace OppermannP2.HalfGreaves.MixedPhysical

open LegendreP2
open LegendreP2.FiniteSieve
open LegendreP2.Greaves (slice strideTable)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open Simd (Agrees words)
open Packed (Pair)
open Pilot (address stored)
open Reduced (Y top Z z hardCount)
open FullExact (Row Valid start packetCount packet_index packet_edges stored_bound priceAt quotePrice PacketMargin)
open MixedGroups (used packedRun group_alignment)
open SubpacketBound (Precision checkAt slot quote_le_of_checkAt)
open private crop_agrees packed_fold crop_read_generic address_eq from OppermannP2.HalfGreavesPilotWords
open private word_hard hard_read from OppermannP2.HalfGreavesReducedWords
open private hard_valid from OppermannP2.HalfGreavesFullExact
open private quote_price_def from OppermannP2.HalfGreavesFullExactWords
open private n_large from OppermannP2.HalfGreavesRow

noncomputable section
set_option maxRecDepth 10000

theorem packet_agrees {r : Row} (v : Valid r) {j extra : ℕ} (hℓ : stored (start r j) ≤ top r/4)
    {out : Pair} (trace : packedRun r j extra = some out) :
    Agrees words (top r/4-stored (start r j))
      (slice (strideTable 4 (dense r j (used r j extra))) (stored (start r j))) out := by
  have word := word_hard (hard_valid v)
  change Agrees words (top r/4) (strideTable 4 (Recurrence.hardTable r.lo (hardCount r)))
    (Recurrence.archivedSlice r.lo r.bits) at word
  have fst := crop_agrees hℓ word
  apply packed_fold hℓ (blocks r j (used r j extra)) _ fst trace
  intro b hb
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
  exact group_alignment i

attribute [local irreducible] Recurrence.hardTable dense Recurrence.archivedSlice

private theorem soft_read {r : Row} (v : Valid r) {j k extra : ℕ}
    (left : stored (start r j) ≤ stored (k+1)) (old : stored (k+1) ≤ top r/4)
    {out : Pair} (pass : packedRun r j extra = some out) :
    (dense r j (used r j extra)).pos (address k) =
      (SimdWords.digit out.a (stored (k+1)-stored (start r j)) : ℤ) :=
  (congrArg (dense r j (used r j extra)).pos (address_eq k).symm).trans
    (@crop_read_generic (dense r j (used r j extra)) out (top r/4) (stored (start r j)) (stored (k+1))
      (packet_agrees v (left.trans old) pass) left (Nat.sub_le_sub_right old _))

theorem quote_eq {r : Row} (v : Valid r) {extra k : ℕ} (hk : Z r ≤ k) (hy : k < Y r)
    {out : Pair} (pass : packedRun r ((k-Z r)/32) extra = some out) :
    price r extra k = quotePrice r ((k-Z r)/32) k out := by
  let j := (k-Z r)/32
  have ha := stored_bound v hy
  have old : stored (k+1) ≤ top r/4 := by rw [← address_eq] at ha; omega
  have hℓ : start r j ≤ k := (packet_edges hk).1
  have left : stored (start r j) ≤ stored (k+1) := by unfold stored; omega
  exact (price_at_def r extra k).trans
    ((congrArg₂ (priceAt r k j) (hard_read (hard_valid v) k old) (soft_read v left old pass)).trans
      (quote_price_def r k j out).symm)

def cost (r : Row) (precision : Precision) (bounds : ℕ → ℕ → ℕ) (k : ℕ) : ℕ :=
  let j := (k-Z r)/32
  bounds j (slot precision r j k)

def checkPacket (r : Row) (extra : ℕ) (precision : Precision) (bounds : ℕ → ℕ → ℕ) (j : ℕ) : Bool :=
  match packedRun r j extra with
  | none => false
  | some out => checkAt precision r j (bounds j) out

theorem packet_sound {r : Row} {extra j : ℕ} {precision : Precision} {bounds : ℕ → ℕ → ℕ}
    (checked : checkPacket r extra precision bounds j = true) :
    ∃ out, packedRun r j extra = some out ∧ checkAt precision r j (bounds j) out = true := by
  unfold checkPacket at checked
  cases ran : packedRun r j extra with
  | none => simp [ran] at checked
  | some out => exact ⟨out, rfl, by simpa only [ran] using checked⟩

attribute [local irreducible] checkPacket

theorem row_of_packets (theta : Theta4) (root : ThetaRoot) {r : Row} (v : Valid r)
    (bits : r.bits = 12) {extra : ℕ} (lim : extra ≤ 60) {precision : Precision} {bounds : ℕ → ℕ → ℕ}
    (checked : ∀ j < packetCount r, checkPacket r extra precision bounds j = true)
    (margin : PacketMargin r (cost r precision bounds)) {n : ℕ}
    (row : InFiniteScore r.lo r.hi n) : HoldsAt n := by
  have b0 := v.bitsMin
  have b1 := v.bitsMax
  apply row_of_cells theta root (bits:=r.bits) v.loMin v.hiMax (by omega) (by omega) row (cost r precision bounds)
  · intro a _ k kl ku prime hp
    let j := (k-Z r)/32
    have legal : j < packetCount r := packet_index kl ku
    obtain ⟨out, ran, bounded⟩ := packet_sound (checked j legal)
    have ends := packet_edges kl
    have hprice : price r extra k ≤ cost r precision bounds k :=
      (quote_eq v kl ku ran).le.trans (quote_le_of_checkAt ends.1 ends.2 bounded)
    apply (prices root v bits lim row (n_large v.loMin row) a k kl ku prime hp).trans
    exact_mod_cast hprice
  · exact margin

end

end OppermannP2.HalfGreaves.MixedPhysical
