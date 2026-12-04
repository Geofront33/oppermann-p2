import OppermannP2.HalfGreavesMixedFamily

/-! The existing mixed Greaves word checks accept independently certified
prime groups and an independently established marked-prime prefix. -/

namespace OppermannP2.HalfGreaves.MixedPhysical

open Finset LegendreP2 FiniteSieve
open LegendreP2.Greaves (GroupCertificate packetFactor)
open LegendreP2.Greaves.First (prior)
open LegendreP2.Cutpoints (edge)
open LegendreP2.MarkBuckets (bucket)
open Recurrence
open FullExact (Row Valid start stop stored_bound packet_edges packet_index packetCount PacketMargin)
open MixedGroups (edgeAt edgeAt_mono groupAt used softenedAt)
open Pilot (address)
open Reduced (Y top Z z hardCount ordinaryPrice)
open SubpacketBound (Bounds Precision quote_le_of_checkAt)
open private State state_step cutoff_eq used_bounds cutoff_le_start price_formula
  from OppermannP2.HalfGreavesMixedPhysical
open private hard_valid from OppermannP2.HalfGreavesFullExact
open private hard_sound fee_ordinary nat_z Z_lower from OppermannP2.HalfGreavesReduced
open private bucket_iff from LegendreP2.GreavesMarkSum
open private lower_pow from LegendreP2.GreavesBank
open private score_lt_edge from OppermannP2.HalfGreavesMarks
open private prime_coprime_prior from OppermannP2.HalfGreavesPilot
open private n_large from OppermannP2.HalfGreavesRow

noncomputable section
set_option maxRecDepth 10000

/-- All groups selectable by the mixed hard and softened updates. -/
def GroupCertificates (extra : ℕ) : Prop := ∀ i < 40+extra,
  GroupCertificate Grid.Q 16383 (bucket (edgeAt i) (edgeAt (i+1))) (groupAt i) 1

private theorem table_state_of_groups {extra : ℕ} (groups : GroupCertificates extra)
    {r : Row} (v : Valid r) (bits : r.bits = 12) {n : ℕ} (hn : 511 ≤ n)
    (row : InFiniteScore r.lo r.hi n)
    (a j : ℕ) {t : ℕ} (selected : t ≤ used r j extra) : State r n a j t (dense r j t) := by
  classical
  induction t with
  | zero =>
    refine ⟨∅, fun _ => 0, empty_subset _, by simp, ?_⟩
    have base : WeightedSound Grid.Q (SieveMass.halfInterval n a) (2*halfRadius n:ℕ) (top r)
        (prior (Z r)) (fun m => hardWeight n a (Nat.primesBelow ⌈z r⌉₊) m *
          packetFactor ∅ (fun _ => 0) m) (hardTable r.lo (hardCount r)) :=
      hard_sound (hard_valid v) hn row a
    rw [cutoff_eq bits] at base
    simpa [dense, blocks, packetFactor] using base
  | succ i ih =>
    have bounds := used_bounds selected
    have cut := bounds.2 (by omega)
    have height : top r ≤ 16383 := by unfold top; have h := v.loMax; omega
    have cert := (groups i (by omega)).restrictTop height
    have next := state_step v bits (ih (by omega)) cut.1 cert
    simpa only [dense, blocks, List.range_succ, List.map_append, List.foldl_append,
      List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] using next

/-- The mixed table bounds each marked prime's fee on either translated
half-window. -/
theorem prices_of_groups {extra : ℕ} (groups : GroupCertificates extra)
    {r : Row} (v : Valid r) (bits : r.bits = 12) {n : ℕ}
    (row : InFiniteScore r.lo r.hi n) (hn : 511 ≤ n)
    (a k : ℕ) (kl : Z r ≤ k) (ku : k < Y r) (p : ℕ) (hp : p ∈ bucket k (k+1)) :
    markPrice Grid.Q n a p (z r) (Y r) ≤ price r extra k := by
  obtain ⟨pr, left, right⟩ := bucket_iff.mp hp
  have lp : 2^k ≤ p^128 := (lower_pow p k).mpr left
  have lower : (k:ℝ) ≤ Greaves.score p := by
    unfold Greaves.score
    have h := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2)
      (by exact_mod_cast pr.pos)).mpr left
    linarith
  have hi' := (score_lt_edge pr (k+1:ℕ)).mpr right
  have mark : Greaves.score p < Y r := hi'.trans_le (by exact_mod_cast Nat.succ_le_of_lt ku)
  have sc : p^128 ≤ 2^address k :=
    (scored_iff _ _).mpr (right.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_div_of_nonneg_right (by exact_mod_cast (by unfold address; omega : k+1 ≤ address k)) (by norm_num))))
  have topi := stored_bound v ku
  let j := (k-Z r)/32
  have jk := packet_edges kl
  have hard := hard_sound (hard_valid v) hn row a
  have undamped : markPrice Grid.Q n a p (z r) (Y r) ≤ ordinaryPrice r k :=
    fee_ordinary (hard_valid v) lower mark
      (packet_readout hard pr topi sc (prime_coprime_prior pr left kl))
  rw [price_formula]
  by_cases hj : stop r j < Y r
  · simp only [show (k-Z r)/32=j by rfl, ite_eq_left hj]
    by_cases hzero : used r j extra = 0
    · have eq : packetPrice r extra j k = ordinaryPrice r k := by
        unfold packetPrice
        rw [hzero]
        rfl
      rw [eq, min_self]
      exact undamped
    have positive : 0 < used r j extra := Nat.pos_of_ne_zero hzero
    rw [Nat.cast_min]
    apply le_min undamped
    obtain ⟨B, w, sub, info, tab⟩ :=
      table_state_of_groups groups v bits hn row a j (t:=used r j extra) le_rfl
    have bound_l := cutoff_le_start bits (r:=r) (j:=j) (t:=used r j extra) le_rfl
    have hwk (q : ℕ) (hq : q ∈ B) : w q ≤ k :=
      ((info q hq).2.2.2.2.trans bound_l).trans jk.1
    have hwY (q : ℕ) (hq : q ∈ B) : w q ≤ Y r-stop r j+256 :=
      (info q hq).2.2.2.2.trans ((used_bounds le_rfl).2 positive).2.2
    have bound := fee_packet (Q:=Grid.Q) (n:=n) (a:=a) (p:=p) (k:=k) (c:=stop r j) (Y:=Y r)
      (by unfold z; positivity) (nat_z (hard_valid v)) lower (hi'.le.trans (by exact_mod_cast Nat.succ_le_of_lt jk.2))
      hj (fun q hq => (info q hq).1) (fun q hq => (info q hq).2.1)
      (fun q hq => (info q hq).2.2.1)
      (fun q hq => ⟨hwk q hq, (Z_lower (hard_valid v)).trans (info q hq).2.2.2.1, hwY q hq⟩)
      lp (packet_readout tab pr topi sc (prime_coprime_prior pr left (bound_l.trans jk.1)))
    exact bound
  · simpa only [show (k-Z r)/32=j by rfl, ite_eq_right hj] using undamped


theorem row_of_packets_of_groups (prefixError : MarkPrefixBound) {extra : ℕ}
    (groups : GroupCertificates extra) {r : Row} (v : Valid r)
    (bits : r.bits = 12) {precision : Precision} {bounds : ℕ → ℕ → ℕ}
    (checked : ∀ j < packetCount r, checkPacket r extra precision bounds j = true)
    (margin : PacketMargin r (cost r precision bounds)) {n : ℕ}
    (row : InFiniteScore r.lo r.hi n) : HoldsAt n := by
  have b0 := v.bitsMin
  have b1 := v.bitsMax
  apply row_of_cells_of_score_with_prefix prefixError (bits:=r.bits)
    (by have := v.loMin; omega) v.hiMax (by omega) (by omega) row (cost r precision bounds)
  · intro a _ k kl ku prime hp
    let j := (k-Z r)/32
    have legal : j < packetCount r := packet_index kl ku
    obtain ⟨out, ran, bounded⟩ := packet_sound (checked j legal)
    have ends := packet_edges kl
    have hprice : price r extra k ≤ cost r precision bounds k :=
      (quote_eq v kl ku ran).le.trans (quote_le_of_checkAt ends.1 ends.2 bounded)
    apply (prices_of_groups groups v bits row (n_large v.loMin row) a k kl ku prime hp).trans
    exact_mod_cast hprice
  · exact margin


end

end OppermannP2.HalfGreaves.MixedPhysical

namespace OppermannP2.HalfGreaves.MixedFamily

open FullExact (packetCount PacketMargin)
open MixedGroups (packedRun)
open SubpacketBound (Bounds Precision checkAt)
open CachedProfile (Request)

noncomputable section
set_option maxRecDepth 10000

attribute [local irreducible] column checkColumn MixedPhysical.checkPacket

theorem row_of_columns_of_groups (prefixError : MarkPrefixBound)
    {size : ℕ} {p : Profile size} {precision : Precision} {bounds : Bounds size} (i : Fin size)
    (groups : MixedPhysical.GroupCertificates (p.extra i))
    (checked : ∀ c < packetCount (p.row i), checkColumn p precision bounds c = true)
    (margin : PacketMargin (p.row i) (MixedPhysical.cost (p.row i) precision (bounds i)))
    {n : ℕ} (row : InFiniteScore (p.row i).lo (p.row i).hi n) : HoldsAt n := by
  apply MixedPhysical.row_of_packets_of_groups prefixError groups (p.valid i) (p.bits i) _ margin row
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

#print axioms row_of_columns_of_groups

end
end OppermannP2.HalfGreaves.MixedFamily
