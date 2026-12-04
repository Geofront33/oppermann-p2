import OppermannP2.HalfGreavesMixedGroups

/-! Physical soundness of the mixed exact and analytic Greaves table. Both
families of groups use the same weighted step and prime-block invariant. -/

namespace OppermannP2.HalfGreaves.MixedPhysical

open Finset LegendreP2
open FiniteSieve
open LegendreP2.Greaves (GroupCertificate soften packetFactor)
open LegendreP2.Greaves.First (prior prior_union bucket_disjoint)
open LegendreP2.Cutpoints (edge)
open LegendreP2.MarkBuckets (bucket)
open ExplicitPrimeEstimates (ThetaRoot)
open Recurrence
open FullExact (Row Valid start stop stored_bound packet_edges priceAt)
open MixedGroups (edgeAt edgeAt_mono groupAt group_score group_certified used usedAt usedAt_le
  edgeAt_le_cutoff softenedAt)
open Pilot (address)
open Reduced (Y top Z z hardCount ordinaryPrice)
open private hard_valid from OppermannP2.HalfGreavesFullExact
open private hard_sound fee_ordinary with_edge_z nat_z Z_lower from OppermannP2.HalfGreavesReduced
open private bucket_iff from LegendreP2.GreavesMarkSum
open private lower_pow from LegendreP2.GreavesBank
open private score_lt_edge from OppermannP2.HalfGreavesMarks
open private packetRate_bounds from OppermannP2.HalfGreavesPacketReplay
open private prime_coprime_prior from OppermannP2.HalfGreavesPilot

noncomputable section
set_option maxRecDepth 10000

def blocks (r : Row) (j t : ℕ) : List Group := (List.range t).map (softenedAt (Y r-stop r j))

def dense (r : Row) (j t : ℕ) : Table :=
  (blocks r j t).foldl (fun tab b => step Grid.Q (top r) b tab) (hardTable r.lo (hardCount r))

private theorem cutoff_eq {r : Row} (bits : r.bits = 12) : Z r = edgeAt 0 := by
  change 128*r.bits = 1536
  rw [bits]

private theorem used_bounds {r : Row} {j extra t : ℕ} (selected : t ≤ used r j extra) :
    t ≤ 40+extra ∧ (0 < t → stop r j < Y r ∧ edgeAt t ≤ start r j ∧
      edgeAt t ≤ Y r-stop r j+256) := by
  unfold used at selected
  split at selected
  · have chosen := selected.trans (usedAt_le _ _)
    refine ⟨chosen, fun positive => ⟨by assumption, ?_⟩⟩
    let cutoff := min (start r j) (Y r-stop r j+256)
    change t ≤ usedAt extra cutoff at selected
    have low : 1536 ≤ cutoff := by
      by_contra! h
      have first : cutoff-1536 = 0 := by omega
      have second : cutoff-2816 = 0 := by omega
      simp [usedAt, first, second] at selected
      omega
    have endpoint := edgeAt_le_cutoff low selected
    exact ⟨endpoint.trans (min_le_left _ _), endpoint.trans (min_le_right _ _)⟩
  · omega

private theorem cutoff_le_start {r : Row} (bits : r.bits = 12) {j extra t : ℕ}
    (selected : t ≤ used r j extra) : edgeAt t ≤ start r j := by
  by_cases positive : 0 < t
  · exact ((used_bounds selected).2 positive).2.1
  · have zero : t = 0 := by omega
    rw [zero, ← cutoff_eq bits]
    exact Nat.le_add_right _ _

/-- The tracked endpoint weights describe all softened primes consumed so far. -/
private def State (r : Row) (n a j i : ℕ) (tab : Table) : Prop :=
  ∃ (B : Finset ℕ) (w : ℕ → ℕ), B ⊆ prior (edgeAt i) ∧
    (∀ q∈B, q.Prime ∧ q ≠ 2 ∧ q^128≤2^(w q) ∧ Z r≤w q ∧ w q≤edgeAt i) ∧
    WeightedSound Grid.Q (SieveMass.halfInterval n a) (2 * halfRadius n : ℕ) (top r)
      (prior (edgeAt i)) (fun m => hardWeight n a (Nat.primesBelow ⌈z r⌉₊) m *
        packetFactor B (fun q => packetRate (Y r) (stop r j) (w q)) m) tab

private theorem state_step {r : Row} (v : Valid r) (bits : r.bits = 12) {n a j i : ℕ} {tab : Table}
    (old : State r n a j i tab) (before_end : stop r j < Y r)
    (cert : GroupCertificate Grid.Q (top r) (bucket (edgeAt i) (edgeAt (i+1))) (groupAt i) 1) :
    State r n a j (i+1) (step Grid.Q (top r) (softenedAt (Y r-stop r j) i) tab) := by
  classical
  have zlow : 256 ≤ Z r := by simp [Z, bits]
  have edge_up : edgeAt i ≤ edgeAt (i+1) := edgeAt_mono (Nat.le_succ _)
  have lower_cut : Z r ≤ edgeAt i := (cutoff_eq bits).le.trans (edgeAt_mono (Nat.zero_le i))
  let S := bucket (edgeAt i) (edgeAt (i+1))
  obtain ⟨B, w, sub, info, old⟩ := old
  have dis : Disjoint S (prior (edgeAt i)) := bucket_disjoint
  let w' (q : ℕ) := if q∈S then edgeAt (i+1) else w q
  have dist : Disjoint B S := dis.symm.mono_left sub
  have val (q : ℕ) (hq : q∈B) : w' q = w q := by
    simp [w', fun hh => disjoint_left.mp dist hq hh]
  have rate (m : ℕ) :
      packetFactor B (fun q => packetRate (Y r) (stop r j) (w' q)) m =
        packetFactor B (fun q => packetRate (Y r) (stop r j) (w q)) m := by
    unfold packetFactor
    apply prod_congr rfl
    intro q hq
    change 1-packetRate (Y r) (stop r j) (w' q) = 1-packetRate (Y r) (stop r j) (w q)
    rw [val q (mem_filter.mp hq).1]
  have old' : WeightedSound Grid.Q (SieveMass.halfInterval n a) (2 * halfRadius n : ℕ) (top r)
      (prior (edgeAt i)) (fun m => hardWeight n a (Nat.primesBelow ⌈z r⌉₊) m *
        packetFactor B (fun q => packetRate (Y r) (stop r j) (w' q)) m) tab := by
    simpa only [rate] using old
  have new := packetStep old' (fun _ hp => (Nat.mem_primesBelow.mp hp).2) sub dis cert
    (by decide) before_end (by rw [group_score]; exact zlow.trans (lower_cut.trans edge_up))
    (fun q hq => by rw [val q hq]; exact packetRate_bounds before_end (zlow.trans (info q hq).2.2.2.1))
    (fun q hq => by simp [w', hq, group_score])
  have uni := prior_union edge_up
  rw [uni] at new
  refine ⟨B∪S, w', ?_, ?_, ?_⟩
  · rw [← uni]
    exact union_subset_union sub subset_rfl
  · intro q hq
    rcases mem_union.mp hq with h | h
    · rw [val q h]
      obtain ⟨pr, ne, pow, low, up⟩ := info q h
      exact ⟨pr, ne, pow, low, up.trans edge_up⟩
    · have hs := bucket_iff.mp h
      have edgeLow : edge (Z r:ℕ) ≤ edge (edgeAt i:ℕ) := by
        unfold edge
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        exact div_le_div_of_nonneg_right (by exact_mod_cast lower_cut) (by norm_num)
      have zbig : (2:ℝ)^9 ≤ z r := pow_le_pow_right₀ (by norm_num) v.bitsMin
      rw [with_edge_z r] at edgeLow
      have q512 : (512:ℝ) ≤ q := by
        convert zbig.trans (edgeLow.trans hs.2.1) using 1
        norm_num
      have ne : q ≠ 2 := by intro bad; subst q; norm_num at q512
      simp only [w', ite_eq_left h]
      have scored : q^128 ≤ 2^edgeAt (i+1) := by simpa only [group_score] using cert.scored q h
      exact ⟨hs.1, ne, scored, lower_cut.trans edge_up, le_rfl⟩
  · simpa only [softenedAt, group_score] using new

private theorem table_state (root : ThetaRoot) {r : Row} (v : Valid r) (bits : r.bits = 12)
    {extra : ℕ} (lim : extra ≤ 60) {n : ℕ} (hn : 511 ≤ n) (row : InFiniteScore r.lo r.hi n)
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
    have end_le : edgeAt (i+1) ≤ 6656 :=
      (edgeAt_mono (bounds.1.trans (by omega : 40+extra ≤ 100))).trans (by decide)
    have cert := group_certified root height end_le
    have next := state_step v bits (ih (by omega)) cut.1 cert
    simpa only [dense, blocks, List.range_succ, List.map_append, List.foldl_append,
      List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] using next

def packetPrice (r : Row) (extra j k : ℕ) : ℕ :=
  Elementary.up ((Y r-k)*((dense r j (used r j extra)).pos (address k)).toNat) (Y r)

def price (r : Row) (extra k : ℕ) : ℕ :=
  let j := (k-Z r)/32
  priceAt r k j ((hardTable r.lo (hardCount r)).pos (address k))
    ((dense r j (used r j extra)).pos (address k))

theorem price_at_def (r : Row) (extra k : ℕ) :
    price r extra k = priceAt r k ((k-Z r)/32) ((hardTable r.lo (hardCount r)).pos (address k))
      ((dense r ((k-Z r)/32) (used r ((k-Z r)/32) extra)).pos (address k)) := rfl

private theorem price_formula (r : Row) (extra k : ℕ) :
    price r extra k = (let j := (k-Z r)/32
      if stop r j < Y r then min (ordinaryPrice r k) (packetPrice r extra j k) else ordinaryPrice r k) := rfl

/-- The mixed table bounds each marked prime's fee on either translated
half-window. -/
theorem prices (root : ThetaRoot) {r : Row} (v : Valid r) (bits : r.bits = 12)
    {extra : ℕ} (lim : extra ≤ 60) {n : ℕ} (row : InFiniteScore r.lo r.hi n) (hn : 511 ≤ n)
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
      table_state root v bits lim hn row a j (t:=used r j extra) le_rfl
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

end

end OppermannP2.HalfGreaves.MixedPhysical
