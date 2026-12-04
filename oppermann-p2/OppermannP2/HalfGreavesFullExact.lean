import OppermannP2.HalfGreavesReduced

/-! Physical transfer for the Greaves packets and exact prime blocks of width 32.
The geometry and the hard-table invariant are reused for both translations. -/

namespace OppermannP2.HalfGreaves.FullExact

open Finset LegendreP2
open LegendreP2.FiniteSieve
open LegendreP2.Greaves (soften packetFactor)
open LegendreP2.Greaves.First (prior cell cell_certificate prior_union bucket_disjoint)
open LegendreP2.Cutpoints (edge)
open LegendreP2.MarkBuckets (bucket)
open Recurrence
open Pilot (address)
open private bucket_iff from LegendreP2.GreavesMarkSum
open private lower_pow from LegendreP2.GreavesBank
open private score_lt_edge from OppermannP2.HalfGreavesMarks
open private packetRate_bounds from OppermannP2.HalfGreavesPacketReplay
open private prime_coprime_prior from OppermannP2.HalfGreavesPilot
open private hard_sound fee_ordinary with_edge_z nat_z Z_lower from OppermannP2.HalfGreavesReduced

noncomputable section

abbrev Row := Reduced.Row

open Reduced (Y top Z z hardCount)

def edgeAt (r : Row) (i : ℕ) := Z r+32*i

structure Valid (r : Row) : Prop where
  loMin : 7040 ≤ r.lo
  loMax : r.lo ≤ 15872
  hiMin : r.lo ≤ r.hi
  hiMax : r.hi ≤ r.lo+128
  aligned : 4 ∣ r.lo
  bitsMin : 9 ≤ r.bits
  bitsMax : r.bits ≤ 12
  exactGroups : edgeAt r r.groups ≤ 2816

/-- The archived 128-score rows whose prime groups stay inside the exact bank. -/
def firstFamilyRow (i : Fin 36) : Row :=
  let lo := 7040+128*i.val
  let bits := if i.val < 17 then 9 else if i.val < 27 then 10 else 11
  let groups := if 17 ≤ i.val ∧ i.val < 20 then 28 else (2816-128*bits)/32
  ⟨lo, lo+128, bits, groups⟩

theorem firstFamily_valid (i : Fin 36) : Valid (firstFamilyRow i) := by
  have hi := i.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [firstFamilyRow, edgeAt, Z]
  all_goals (try split_ifs) <;> omega

def start (r : Row) (j : ℕ) := Z r+32*j
def stop (r : Row) (j : ℕ) := start r j+32

def used (r : Row) (j : ℕ) :=
  if stop r j < Y r then min r.groups ((min (start r j) (Y r-stop r j+256)-Z r)/32) else 0

def packetCount (r : Row) := (Y r-Z r+31)/32

def rawGroup (r : Row) (i : ℕ) : Group := (cell (edgeAt r i) (edgeAt r (i+1))).group
theorem score_raw (r : Row) (i : ℕ) : (rawGroup r i).score = edgeAt r (i+1) := rfl

def softened (r : Row) (j i : ℕ) : Group :=
  soften Grid.Q (Y r-stop r j+256-edgeAt r (i+1)) (Y r-stop r j) (rawGroup r i)

def blocks (r : Row) (j t : ℕ) : List Group := (List.range t).map (softened r j)

def dense (r : Row) (j t : ℕ) : Table :=
  (blocks r j t).foldl (fun tab b => step Grid.Q (top r) b tab) (hardTable r.lo (hardCount r))

theorem packet_index {r : Row} {k : ℕ} (kl : Z r ≤ k) (ku : k < Y r) :
    (k-Z r)/32 < packetCount r := by unfold packetCount; omega

theorem packet_edges {r : Row} {k : ℕ} (kl : Z r ≤ k) :
    start r ((k-Z r)/32) ≤ k ∧ k < stop r ((k-Z r)/32) := by
  simp only [stop, start]
  omega

theorem stored_bound {r : Row} (v : Valid r) {k : ℕ} (ku : k < Y r) :
    address k ≤ top r := by
  have h := v.hiMax
  unfold address Reduced.Y top at *
  omega

private theorem used_bound {r : Row} {j t : ℕ} (ht : t ≤ used r j) :
    t ≤ r.groups ∧ (0<t → stop r j < Y r ∧ edgeAt r t ≤ start r j ∧
      edgeAt r t ≤ Y r-stop r j+256) := by
  unfold used at ht
  split at ht
  · have h1 := ht.trans (min_le_left _ _)
    have h2 := ht.trans (min_le_right _ _)
    have hd := (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mp h2
    refine ⟨h1, fun p => ⟨by assumption, ?_, ?_⟩⟩
    · have := min_le_left (start r j) (Y r-stop r j+256)
      unfold edgeAt
      omega
    · have := min_le_right (start r j) (Y r-stop r j+256)
      unfold edgeAt
      omega
  · omega

private theorem cutoff_le_start {r : Row} {j t : ℕ} (ht : t ≤ used r j) : edgeAt r t ≤ start r j := by
  by_cases pos : 0 < t
  · exact ((used_bound ht).2 pos).2.1
  · have t0 : t=0 := by omega
    simp [edgeAt, start, t0]

private def hardRow (r : Row) : Row := {r with groups := 0}

private theorem hard_valid {r : Row} (v : Valid r) : Reduced.Valid (hardRow r) := by
  refine ⟨v.loMin, v.loMax, v.hiMin, v.hiMax, v.aligned, v.bitsMin, v.bitsMax, ?_⟩
  have b := v.bitsMax
  change 128*r.bits+128*0 ≤ 2816
  omega

private def State (r : Row) (n a j i : ℕ) (tab : Table) : Prop :=
  ∃ (B : Finset ℕ) (w : ℕ → ℕ), B ⊆ prior (edgeAt r i) ∧
    (∀ q∈B, q.Prime ∧ q ≠ 2 ∧ q^128≤2^(w q) ∧ Z r≤w q ∧ w q≤edgeAt r i) ∧
    WeightedSound Grid.Q (SieveMass.halfInterval n a) (2 * halfRadius n : ℕ) (top r)
      (prior (edgeAt r i)) (fun m => hardWeight n a (Nat.primesBelow ⌈z r⌉₊) m *
        packetFactor B (fun q => packetRate (Y r) (stop r j) (w q)) m) tab

private theorem table_state {r : Row} (v : Valid r) {n : ℕ} (hn : 511 ≤ n)
    (row : InFiniteScore r.lo r.hi n) (a j : ℕ) {t : ℕ} (ht : t ≤ used r j) :
    State r n a j t (dense r j t) := by
  classical
  induction t with
  | zero =>
    refine ⟨∅, fun _ => 0, empty_subset _, by simp, ?_⟩
    have base : WeightedSound Grid.Q (SieveMass.halfInterval n a) (2*halfRadius n:ℕ) (top r)
        (prior (Z r)) (fun m => hardWeight n a (Nat.primesBelow ⌈z r⌉₊) m *
          packetFactor ∅ (fun _ => 0) m) (hardTable r.lo (hardCount r)) :=
      hard_sound (hard_valid v) hn row a
    simpa [edgeAt, dense, blocks, packetFactor] using base
  | succ i ih =>
    have bounded := used_bound ht
    have rY := (bounded.2 (by omega)).1
    have lim := v.exactGroups
    have ib : edgeAt r (i+1) ≤ 2816 := by unfold edgeAt at *; omega
    have zlow := Z_lower (hard_valid v)
    change 256 ≤ Z r at zlow
    have ir : 0 < edgeAt r (i+1) := by unfold edgeAt; omega
    let S := bucket (edgeAt r i) (edgeAt r (i+1))
    have cert : LegendreP2.Greaves.GroupCertificate Grid.Q (top r) S (rawGroup r i) 1 :=
      cell_certificate ir ib
    obtain ⟨B, w, sub, info, old⟩ := ih (by omega)
    have dis : Disjoint S (prior (edgeAt r i)) := bucket_disjoint
    let w' (q : ℕ) := if q∈S then edgeAt r (i+1) else w q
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
        (prior (edgeAt r i)) (fun m => hardWeight n a (Nat.primesBelow ⌈z r⌉₊) m *
          packetFactor B (fun q => packetRate (Y r) (stop r j) (w' q)) m) (dense r j i) := by
      simpa only [rate] using old
    have new := packetStep old' (fun _ hp => (Nat.mem_primesBelow.mp hp).2) sub dis cert
      (by decide) rY (by rw [score_raw]; unfold edgeAt; omega)
      (fun q hq => by rw [val q hq]; exact packetRate_bounds rY (zlow.trans (info q hq).2.2.2.1))
      (fun q hq => by simp [w', hq, score_raw])
    have uni := prior_union (by unfold edgeAt; omega : edgeAt r i ≤ edgeAt r (i+1))
    rw [uni] at new
    refine ⟨B∪S, w', ?_, ?_, ?_⟩
    · rw [← uni]
      exact union_subset_union sub subset_rfl
    · intro q hq
      rcases mem_union.mp hq with h | h
      · rw [val q h]
        obtain ⟨pr, ne, pow, low, up⟩ := info q h
        exact ⟨pr, ne, pow, low, up.trans (by unfold edgeAt; omega)⟩
      · have hs := bucket_iff.mp h
        have edgeLow : edge (Z r:ℕ) ≤ edge (edgeAt r i:ℕ) := by
          unfold edge
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          exact div_le_div_of_nonneg_right (by exact_mod_cast (by unfold edgeAt; omega : Z r ≤ edgeAt r i))
            (by norm_num)
        have zbig : (2:ℝ)^9 ≤ z r := pow_le_pow_right₀ (by norm_num) v.bitsMin
        rw [with_edge_z r] at edgeLow
        have q512 : (512:ℝ) ≤ q := by
          convert zbig.trans (edgeLow.trans hs.2.1) using 1
          norm_num
        have ne : q ≠ 2 := by intro bad; subst q; norm_num at q512
        simp only [w', ite_eq_left h]
        exact ⟨hs.1, ne, cert.scored q h, by unfold edgeAt; omega, le_rfl⟩
    · simpa only [dense, softened, score_raw, blocks, List.range_succ, List.map_append, List.foldl_append,
        List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] using new

open Reduced (ordinaryPrice)

def packetPrice (r : Row) (j k : ℕ) : ℕ :=
  Elementary.up ((Y r-k)*((dense r j (used r j)).pos (address k)).toNat) (Y r)
def priceAt (r : Row) (k j : ℕ) (a b : ℤ) : ℕ :=
  if stop r j < Y r then
    min (Elementary.up ((Y r-k)*a.toNat) (Y r)) (Elementary.up ((Y r-k)*b.toNat) (Y r))
  else Elementary.up ((Y r-k)*a.toNat) (Y r)

def price (r : Row) (k : ℕ) : ℕ :=
  let j := (k-Z r)/32
  priceAt r k j ((hardTable r.lo (hardCount r)).pos (address k)) ((dense r j (used r j)).pos (address k))

theorem price_at_def (r : Row) (k : ℕ) :
    price r k = priceAt r k ((k-Z r)/32) ((hardTable r.lo (hardCount r)).pos (address k))
      ((dense r ((k-Z r)/32) (used r ((k-Z r)/32))).pos (address k)) := rfl

theorem price_formula (r : Row) (k : ℕ) :
    price r k = (let j := (k-Z r)/32
      if stop r j < Y r then min (ordinaryPrice r k) (packetPrice r j k) else ordinaryPrice r k) := rfl

/-- A verified marking word bounds the physical charge on either translated
half-window, uniformly over a row with the given geometric scores. -/
theorem prices {r : Row} (v : Valid r) {n : ℕ} (row : InFiniteScore r.lo r.hi n) (hn : 511 ≤ n)
    (a k : ℕ) (kl : Z r ≤ k) (ku : k < Y r) (p : ℕ) (hp : p ∈ bucket k (k+1)) :
    markPrice Grid.Q n a p (z r) (Y r) ≤ price r k := by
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
    by_cases hzero : used r j = 0
    · have eq : packetPrice r j k = ordinaryPrice r k := by
        unfold packetPrice
        rw [hzero]
        rfl
      rw [eq, min_self]
      exact undamped
    have positive : 0 < used r j := Nat.pos_of_ne_zero hzero
    rw [Nat.cast_min]
    apply le_min undamped
    obtain ⟨B, w, sub, info, tab⟩ :=
      table_state v hn row a j (t:=used r j) le_rfl
    have bound_l := cutoff_le_start (r:=r) (j:=j) (t:=used r j) le_rfl
    have hwk (q : ℕ) (hq : q ∈ B) : w q ≤ k :=
      ((info q hq).2.2.2.2.trans bound_l).trans jk.1
    have hwY (q : ℕ) (hq : q ∈ B) : w q ≤ Y r-stop r j+256 :=
      (info q hq).2.2.2.2.trans ((used_bound le_rfl).2 positive).2.2
    have bound := fee_packet (Q:=Grid.Q) (n:=n) (a:=a) (p:=p) (k:=k) (c:=stop r j) (Y:=Y r)
      (by unfold z; positivity) (nat_z (hard_valid v)) lower (hi'.le.trans (by exact_mod_cast Nat.succ_le_of_lt jk.2))
      hj (fun q hq => (info q hq).1) (fun q hq => (info q hq).2.1)
      (fun q hq => (info q hq).2.2.1)
      (fun q hq => ⟨hwk q hq, (Z_lower (hard_valid v)).trans (info q hq).2.2.2.1, hwY q hq⟩)
      lp (packet_readout tab pr topi sc (prime_coprime_prior pr left (bound_l.trans jk.1)))
    exact bound
  · simpa only [show (k-Z r)/32=j by rfl, ite_eq_right hj] using undamped

end

end OppermannP2.HalfGreaves.FullExact
