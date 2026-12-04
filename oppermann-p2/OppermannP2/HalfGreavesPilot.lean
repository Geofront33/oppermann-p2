import OppermannP2.HalfGreavesArchive
import OppermannP2.HalfGreavesPacketReplay

/-! A smaller first-row replay. It uses 256-score marked packets and only
four exact softened blocks between scores 1152 and 1664. -/

namespace OppermannP2.HalfGreaves.Pilot

open Finset LegendreP2
open LegendreP2.FiniteSieve
open LegendreP2.Greaves (soften packetFactor)
open LegendreP2.Greaves.First (prior cell cell_certificate prior_union bucket_disjoint)
open LegendreP2.Cutpoints (edge)
open LegendreP2.MarkBuckets (bucket)
open Recurrence
open private bucket_iff from LegendreP2.GreavesMarkSum
open private lower_pow from LegendreP2.GreavesBank
open private score_lt_edge from OppermannP2.HalfGreavesMarks
open private packetRate_bounds from OppermannP2.HalfGreavesPacketReplay

noncomputable section

abbrev lo : ℕ := 7040
abbrev hi : ℕ := 7168
abbrev Y : ℕ := 7040
abbrev top : ℕ := 7551
abbrev Z : ℕ := 1152
abbrev z : ℝ := 2^9

def start (j : ℕ) := Z + 256*j
def stop (j : ℕ) := start j + 256
def used (j : ℕ) : ℕ :=
  if stop j < Y then min 4 ((min (start j) (Y-stop j+256)-Z)/128) else 0
def edgeAt (i : ℕ) := Z+128*i
def rawGroup (i : ℕ) : Group := (cell (edgeAt i) (edgeAt (i+1))).group
theorem score_raw (i : ℕ) : (rawGroup i).score = edgeAt (i+1) := rfl

def softened (j i : ℕ) : Group :=
  soften Grid.Q (Y-stop j+256-edgeAt (i+1)) (Y-stop j) (rawGroup i)

def blocks (j t : ℕ) : List Group := (List.range t).map (softened j)
def dense (j t : ℕ) : Table :=
  (blocks j t).foldl (fun tab b => step Grid.Q top b tab) (hardTable lo 224)

private theorem used_bound {j t : ℕ} (ht : t ≤ used j) :
    t ≤ 4 ∧ (0 < t → stop j < Y ∧ edgeAt t ≤ start j ∧ edgeAt t ≤ Y-stop j+256) := by
  unfold used at ht
  split at ht
  · have h1 := ht.trans (min_le_left _ _)
    have h2 := ht.trans (min_le_right _ _)
    have h2' := (Nat.le_div_iff_mul_le (by decide : 0 < 128)).mp h2
    refine ⟨h1, fun p => ⟨by assumption, ?_, ?_⟩⟩
    · have := min_le_left (start j) (Y-stop j+256)
      unfold edgeAt
      omega
    · have := min_le_right (start j) (Y-stop j+256)
      unfold edgeAt
      omega
  · omega

private theorem cutoff_le_start {j t : ℕ} (ht : t ≤ used j) : edgeAt t ≤ start j := by
  by_cases pos : 0 < t
  · exact ((used_bound ht).2 pos).2.1
  · have t0 : t=0 := by omega
    simp [edgeAt, start, t0]

private theorem with_edge_z : edge (Z:ℕ) = z := by
  norm_num [edge, show (1152:ℝ)/128=(9:ℕ) by norm_num, Real.rpow_natCast]

private theorem nat_z : (256:ℝ) ≤ LegendreP2.Greaves.score z := by
  rw [score_pow_two]
  norm_num

private def State (n a j i : ℕ) (tab : Table) : Prop :=
  ∃ (B : Finset ℕ) (w : ℕ → ℕ), B ⊆ prior (edgeAt i) ∧
    (∀ q∈B, q.Prime ∧ q ≠ 2 ∧ q^128≤2^(w q) ∧ Z≤w q ∧ w q≤edgeAt i) ∧
    WeightedSound Grid.Q (SieveMass.halfInterval n a) (2 * halfRadius n : ℕ) top
      (prior (edgeAt i)) (fun m => hardWeight n a (Nat.primesBelow ⌈z⌉₊) m *
        packetFactor B (fun q => packetRate Y (stop j) (w q)) m) tab

private theorem table_state {n : ℕ} (hn : 511 ≤ n) (row : InFiniteScore lo hi n)
    (a j : ℕ) {t : ℕ} (ht : t ≤ used j) :
    State n a j t (dense j t) := by
  classical
  induction t with
  | zero =>
    refine ⟨∅, fun _ => 0, empty_subset _, by simp, ?_⟩
    have h := hardTable_for_cutoff hn (by decide) row (by decide : 2 ≤ 9) (by decide) a
    have hc : prior (edgeAt 0) = Nat.primesBelow ⌈z⌉₊ := by
      unfold prior
      exact congrArg (fun x : ℝ => Nat.primesBelow ⌈x⌉₊) with_edge_z
    rw [hc]
    simpa [dense, blocks, packetFactor] using h
  | succ i ih =>
    have bounded := used_bound ht
    have rY := (bounded.2 (by omega)).1
    have ib : edgeAt (i+1) ≤ 2816 := by change 1152+128*(i+1) ≤ 2816; omega
    have ir : 0 < edgeAt (i+1) := by change 0 < 1152+128*(i+1); omega
    let S := bucket (edgeAt i) (edgeAt (i+1))
    have cert : LegendreP2.Greaves.GroupCertificate Grid.Q top S (rawGroup i) 1 :=
      cell_certificate ir ib
    obtain ⟨B, w, sub, info, old⟩ := ih (by omega)
    have dis : Disjoint S (prior (edgeAt i)) := bucket_disjoint
    let w' (q : ℕ) := if q∈S then edgeAt (i+1) else w q
    have dist : Disjoint B S := dis.symm.mono_left sub
    have val (q : ℕ) (hq : q∈B) : w' q = w q := by
      simp [w', fun hh => disjoint_left.mp dist hq hh]
    have rate (m : ℕ) :
        packetFactor B (fun q => packetRate Y (stop j) (w' q)) m =
          packetFactor B (fun q => packetRate Y (stop j) (w q)) m := by
      unfold packetFactor
      apply prod_congr rfl
      intro q hq
      change 1-packetRate Y (stop j) (w' q) = 1-packetRate Y (stop j) (w q)
      rw [val q (mem_filter.mp hq).1]
    have old' : WeightedSound Grid.Q (SieveMass.halfInterval n a) (2 * halfRadius n : ℕ) top
        (prior (edgeAt i)) (fun m => hardWeight n a (Nat.primesBelow ⌈z⌉₊) m *
          packetFactor B (fun q => packetRate Y (stop j) (w' q)) m) (dense j i) := by
      simpa only [rate] using old
    have new := packetStep old' (fun _ hp => (Nat.mem_primesBelow.mp hp).2) sub dis cert
      (by decide) rY (by rw [score_raw]; change 256 ≤ 1152+128*(i+1); omega)
      (fun q hq => by rw [val q hq]; exact packetRate_bounds rY ((by decide : 256≤Z).trans (info q hq).2.2.2.1))
      (fun q hq => by simp [w', hq, score_raw])
    have uni := prior_union (by unfold edgeAt; omega : edgeAt i ≤ edgeAt (i+1))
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
        have q512 : (512:ℝ) ≤ q := by
          have edgeLow : edge (Z:ℕ) ≤ edge (edgeAt i:ℕ) := by
            unfold edge
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            exact div_le_div_of_nonneg_right (by exact_mod_cast (by unfold edgeAt; omega : Z ≤ edgeAt i))
              (by norm_num)
          rw [with_edge_z] at edgeLow
          have h512 : z = 512 := by norm_num
          exact h512 ▸ edgeLow.trans hs.2.1
        have ne : q ≠ 2 := by intro bad; subst q; norm_num at q512
        simp only [w', ite_eq_left h]
        exact ⟨hs.1, ne, cert.scored q h, by unfold edgeAt; omega, le_rfl⟩
    · simpa only [dense, softened, score_raw, blocks, List.range_succ, List.map_append, List.foldl_append,
        List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] using new

def address (k : ℕ) : ℕ := 4*((k+4)/4)
def ordinaryPrice (k : ℕ) : ℕ :=
  Elementary.up ((Y-k)*((hardTable lo 224).pos (address k)).toNat) Y
def packetPrice (j k : ℕ) : ℕ :=
  Elementary.up ((Y-k)*((dense j (used j)).pos (address k)).toNat) Y
def priceAt (k j : ℕ) (a b : ℤ) : ℕ :=
  if stop j < Y then
    min (Elementary.up ((Y-k)*a.toNat) Y) (Elementary.up ((Y-k)*b.toNat) Y)
  else Elementary.up ((Y-k)*a.toNat) Y

def price (k : ℕ) : ℕ :=
  let j := (k-Z)/256
  priceAt k j ((hardTable lo 224).pos (address k)) ((dense j (used j)).pos (address k))

theorem price_at_def (k : ℕ) :
    price k = priceAt k ((k-Z)/256) ((hardTable lo 224).pos (address k))
      ((dense ((k-Z)/256) (used ((k-Z)/256))).pos (address k)) := rfl

theorem price_formula (k : ℕ) :
    price k = (let j := (k-Z)/256
      if stop j < Y then min (ordinaryPrice k) (packetPrice j k) else ordinaryPrice k) := rfl

private theorem prime_coprime_prior {p u k : ℕ} (hp : p.Prime) (hk : edge k ≤ p)
    (hu : u ≤ k) : ∀ q∈prior u, p.Coprime q := by
  intro q hq
  obtain ⟨hq, hpr⟩ := Nat.mem_primesBelow.mp hq
  have ed : edge u ≤ edge k := Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (by exact_mod_cast hu) (by norm_num))
  exact (Nat.coprime_primes hp hpr).mpr <| ne_of_gt
    (Nat.cast_lt.mp ((Nat.lt_ceil.mp hq).trans_le (ed.trans hk)))

private theorem charge_cap {P : Finset ℕ} {score : ℕ→ℝ} {k V y : ℝ} {p : ℕ}
    (rough : ∀ q∈P, V ≤ score q) (low : k ≤ score p) (up : score p < y) :
    Greaves.charge P score V y p ≤ y-k := by
  unfold Greaves.charge
  rw [ite_eq_left up]
  have prod : (∏ q ∈ P.filter (· < p), min 1 ((score q-V)/(y-score p))) ≤ 1 :=
    prod_le_one₀
      (fun q hq => le_min (by norm_num)
        (div_nonneg (sub_nonneg.mpr (rough q (mem_filter.mp hq).1)) (sub_nonneg.mpr up.le)))
      (fun _ _ => min_le_left _ _)
  have h := mul_le_mul_of_nonneg_left prod (sub_nonneg.mpr up.le)
  linarith

private theorem fee_ordinary {n a p k : ℕ} (lower : (k:ℝ) ≤ Greaves.score p)
    (mark : Greaves.score p < Y)
    (table : normalizedPacket Grid.Q n a p z ∅ (fun _ => 0) ≤
      ((hardTable lo 224).pos (address k)).toNat) :
    markPrice Grid.Q n a p z Y ≤ ordinaryPrice k := by
  classical
  have ky : k ≤ Y := by exact_mod_cast lower.trans mark.le
  have charge :
      fee n a p z Y ≤ ((Y:ℝ)-k)*weightedMultiples n a p z (packetFactor ∅ (fun _ => 0)) := by
    unfold fee weightedMultiples
    rw [mul_sum]
    apply sum_le_sum
    intro m hm
    by_cases div : p ∣ m
    · simp only [ite_eq_left div, packetFactor, filter_empty, prod_empty, mul_one]
      have rough (q : ℕ) (hq : q ∈ m.primeFactors) : (256:ℝ) ≤ Greaves.score q :=
        nat_z.trans (Greaves.score_mono (by norm_num : 0<z) ((SievePointwise.mem_halfSupport.mp hm).2
          q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)))
      simpa only [mul_comm ((Y:ℝ)-k)] using mul_le_mul_of_nonneg_left
        (charge_cap rough lower mark) (peak_nonneg n a m)
    · simp [div]
  let cap := ((hardTable lo 224).pos (address k)).toNat
  have cmp :
      (p:ℝ)*((Grid.Q:ℝ)/(2*halfRadius n:ℕ))*fee n a p z Y ≤ ((Y:ℝ)-k)*cap := calc
    _ ≤ (p:ℝ)*((Grid.Q:ℝ)/(2*halfRadius n:ℕ))*
        (((Y:ℝ)-k)*weightedMultiples n a p z (packetFactor ∅ (fun _ => 0))) :=
      mul_le_mul_of_nonneg_left charge (by positivity)
    _ = ((Y:ℝ)-k)*normalizedPacket Grid.Q n a p z ∅ (fun _ => 0) := by
      unfold normalizedPacket
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left table (sub_nonneg.mpr (by exact_mod_cast ky))
  refine (div_le_div_of_nonneg_right cmp (by norm_num)).trans ?_
  have h := LegendreP2.FiniteTriangle.up_real ((Y-k)*cap) Y (by decide)
  simpa only [Nat.cast_mul, Nat.cast_sub ky, ordinaryPrice, cap] using h

/-- The two physical half windows can use the same marking words, since
the hard seed and its softened recurrence hold for every translation. -/
theorem prices {n : ℕ} (row : InFiniteScore lo hi n) (hn : 511 ≤ n)
    (a k : ℕ) (kl : Z ≤ k) (ku : k < Y) (p : ℕ) (hp : p ∈ bucket k (k+1)) :
    markPrice Grid.Q n a p z Y ≤ price k := by
  obtain ⟨pr, left, right⟩ := bucket_iff.mp hp
  have lp : 2^k ≤ p^128 := (lower_pow p k).mpr left
  have lower : (k:ℝ) ≤ Greaves.score p := by
    unfold Greaves.score
    have h := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2)
      (by exact_mod_cast pr.pos)).mpr left
    linarith
  have hi' := (score_lt_edge pr (k+1:ℕ)).mpr right
  have mark : Greaves.score p < Y := hi'.trans_le (by exact_mod_cast Nat.succ_le_of_lt ku)
  have sc : p^128 ≤ 2^address k :=
    (scored_iff _ _).mpr (right.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_div_of_nonneg_right (by exact_mod_cast (by unfold address; omega : k+1 ≤ address k)) (by norm_num))))
  have topi : address k ≤ top := by
    change k < 7040 at ku
    change 4*((k+4)/4) ≤ 7551
    omega
  let j := (k-Z)/256
  have jk : start j ≤ k ∧ k < stop j := by dsimp [j, start, stop]; omega
  have zr : prior Z = Nat.primesBelow ⌈z⌉₊ := by unfold prior; rw [with_edge_z]
  have hard := hardTable_for_cutoff hn (by decide) row (by decide : 2≤9) (by decide) a
  have htab : WeightedSound Grid.Q (SieveMass.halfInterval n a) (2*halfRadius n:ℕ) top
      (prior Z) (fun m => hardWeight n a (Nat.primesBelow ⌈z⌉₊) m *
        packetFactor ∅ (fun _ => 0) m) (hardTable lo 224) := by
    rw [zr]
    simpa [packetFactor] using hard
  have undamped := fee_ordinary lower mark
    (packet_readout htab pr topi sc (prime_coprime_prior pr left kl))
  rw [price_formula]
  by_cases hj : stop j < Y
  · simp only [show (k-Z)/256=j by rfl, ite_eq_left hj]
    by_cases hzero : used j = 0
    · simpa [packetPrice, hzero, dense, blocks, ordinaryPrice] using undamped
    have positive : 0 < used j := Nat.pos_of_ne_zero hzero
    rw [Nat.cast_min]
    apply le_min undamped
    obtain ⟨B, w, sub, info, tab⟩ :=
      table_state hn row a j (t:=used j) le_rfl
    have bound_l := cutoff_le_start (j:=j) (t:=used j) le_rfl
    have hwk (q : ℕ) (hq : q ∈ B) : w q ≤ k :=
      ((info q hq).2.2.2.2.trans bound_l).trans jk.1
    have hwY (q : ℕ) (hq : q ∈ B) : w q ≤ Y-stop j+256 :=
      (info q hq).2.2.2.2.trans ((used_bound le_rfl).2 positive).2.2
    have bound := fee_packet (Q:=Grid.Q) (n:=n) (a:=a) (p:=p) (k:=k) (c:=stop j) (Y:=Y)
      (by norm_num : 0<z) nat_z lower (hi'.le.trans (by exact_mod_cast Nat.succ_le_of_lt jk.2))
      hj (fun q hq => (info q hq).1) (fun q hq => (info q hq).2.1)
      (fun q hq => (info q hq).2.2.1)
      (fun q hq => ⟨hwk q hq, ((by decide : 256≤Z).trans (info q hq).2.2.2.1), hwY q hq⟩)
      lp (packet_readout tab pr topi sc (prime_coprime_prior pr left (bound_l.trans jk.1)))
    exact bound
  · simpa only [show (k-Z)/256=j by rfl, ite_eq_right hj] using undamped

end

end OppermannP2.HalfGreaves.Pilot
