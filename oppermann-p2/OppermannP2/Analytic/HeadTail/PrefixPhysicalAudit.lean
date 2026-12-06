import OppermannP2.Analytic.HeadTail.PrefixSplitAudit
import OppermannP2.Analytic.ScoreSieveShiftedAssembly
import OppermannP2.Analytic.ScoreSieveWordMasksPacketGuard
import OppermannP2.Analytic.ScoreSieveWordMasksCanonicalAxes

/-! Exact conservation and key-word readback for the shortest prefix. -/

namespace OppermannP2.PrefixPhysical

open Finset
open ScoreSievePhysicalAxes ScoreSieveShiftedAssembly
open ScoreSieveWordMasks ScoreSievePhysicalPackets
open ScoreSievePhysical TentTailCount
open EulerScoreLaw (charge delta law)
open scoped Classical

noncomputable section

def cost (q : ℕ) : ℝ := delta * (charge q : ℝ)

def splitLength (target : ℝ) (xs : List ℕ) : ℕ :=
  (PrefixSplit.takeTo target (xs.map cost)).length

def shortWord (target : ℝ) (d : Finset ℕ) : List ℕ :=
  (primeWord d).take (splitLength target (primeWord d))

def longWord (target : ℝ) (d : Finset ℕ) : List ℕ :=
  (primeWord d).drop (splitLength target (primeWord d))

def prefixSelector (target : ℝ) : RowSelector :=
  fun _ d => (shortWord target d).toFinset

theorem short_append_long (target : ℝ) (d : Finset ℕ) :
    shortWord target d ++ longWord target d = primeWord d :=
  List.take_append_drop _ _

private theorem classicalToFinset (xs : List ℕ) :
    @List.toFinset ℕ (Classical.decEq ℕ) xs = xs.toFinset := by
  ext q
  simp only [List.mem_toFinset]

private theorem classicalUnion (r s : Finset ℕ) :
    (letI : DecidableEq ℕ := Classical.decEq ℕ; r ∪ s) = r ∪ s := by
  ext q
  simp only [Finset.mem_union]

theorem selector_subset (target : ℝ) (p : ℕ) (d : Finset ℕ) :
    prefixSelector target p d ⊆ d := by
  intro q hq
  have mem : q ∈ shortWord target d := List.mem_toFinset.mp hq
  rw [← primeWord_toFinset d, List.mem_toFinset]
  exact List.mem_of_mem_take mem

theorem fixed_remainder (n A B baseCap : ℕ) (markCap : ℕ → ℕ)
    (terminal : ℕ → ℤ) (target : ℝ) (large : 3 ≤ cutoff n) :
    let X := reference n
    let selector := prefixSelector target
    let key := actualKey terminal
    remainderAt n A B baseCap markCap terminal =
      ∑ c ∈ physicalSupport (supportAt X terminal baseCap markCap selector key),
        weightAt X selector key (decode (ordinarySet X) c) *
          ScoreSieveOddTent.discrepancy (B - A) A (c.1 * c.2) := by
  exact remainder_at_eq_physical n A B baseCap markCap terminal _ _ large
    (fun p _ d _ => selector_subset target p d)

set_option maxHeartbeats 800000 in
theorem fibre_key_words {n baseCap : ℕ} {terminal : ℕ → ℤ} {markCap : ℕ → ℕ}
    {target : ℝ} {a : MarkedAxes}
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (ha : a ∈ supportAt (reference n) terminal baseCap markCap
      (prefixSelector target) (actualKey terminal)) :
    let d := a.2.1 ∪ a.2.2
    (primeWord a.2.1).map (actualKey terminal) = (shortWord target d).map (actualKey terminal) ∧
    (primeWord a.2.2).map (actualKey terminal) = (longWord target d).map (actualKey terminal) := by
  dsimp only
  let d := a.2.1 ∪ a.2.2
  let key := actualKey terminal
  have facts := mem_supportAt.mp ha
  have subset : d ⊆ ordinarySet (reference n) := acceptedModuli_subset facts.2.1
  have axesMem := facts.2.2
  have shortSub : (shortWord target d).Sublist (primeWord d) := List.take_sublist _ _
  have longSub : (longWord target d).Sublist (primeWord d) := List.drop_sublist _ _
  have nodup (f : Finset ℕ) : (primeWord f).Nodup := sort_nodup _ _
  have desc (f : Finset ℕ) : (primeWord f).Pairwise (· ≥ ·) := pairwise_sort _ _
  have order (xs : List ℕ) (f : Finset ℕ)
      (small : f ⊆ d) (sublist : xs.Sublist (primeWord f)) :
      xs.Pairwise fun p q => key q ≤ key p := by
    apply key_order_of_prime_order choices ?_ (List.Pairwise.sublist sublist (desc f))
    intro p hp
    exact subset (small (by
      rw [← primeWord_toFinset f, List.mem_toFinset]
      exact sublist.subset hp))
  have join : (shortWord target d).toFinset ∪ (longWord target d).toFinset = d := by
    rw [← List.toFinset_append, short_append_long, primeWord_toFinset]
  have separate : Disjoint (shortWord target d).toFinset (longWord target d).toFinset := by
    have pair : ((shortWord target d) ++ (longWord target d)).Nodup := by
      rw [short_append_long]
      exact nodup d
    rw [Finset.disjoint_left]
    intro p hr hc
    exact (List.nodup_append.mp pair).2.2 p (List.mem_toFinset.mp hr)
      p (List.mem_toFinset.mp hc) rfl
  have axisCanonical :
      (@List.toFinset ℕ (Classical.decEq ℕ) (primeWord a.2.1),
        @List.toFinset ℕ (Classical.decEq ℕ) (primeWord a.2.2)) ∈ axes d key
        (fun i => (bin (@List.toFinset ℕ (Classical.decEq ℕ) (shortWord target d)) key i).card) := by
    simp only [classicalToFinset, primeWord_toFinset]
    change a.2 ∈ axes d key (rowCounts (prefixSelector target) key a.1 d)
    exact axesMem
  exact key_words_eq_of_axes (key := key) (d := d) (nodup a.2.1) (nodup a.2.2)
    (shortSub.nodup (nodup d)) (longSub.nodup (nodup d))
    (order _ _ subset_union_left (List.Sublist.refl _))
    (order _ _ subset_union_right (List.Sublist.refl _))
    (order _ d (Subset.rfl) shortSub) (order _ d (Subset.rfl) longSub)
    (by simpa only [classicalToFinset, classicalUnion] using join)
    (by simpa only [classicalToFinset] using separate) axisCanonical

private theorem word_mem {s : Finset ℕ} {q : ℕ} : q ∈ primeWord s ↔ q ∈ s := by
  rw [← List.mem_toFinset, primeWord_toFinset]

theorem fibre_full_key_word {n baseCap : ℕ} {terminal : ℕ → ℤ} {markCap : ℕ → ℕ}
    {target : ℝ} {a : MarkedAxes}
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (ha : a ∈ supportAt (reference n) terminal baseCap markCap
      (prefixSelector target) (actualKey terminal)) :
    (primeWord a.2.1 ++ primeWord a.2.2).map (actualKey terminal) =
      (primeWord (a.2.1 ∪ a.2.2)).map (actualKey terminal) := by
  obtain ⟨first, second⟩ := fibre_key_words choices ha
  rw [List.map_append, first, second, ← List.map_append, short_append_long]

set_option maxHeartbeats 600000 in
theorem fibre_accepted_word {n baseCap : ℕ} {terminal : ℕ → ℤ} {markCap : ℕ → ℕ}
    {target : ℝ} {a : MarkedAxes}
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (ha : a ∈ supportAt (reference n) terminal baseCap markCap
      (prefixSelector target) (actualKey terminal)) :
    LegendreP2.NestedWeights.accepted (fun l q => l - charge q) (fun l q => terminal q < l)
      (capAt baseCap markCap a.1 : ℤ) (markChecked a.1) (primeWord a.2.1 ++ primeWord a.2.2) := by
  let d := a.2.1 ∪ a.2.2
  let xs := primeWord a.2.1 ++ primeWord a.2.2
  have hd := (mem_supportAt.mp ha).2.1
  have ordinary : d ⊆ ordinarySet (reference n) := acceptedModuli_subset hd
  have xOrd (q : ℕ) (hq : q ∈ xs) : q ∈ ordinarySet (reference n) := by
    apply ordinary
    simpa only [xs, d, List.mem_append, word_mem, Finset.mem_union] using hq
  have dOrd (q : ℕ) (hq : q ∈ primeWord d) : q ∈ ordinarySet (reference n) :=
    ordinary (word_mem.mp hq)
  have equal := fibre_full_key_word choices ha
  have agree (p : ℕ) (hp : p ∈ xs) (q : ℕ) (hq : q ∈ primeWord d)
      (keyEq : actualKey terminal p = actualKey terminal q) :
      charge p = charge q ∧ terminal p = terminal q := by
    have pOrd := xOrd p hp
    have qOrd := dOrd q hq
    exact Prod.mk.inj ((actual_key_eq (mem_ordinarySet.mp pOrd).1 (mem_ordinarySet.mp qOrd).1
      (choices p pOrd) (choices q qOrd)).mp keyEq)
  exact (accepted_key_word equal agree _ _).mpr (mem_filter.mp (primeWord_mem hd)).2

private theorem eq_score_coordinates {n : ℕ} {terminal : ℕ → ℤ}
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    {p q : ℕ} (hp : p ∈ ordinarySet (reference n)) (hq : q ∈ ordinarySet (reference n))
    (same : actualKey terminal p = actualKey terminal q) :
    charge p = charge q ∧ terminal p = terminal q :=
  Prod.mk.inj ((actual_key_eq (mem_ordinarySet.mp hp).1 (mem_ordinarySet.mp hq).1
    (choices p hp) (choices q hq)).mp same)

private theorem eq_cost_words {n : ℕ} {terminal : ℕ → ℤ} {xs ys : List ℕ}
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (hx : ∀ q ∈ xs, q ∈ ordinarySet (reference n))
    (hy : ∀ q ∈ ys, q ∈ ordinarySet (reference n))
    (same : xs.map (actualKey terminal) = ys.map (actualKey terminal)) :
    xs.map cost = ys.map cost := by
  apply map_eq_of_key_eq same
  intro p hp q hq eq
  simp only [cost, (eq_score_coordinates choices (hx p hp) (hy q hq) eq).1]

private theorem short_cost_word (target : ℝ) (d : Finset ℕ) :
    (shortWord target d).map cost = PrefixSplit.takeTo target ((primeWord d).map cost) := by
  rw [shortWord, List.map_take, splitLength, ← PrefixSplit.takeTo_eq_take_length]

/-- Independent axes are admitted by the one order comparison, the
shortest-prefix selector and the original two-block budget test. -/
def LocalPair (n : ℕ) (terminal : ℕ → ℤ) (baseCap : ℕ) (markCap : ℕ → ℕ)
    (target : ℝ) (a : MarkedAxes) : Prop :=
  let r := primeWord a.2.1
  let c := primeWord a.2.2
  a.1 ∈ allMarks (reference n) ∧
    (a.2.1 ∪ a.2.2) ⊆ ordinarySet (reference n) ∧ Disjoint a.2.1 a.2.2 ∧
    (r ++ c).Pairwise (fun p q => actualKey terminal q ≤ actualKey terminal p) ∧
    PrefixSplit.takeTo target ((r ++ c).map cost) = r.map cost ∧
    LegendreP2.NestedWeights.accepted (fun l q => l - charge q) (fun l q => terminal q < l)
      (capAt baseCap markCap a.1 : ℤ) (markChecked a.1) (r ++ c)

set_option maxHeartbeats 1000000 in
theorem support_iff_local {n baseCap : ℕ} {terminal : ℕ → ℤ} {markCap : ℕ → ℕ}
    {target : ℝ} {a : MarkedAxes}
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q) :
    a ∈ supportAt (reference n) terminal baseCap markCap (prefixSelector target)
      (actualKey terminal) ↔ LocalPair n terminal baseCap markCap target a := by
  let d := a.2.1 ∪ a.2.2
  let r := primeWord a.2.1
  let c := primeWord a.2.2
  let ys := primeWord d
  let key := actualKey terminal
  have ordinary_words (ordinary : d ⊆ ordinarySet (reference n)) :
      (∀ p ∈ r ++ c, p ∈ ordinarySet (reference n)) ∧
        (∀ p ∈ ys, p ∈ ordinarySet (reference n)) := by
    constructor
    · intro p hp
      exact ordinary (by simpa only [d, r, c, List.mem_append, word_mem, Finset.mem_union] using hp)
    · intro p hp
      exact ordinary (word_mem.mp hp)
  have nd (s : Finset ℕ) : (primeWord s).Nodup := sort_nodup _ _
  have desc (s : Finset ℕ) : (primeWord s).Pairwise (· ≥ ·) := pairwise_sort _ _
  constructor
  · intro ha
    have facts := mem_supportAt.mp ha
    have ordinary : d ⊆ ordinarySet (reference n) := acceptedModuli_subset facts.2.1
    obtain ⟨xOrd, yOrd⟩ := ordinary_words ordinary
    have keyWord := fibre_full_key_word choices ha
    have rKey := (fibre_key_words choices ha).1
    have yOrder := key_order_of_prime_order choices yOrd (desc d)
    have xOrder : (r ++ c).Pairwise fun p q => key q ≤ key p := by
      have mapped : (ys.map key).Pairwise (· ≥ ·) := List.pairwise_map.mpr yOrder
      have equal : (r ++ c).map key = ys.map key := keyWord
      rw [← equal] at mapped
      exact List.pairwise_map.mp mapped
    have scoreWord := eq_cost_words choices xOrd yOrd keyWord
    have shortOrd : ∀ p ∈ shortWord target d, p ∈ ordinarySet (reference n) :=
      fun p hp => yOrd p (List.mem_of_mem_take hp)
    have rOrd : ∀ p ∈ r, p ∈ ordinarySet (reference n) :=
      fun p hp => xOrd p (List.mem_append_left _ hp)
    have shortScores := eq_cost_words choices rOrd shortOrd rKey
    have cut : PrefixSplit.takeTo target ((r ++ c).map cost) = r.map cost := by
      rw [scoreWord, shortScores, short_cost_word]
    exact ⟨facts.1, ordinary, (mem_axes.mp facts.2.2).2.1, xOrder, cut,
      fibre_accepted_word choices ha⟩
  · rintro ⟨marked, ordinary, separate, xOrder, cut, accepted⟩
    obtain ⟨xOrd, yOrd⟩ := ordinary_words ordinary
    have joined : (r ++ c).toFinset = d := by
      simp only [r, c, d, List.toFinset_append, primeWord_toFinset]
    have xNodup : (r ++ c).Nodup := by
      refine List.nodup_append.mpr ⟨nd a.2.1, nd a.2.2, ?_⟩
      intro p hp q hq equal
      subst q
      exact Finset.disjoint_left.mp separate (word_mem.mp hp) (word_mem.mp hq)
    have permutation : (r ++ c).Perm ys :=
      List.perm_of_nodup_nodup_toFinset_eq xNodup (nd d) (joined.trans (primeWord_toFinset d).symm)
    have yOrder := key_order_of_prime_order choices yOrd (desc d)
    have keyWord := sorted_key_word xOrder yOrder permutation
    have agrees (p : ℕ) (hp : p ∈ r ++ c) (q : ℕ) (hq : q ∈ ys) (same : key p = key q) :=
      eq_score_coordinates choices (xOrd p hp) (yOrd q hq) same
    have passes := (accepted_key_word keyWord agrees _ _).mp accepted
    have incl : ys ⊆ ScoreSieveFirstLayer.primesBelow (cutoff n) :=
      fun q hq => List.mem_toFinset.mp (yOrd q hq)
    have sublist := List.sublist_of_subperm_of_pairwise (List.subperm_of_subset (nd d) incl)
      (desc d) ((ScoreSieveFirstLayer.primesBelow_spec (cutoff n)).descending.imp fun h => h.le)
    have moduli : d ∈ moduliAt (reference n) terminal baseCap markCap a.1 := by
      exact mem_image.mpr ⟨ys, mem_filter.mpr
        ⟨List.mem_toFinset.mpr (List.mem_sublists'.mpr sublist), passes⟩, primeWord_toFinset d⟩
    have lengths : splitLength target ys = r.length := by
      rw [splitLength, ← eq_cost_words choices xOrd yOrd keyWord, cut, List.length_map]
    have rowKey : r.map key = (shortWord target d).map key := by
      unfold shortWord
      change r.map key = (ys.take (splitLength target ys)).map key
      rw [lengths]
      exact (key_word_take_drop keyWord.symm).1.symm
    have rowCount (i : ℕ) : (bin a.2.1 key i).card =
        rowCounts (prefixSelector target) key a.1 d i := by
      have subset := List.take_sublist (splitLength target (primeWord d)) (primeWord d)
      have equal := bin_count_eq_of_key_word (nd a.2.1) (subset.nodup (nd d)) rowKey i
      simpa only [classicalToFinset, primeWord_toFinset, rowCounts, prefixSelector, shortWord] using equal
    exact mem_supportAt.mpr ⟨marked, moduli, mem_axes.mpr
      ⟨classicalUnion _ _, separate, fun i _ => rowCount i⟩⟩

/-- The same two local tests describe physical support after decoding the
two integer axes. The decode/encode check excludes unrelated products. -/
theorem physical_support_iff_local {n baseCap : ℕ} {terminal : ℕ → ℤ} {markCap : ℕ → ℕ}
    {target : ℝ} {k : LegendreP2.FullScore.Cell}
    (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q) :
    let x := reference n
    let source := supportAt x terminal baseCap markCap (prefixSelector target) (actualKey terminal)
    k ∈ physicalSupport source ↔
      LocalPair n terminal baseCap markCap target (decode (ordinarySet x) k) ∧
        encode (decode (ordinarySet x) k) = k := by
  dsimp only
  rw [mem_physicalSupport (fun _ h => admissible_at large h) (ordinarySet_primes _),
    support_iff_local choices]

theorem encode_decode_iff_squarefree (ordinary : Finset ℕ) (k : LegendreP2.FullScore.Cell) :
    encode (decode ordinary k) = k ↔ Squarefree k.1 ∧ Squarefree k.2 := by
  let h := k.2.primeFactors \ ordinary
  let s := k.2.primeFactors ∩ ordinary
  have hd : Disjoint h s := by
    exact Finset.disjoint_left.mpr (fun _ a b =>
      (Finset.mem_sdiff.mp a).2 (Finset.mem_inter.mp b).2)
  have hu : h ∪ s = k.2.primeFactors := by
    ext q
    simp only [h, s, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have merged : product h * product s = product k.2.primeFactors := by
    rw [← hu]
    simp only [product, Finset.prod_union hd]
  have raw : encode (decode ordinary k) =
      (product k.1.primeFactors, product k.2.primeFactors) :=
    Prod.ext rfl merged
  rw [raw]
  constructor
  · intro equal
    have first := congrArg Prod.fst equal
    have second := congrArg Prod.snd equal
    exact ⟨first ▸ product_squarefree (fun _ hq => Nat.prime_of_mem_primeFactors hq),
      second ▸ product_squarefree (fun _ hq => Nat.prime_of_mem_primeFactors hq)⟩
  · rintro ⟨first, second⟩
    exact Prod.ext (Nat.prod_primeFactors_of_squarefree first)
      (Nat.prod_primeFactors_of_squarefree second)

set_option maxHeartbeats 800000 in
/-- A finite union of occupied rectangles can be summed with the local
mask in place of the original modulus support. -/
theorem remainder_on_cover (n A B baseCap : ℕ) (markCap : ℕ → ℕ) (terminal : ℕ → ℤ)
    (target : ℝ) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (cover : Finset LegendreP2.FullScore.Cell)
    (covers : physicalSupport (supportAt (reference n) terminal baseCap markCap
      (prefixSelector target) (actualKey terminal)) ⊆ cover) :
    let x := reference n
    remainderAt n A B baseCap markCap terminal =
      ∑ k ∈ cover,
        if LocalPair n terminal baseCap markCap target (decode (ordinarySet x) k) ∧
          Squarefree k.1 ∧ Squarefree k.2 then
          weightAt x (prefixSelector target) (actualKey terminal) (decode (ordinarySet x) k) *
            ScoreSieveOddTent.discrepancy (B - A) A (k.1 * k.2)
        else 0 := by
  dsimp only
  rw [fixed_remainder n A B baseCap markCap terminal target large]
  let source := physicalSupport (supportAt (reference n) terminal baseCap markCap
    (prefixSelector target) (actualKey terminal))
  let payoff := fun k : LegendreP2.FullScore.Cell =>
    weightAt (reference n) (prefixSelector target) (actualKey terminal) (decode (ordinarySet (reference n)) k) *
      ScoreSieveOddTent.discrepancy (B - A) A (k.1 * k.2)
  have mem (k : LegendreP2.FullScore.Cell) : k ∈ source ↔
      LocalPair n terminal baseCap markCap target (decode (ordinarySet (reference n)) k) ∧
        Squarefree k.1 ∧ Squarefree k.2 := by
    dsimp only [source]
    have physical := physical_support_iff_local (baseCap := baseCap) (markCap := markCap)
      (target := target) (k := k) large choices
    dsimp only at physical
    rw [physical, encode_decode_iff_squarefree]
  calc
    ∑ k ∈ source, payoff k = ∑ k ∈ source, if k ∈ source then payoff k else 0 := by
      exact sum_congr rfl fun k hk => (ite_eq_left hk).symm
    _ = ∑ k ∈ cover, if k ∈ source then payoff k else 0 :=
      sum_subset covers fun k _ hk => ite_eq_right hk
    _ = _ := by
      exact sum_congr rfl fun k _ => by simp only [payoff, mem]

/-- With a common subtractive level shift, both tests depend on one max.
The sentinel models an untested suffix without truncating the shift. -/
theorem shifted_two_ranks {terminal : ℕ → ℤ} {checked : Bool} {r c : List ℕ}
    {level shift bound : ℕ} (legalShift : shift ≤ level)
    (scores : ∀ p ∈ r ++ c, 0 ≤ charge p ∧ 0 ≤ terminal p)
    (subtotal : score charge r ≤ bound) :
    let prefixRank : ℤ := rank terminal charge checked r
    let suffixRank := rank terminal charge (LegendreP2.NestedGeometry.«after» checked r) c
    let suffix : ℤ := if suffixRank = 0 then -(bound : ℤ) else suffixRank
    LegendreP2.NestedWeights.accepted (fun l q => l - charge q) (fun l q => terminal q < l)
        ((level - shift : ℕ) : ℤ) checked (r ++ c) ↔
      max prefixRank ((score charge r : ℤ) + suffix) - level ≤ -(shift : ℤ) := by
  dsimp only
  rw [accepted_iff_rank scores, Int.toNat_natCast, rank_append, max_le_iff, ← max_sub_sub_right,
    max_le_iff]
  unfold addRank
  split_ifs <;> omega

#print axioms fixed_remainder
#print axioms fibre_key_words
#print axioms fibre_accepted_word
#print axioms support_iff_local
#print axioms physical_support_iff_local
#print axioms remainder_on_cover
#print axioms shifted_two_ranks

end
end OppermannP2.PrefixPhysical
