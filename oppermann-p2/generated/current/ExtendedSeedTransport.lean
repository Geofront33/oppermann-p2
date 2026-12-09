import ExtendedHardWords
import RebasedWheelSeed
import ResidualAffineOps
import OppermannP2.HalfTerminalSharedHardEndpoint

/-! Transport the already verified ordinary prefix to an enlarged address table. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebased

open LegendreP2 FiniteSieve SimdWords
open FiniteSieve.Packed (Pair)
open Finset
open HalfTerminalSharedWheel.Split (initialWords)
open CoupledLattice.Packed (joinWords joinWords_get minimum_digit)
open HalfJoint (hardMass)
open HalfJoint.ImplicitGroups (MassEdgeBound)
open HalfTerminalFive.RefinedImplicit (layout_certifies)
open HalfTerminalFive Shared
open private capped_atSign cappedLane from RebasedOrdinary

set_option maxRecDepth 1800
set_option maxHeartbeats 500000

def liftTable (shift : ℕ) (t : Table) : Table :=
  ⟨fun s => t.pos (s-shift),fun s => t.neg (s-shift)⟩

theorem liftTable_atSign (shift : ℕ) (t : Table) (u : Bool) (s : ℕ) :
    (liftTable shift t).atSign u s = t.atSign u (s-shift) := by cases u <;> rfl

def SignedMonotone (t : Table) : Prop :=
  ∀ ⦃s t' : ℕ⦄, s≤t' → t'≤terminalHigh → ∀ u, t.atSign u s≤t.atSign u t'

private theorem addterm_mono {a b : ℤ} (le : a≤b) (g : Group) (j : ℕ) :
    addterm Grid.Q g a j≤addterm Grid.Q g b j := by
  unfold addterm ceilZ
  have product : a*(if a≥0 then g.high j else g.low j : ℕ) ≤ b*(if b≥0 then g.high j else g.low j : ℕ) := by
    by_cases nonnegA : 0≤a
    · rw [ite_eq_left nonnegA, ite_eq_left (nonnegA.trans le)]
      exact mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)
    · rw [ite_eq_right nonnegA]
      by_cases nonnegB : 0≤b
      · rw [ite_eq_left nonnegB]
        exact (mul_nonpos_of_nonpos_of_nonneg (by omega) (Nat.cast_nonneg _)).trans
          (mul_nonneg nonnegB (Nat.cast_nonneg _))
      · rw [ite_eq_right nonnegB]
        exact mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)
  exact neg_le_neg (Int.ediv_le_ediv (by decide) (neg_le_neg product))

private theorem scan_le_of_reads {g : Group} {left right : Table} {u : Bool} {s t j : ℕ}
    (reads : ∀ k≤j, ∀ sign, left.atSign sign (s+k*g.score)≤right.atSign sign (t+k*g.score)) :
    (scan Grid.Q g left u s j).1≤(scan Grid.Q g right u t j).1 ∧
      (scan Grid.Q g left u s j).2≤(scan Grid.Q g right u t j).2 := by
  induction j with
  | zero =>
    cases u
    · have base := reads 0 (Nat.zero_le _) false
      exact ⟨by simpa only [scan, Nat.zero_mul, Nat.add_zero] using base, le_rfl⟩
    · have base := reads 0 (Nat.zero_le _) true
      exact ⟨by simpa only [scan, Nat.zero_mul, Nat.add_zero] using base,
        by simpa only [scan, Table.atSign, ite_true, Nat.zero_mul, Nat.add_zero] using base⟩
  | succ j ih =>
    obtain ⟨sum, minimum⟩ := ih (fun k hk => reads k (hk.trans (Nat.le_succ _)))
    have next := add_le_add sum (addterm_mono (reads _ le_rfl (flip u (j+1))) g (j+1))
    refine ⟨next,?_⟩
    simp only [scan]
    split <;> first | exact min_le_min minimum next | exact minimum

private theorem scan_best_le {g : Group} {table : Table} {u : Bool} {s k j : ℕ} (order : k≤j) :
    (scan Grid.Q g table u s j).2≤(scan Grid.Q g table u s k).2 := by
  induction j, order using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    apply le_trans _ ih
    simp only [scan]
    split <;> first | exact min_le_left _ _ | exact le_rfl

private theorem best_mono {t : Table} (monotone : SignedMonotone t) (g : Group) (positive : 0<g.score)
    {a b : ℕ} (order : a≤b) (live : b≤terminalHigh) (u : Bool) :
    best Grid.Q terminalHigh g t u a≤best Grid.Q terminalHigh g t u b := by
  unfold best
  by_cases empty : g.size=0
  · simp only [ite_eq_left empty]
    exact monotone order live u
  · simp only [ite_eq_right empty]
    let j := min g.size ((terminalHigh-b)/g.score)
    have rank : j ≤ min g.size ((terminalHigh-a)/g.score) :=
      min_le_min le_rfl (Nat.div_le_div_right (Nat.sub_le_sub_left order _))
    apply (scan_best_le rank).trans
    apply (scan_le_of_reads (j:=j) ?_).2
    intro k hk sign
    have fits : k*g.score≤terminalHigh-b :=
      (Nat.le_div_iff_mul_le positive).mp (hk.trans (min_le_right ..))
    exact monotone (Nat.add_le_add_right order _) (by omega) sign

private theorem step_atSign {t : Table} {g : Group} {Q top s : ℕ} (u : Bool) (live : s≤top) :
    (step Q top g t).atSign u s = best Q top g t u s := by
  have fit := Nat.lt_succ_of_le live
  cases u <;> simp only [step, Table.atSign, Bool.false_eq_true, ite_false, ite_true,
    Array.getElem?_eq_getElem, Array.size_ofFn, fit, Array.getElem_ofFn, Option.getD_some]

theorem step_monotone {t : Table} (monotone : SignedMonotone t) {g : Group} (positive : 0<g.score) :
    SignedMonotone (step Grid.Q terminalHigh g t) := by
  intro a b order live u
  rw [step_atSign u (order.trans live),step_atSign u live]
  exact best_mono monotone g positive order live u

/-- Every old rank remains available. Its left-padded child reads no farther right
than the corresponding child in the original table. -/
theorem lifted_step_le (shift : ℕ) {t : Table} (monotone : SignedMonotone t)
    {g : Group} (positive : 0<g.score) (u : Bool) {s : ℕ} (live : s≤33536+shift+511) :
    (cappedStep Grid.Q (33536+shift) terminalHigh g (liftTable shift t)).atSign u s ≤
      best Grid.Q terminalHigh g t u (s-shift) := by
  rw [capped_atSign]
  unfold cappedLane best
  by_cases empty : g.size=0
  · simp only [ite_eq_left empty, liftTable_atSign]
    exact le_rfl
  · simp only [ite_eq_right empty]
    let j := min g.size ((terminalHigh-(s-shift))/g.score)
    have room : terminalHigh-(s-shift)≤33536+shift+511-s := by
      change 33536+511-(s-shift)≤_
      omega
    have rank : j ≤ min g.size (min ((33536+shift+511-s)/g.score) (terminalHigh/g.score)) := by
      apply le_min (min_le_left ..)
      apply le_min
      · exact (min_le_right ..).trans (Nat.div_le_div_right room)
      · exact (min_le_right ..).trans (Nat.div_le_div_right (Nat.sub_le ..))
    apply (scan_best_le rank).trans
    apply (scan_le_of_reads (j:=j) ?_).2
    intro k hk sign
    rw [liftTable_atSign]
    have fits : k*g.score≤terminalHigh-(s-shift) :=
      (Nat.le_div_iff_mul_le positive).mp (hk.trans (min_le_right ..))
    have oldLive : s-shift≤terminalHigh := wheelAddress_live (shift:=shift) live
    exact monotone (by omega) (by omega) sign

def liftPacked (shift : ℕ) (t : Pair) : Pair :=
  ⟨joinWords shift (splat shift (digit t.a 0)) t.a,
   joinWords shift (splat shift (digit t.b 0)) t.b⟩

theorem liftPacked_table (shift : ℕ) (t : Pair) :
    Simd.wordTable Simd.words (liftPacked shift t) = liftTable shift (Simd.wordTable Simd.words t) := by
  have get (word s : ℕ) : digit (joinWords shift (splat shift (digit word 0)) word) s = digit word (s-shift) := by
    rw [joinWords_get]
    by_cases left : s<shift
    · rw [ite_eq_left left, digit_splat _ _ _ (digit_lt _ _), ite_eq_left left, Nat.sub_eq_zero_of_le left.le]
    · exact ite_eq_right left
  simp only [Simd.wordTable,Simd.words,liftPacked,liftTable,get]

structure LiftedSeedSound (shift n A lower : ℕ) (P : Finset ℕ) (t : Table) : Prop where
  ordered : SignedMonotone t
  physical : OrdinarySound Grid.Q n A (33536+shift) lower P (liftTable shift t)

private theorem packed_best_agrees {top : ℕ} {g : Group} {before after : Pair}
    (positive : 0<g.score) (checked : Simd.stage Simd.words top g before=some after)
    (s : ℕ) (fit : s≤top) (u : Bool) :
    best Grid.Q top g (Simd.wordTable Simd.words before) u s = (Simd.wordTable Simd.words after).atSign u s := by
  have agrees := Simd.stage_agrees Simd.words_correct positive (fun _ _ => ⟨rfl,rfl⟩) checked s fit
  rw [←step_atSign u fit]
  cases u
  · exact agrees.2
  · exact agrees.1

theorem lifted_step_sound {shift n A lower : ℕ} {P B : Finset ℕ} {g : Group} {before after : Pair}
    (cert : Greaves.GroupCertificate Grid.Q terminalHigh B g 1)
    (disjoint : Disjoint P B) (primes : ∀ p∈P,p.Prime)
    (prior : LiftedSeedSound shift n A lower P (Simd.wordTable Simd.words before))
    (checked : Simd.stage Simd.words terminalHigh g before=some after) :
    LiftedSeedSound shift n A lower (P∪B) (Simd.wordTable Simd.words after) := by
  have atSign := packed_best_agrees cert.score_pos checked
  refine ⟨?_, ?_⟩
  · intro a b order live u
    rw [←atSign a (order.trans live), ←atSign b live]
    exact best_mono prior.ordered g cert.score_pos order live u
  · intro d s cell
    have physical := capped_step_sound (by decide) cert disjoint primes prior.physical cell
    have fits : s-shift≤terminalHigh := wheelAddress_live (shift:=shift) cell.live
    have upper := (lifted_step_le shift prior.ordered cert.score_pos true cell.live).trans_eq
      (atSign (s-shift) fits true)
    have lowerBound := (lifted_step_le shift prior.ordered cert.score_pos false cell.live).trans_eq
      (atSign (s-shift) fits false)
    change hardMass Grid.Q n A d (P∪B) ≤ ((liftTable shift (Simd.wordTable Simd.words after)).atSign true s:ℝ) ∧
      -hardMass Grid.Q n A d (P∪B) ≤ ((liftTable shift (Simd.wordTable Simd.words after)).atSign false s:ℝ)
    rw [liftTable_atSign, liftTable_atSign]
    exact ⟨physical.1.trans (by exact_mod_cast upper), physical.2.trans (by exact_mod_cast lowerBound)⟩

def wheelOrderCheck : Bool :=
  let cache := Simd.Cache.make terminalHigh
  let upper := Simd.Cache.blend terminalHigh initialWords.a 0
  let nextUpper := drop initialWords.a 1
  let lower := Simd.Cache.blend terminalHigh initialWords.b 0
  let nextLower := drop initialWords.b 1
  (cache.minimum upper nextUpper == some upper) && (cache.minimum lower nextLower == some nextLower)

set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000000 in
private theorem wheel_order_checked : wheelOrderCheck = true := by decide +kernel

private theorem wheelMonotone : SignedMonotone (Simd.wordTable Simd.words initialWords) := by
  have checked := wheel_order_checked
  simp only [wheelOrderCheck, Bool.and_eq_true, beq_iff_eq] at checked
  have adjacent (s : ℕ) (fit : s<terminalHigh) (u : Bool) :
      (Simd.wordTable Simd.words initialWords).atSign u s ≤
        (Simd.wordTable Simd.words initialWords).atSign u (s+1) := by
    have take (v : ℕ) : digit (Simd.Cache.blend terminalHigh v 0) s = digit v s := by
      rw [Simd.Cache.blend_eq, mix_get, ite_eq_left fit]
    cases u
    · have data := minimum_digit checked.2 fit
      rw [take, digit_drop, Nat.add_comm 1 s] at data
      have order := min_eq_right_iff.mp data.symm
      have cast : (digit initialWords.b (s+1):ℤ) ≤ digit initialWords.b s := by exact_mod_cast order
      exact neg_le_neg cast
    · have data := minimum_digit checked.1 fit
      rw [take, digit_drop, Nat.add_comm 1 s] at data
      change (digit initialWords.a s:ℤ) ≤ (digit initialWords.a (s+1):ℤ)
      exact_mod_cast min_eq_left_iff.mp data.symm
  intro a b order live u
  induction b, order using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (ih (Nat.le_of_succ_le live)).trans (adjacent b (Nat.lt_of_succ_le live) u)

theorem wheel_lifted_sound {shift n A lower : ℕ} (fit : lower ≤ 33536+shift)
    (length : (2:ℕ)^lower ≤ (HalfJoint.width n)^128) :
    LiftedSeedSound shift n A lower {2,3,5,7,11,13} (Simd.wordTable Simd.words initialWords) := by
  refine ⟨wheelMonotone, ?_⟩
  intro d s cell
  simpa only [liftTable,Simd.wordTable,Simd.words,Int.cast_natCast,Int.cast_neg,wheelAddress] using
    wheel_seed_sound fit length cell

theorem hard_prefix_lifted_sound {shift n A lower start count : ℕ} {before after : Pair}
    (fits : start+count≤2816)
    (input : LiftedSeedSound shift n A lower (Greaves.First.prior start) (Simd.wordTable Simd.words before))
    (checked : HardReplay.scan start count before=some after) :
    LiftedSeedSound shift n A lower (Greaves.First.prior (start+count)) (Simd.wordTable Simd.words after) := by
  induction count generalizing after with
  | zero =>
    change some before=some after at checked
    obtain rfl := Option.some.inj checked
    simpa only [Nat.add_zero] using input
  | succ count ih =>
    rw [HardReplay.scan] at checked
    obtain ⟨middle, previous, transition⟩ := Option.bind_eq_some_iff.mp checked
    rw [HardReplay.ops_eq,Simd.leanWords_eq] at transition
    have earlier := ih (by omega) previous
    have cert := Greaves.First.cell_certificate (upper:=terminalHigh) (a:=start+count) (b:=start+count+1)
      (by omega) (by omega)
    have next := lifted_step_sound cert Greaves.First.bucket_disjoint.symm
      (fun _ hp => (Nat.mem_primesBelow.mp hp).2) earlier transition
    rw [Greaves.First.prior_union (Nat.le_succ _)] at next
    simpa only [Nat.add_succ] using next

theorem layout_prefix_lifted_sound {shift n A lower start count : ℕ} {before after : Pair}
    (mass : MassEdgeBound)
    (input : LiftedSeedSound shift n A lower (Layout.prior start) (Simd.wordTable Simd.words before))
    (checked : HardColumns.run start before count=some after) :
    LiftedSeedSound shift n A lower (Layout.prior (start+count)) (Simd.wordTable Simd.words after) := by
  induction count generalizing after with
  | zero =>
    change some before=some after at checked
    obtain rfl := Option.some.inj checked
    simpa only [Nat.add_zero] using input
  | succ count ih =>
    rw [HardColumns.run] at checked
    obtain ⟨middle, previous, transition⟩ := Option.bind_eq_some_iff.mp checked
    rw [HardColumns.update,HardReplay.ops_eq,Simd.leanWords_eq] at transition
    have next := lifted_step_sound (layout_certifies mass (start+count)) (Layout.prior_disjoint _)
      (fun _ hp => (Nat.mem_primesBelow.mp hp).2) (ih previous) transition
    rw [Layout.prior_union] at next
    simpa only [Nat.add_succ] using next

theorem promoted_seed_sound {shift n A lower : ℕ} {hard promoted : Pair}
    (fit : lower ≤ 33536+shift) (length : (2:ℕ)^lower ≤ (HalfJoint.width n)^128)
    (mass : MassEdgeBound) (early : HardReplay.scan 474 1190 initialWords=some hard)
    (promotion : HardColumns.run 0 hard 128=some promoted) :
    OrdinarySound Grid.Q n A (33536+shift) lower (Layout.prior 128)
      (Simd.wordTable Simd.words (liftPacked shift promoted)) := by
  have wheel := wheel_lifted_sound (n:=n) (A:=A) fit length
  rw [←HalfTerminalSharedWheel.Period30030.wheelCut] at wheel
  have first := hard_prefix_lifted_sound (by decide) wheel early
  rw [show 474+1190=1664 by decide, HalfTerminalSharedWheel.Period30030.hard_cutoff,
    ←Layout.endpoint_zero] at first
  have terminal := layout_prefix_lifted_sound mass first promotion
  rw [liftPacked_table]
  intro d s cell
  exact terminal.physical cell

#print axioms lifted_step_le
#print axioms liftPacked_table
#print axioms wheel_lifted_sound
#print axioms promoted_seed_sound

end OppermannP2.HalfTerminalQuadratic.Rebased
