import OppermannP2.Analytic.TailEarlyArchive
import OppermannP2.Analytic.TailA8Sound
import OppermannP2.Analytic.ExplicitPrimeEstimates
import LegendreP2.ScoredModel.Prefix1792

/-!
The complete A8 replay lives in the sibling Legendre workspace. To check
this bridge from oppermann-p2, first build its Prefix1792 target there,
then run:

    lake env zsh -c 'export LEAN_PATH="$PWD/../legendre-p2/lean/.lake/build/lib/lean:$LEAN_PATH";
      lean -o .lake/build/lib/lean/OppermannP2/Analytic/TailA8Sound.olean OppermannP2/Analytic/TailA8Sound.lean &&
      lean OppermannP2/Analytic/TailA8Upstream.lean'

The packed reverse-order format follows LegendreP2.ScoredSieveSections
(Apache-2.0), with input taken from the Oppermann checkpoint archive.
-/

namespace OppermannP2.TailA8Upstream

open Lean Elab Term Meta Command
open LegendreP2 LegendreP2.ScoredSieve
open LegendreP2.ScoredSieve.Model
open LegendreP2.Rosser.Groups.VectorWords
open LegendreP2.FiniteSieve.SimdWords

set_option pp.maxSteps 60
set_option pp.natLit false

private def readWord (data : ByteArray) (i : ℕ) : ℕ :=
  (List.range 8).foldl (fun n j => n + (data[8*i+j]!.toNat <<< (8*j))) 0

private partial def pack (data : ByteArray) (pos count : ℕ) : ℕ := Id.run do
  if count ≤ 1 then return if count == 0 then 0 else readWord data pos
  let half := count/2
  return (pack data pos half <<< (160*(count-half))) ||| pack data (pos+half) (count-half)

private def readArchive (path : String) : IO ByteArray := do
  let some dir := (System.FilePath.mk path).parent
    | throw (IO.userError "missing source directory")
  let bytes ← IO.FS.readBinFile (dir/".."/".."/"data"/"1792.bin")
  unless bytes.size == 16*levels do throw (IO.userError "unexpected A8 checkpoint size")
  return bytes

elab "a8Archive%" : term => do
  let bytes ← readArchive (← getFileName)
  return mkApp2 (mkConst ``Words.mk)
    (mkRawNatLit (pack bytes 0 levels)) (mkRawNatLit (pack bytes levels levels))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
/-- The checked replay endpoint, after comparing its two packed lanes
with the bytes read from the Oppermann archive. -/
def archivedState : Words := a8Archive%

set_option maxRecDepth 50000 in
/-- The state from the complete A8 replay from the zero state. -/
theorem checkpoint : run 1792 = some archivedState := at1792

/-- The common finite-height Chebyshev estimate supplies the two
inequalities needed for A8's prime blocks. -/
theorem butheA8_of_thetaRoot (root : ExplicitPrimeEstimates.ThetaRoot) :
    TailA8Sound.ButheA8 := by
  intro x hx hu
  have hstart : (1427:ℝ) ≤ x := (by norm_num : (1427:ℝ) ≤ 2^22).trans hx
  obtain ⟨lower, upper⟩ := root x hstart hu
  unfold DusartReduction.E at lower upper
  exact ⟨by linarith only [lower], sub_nonpos.mp upper⟩

/-- The two Boolean values select the lower and upper deviations. The
checked full checkpoint bounds the model even when the real prime
threshold includes only part of its final score group. -/
theorem physical_at_archive
    (buthe : TailA8Sound.ButheA8) (theta : DyadicPrimeMass.Theta4)
    {j : ℕ} (hj : j < levels) (side : Bool) (z : ℝ) :
    relative (atThreshold 1792 z) side j ≤
      Rosser.Groups.frac (archivedState.cell levels side j) := by
  have hp := TailA8Sound.physical buthe theta checkpoint (by decide) (v:=1792) le_rfl hj side z
  have hstate : state 1792 = archivedState := by simp [state, checkpoint]
  rw [← hstate]
  exact hp

/-- Every prime below the real cutoff occurs in the schedule when its
fourth power is at most 2^1792. -/
theorem physical_primes {p : ℕ} {z : ℝ} (hz : z^4 ≤ (2:ℝ)^1792) :
    p ∈ ((atThreshold 1792 z).map Rosser.SieveStep.prime) ↔ p.Prime ∧ (p:ℝ) < z :=
  threshold_mem hz

private def slice (word start count : ℕ) : ℕ := mix count (drop word start) 0

private theorem slice_digit {word start count j : ℕ} (h : j < count) :
    digit (slice word start count) j = digit word (start+j) := by
  simp only [slice, mix_get, ite_eq_left h, digit_drop]

private def equalOn (f g : ℕ → ℕ) (start stop : ℕ) : Prop :=
  ∀ j, start ≤ j → j < stop → f j = g j

private theorem equalOn_empty (f g : ℕ → ℕ) (start : ℕ) : equalOn f g start start := by
  intro j low high
  omega

private def equalChunk (word stop : ℕ) (g : ℕ → ℕ) (start count : ℕ) : Bool :=
  (List.range count).all (fun k => decide (digit word (stop-1-(start+k)) = g (start+k)))

private theorem equalOn_append {word pre stop first start count finish chunk : ℕ}
    {g : ℕ → ℕ}
    (earlier : equalOn (fun j => digit word (stop-1-j)) g first start)
    (bounded : decide (finish ≤ stop ∧ start ≤ finish) = true)
    (idx : finish = start+count)
    (offset : pre = stop-finish)
    (packed : slice word pre count = chunk)
    (check : equalChunk chunk finish g start count = true) :
    equalOn (fun j => digit word (stop-1-j)) g first finish := by
  intro j low high
  have bounds := of_decide_eq_true bounded
  by_cases hj : j < start
  · exact earlier j low hj
  · have a : j-start < count := by omega
    have b := (List.all_eq_true.mp check) (j-start) (List.mem_range.mpr a)
    rw [show start+(j-start)=j by omega] at b
    have inside : finish-1-j < count := by omega
    have ds := slice_digit (word:=word) (start:=pre) inside
    rw [packed, show pre+(finish-1-j)=stop-1-j by omega] at ds
    exact ds.symm.trans (of_decide_eq_true b)

private def archiveSlice (b : Bool) (start count : ℕ) : ℕ :=
  slice (archivedState.side b) (levels-(start+count)) count

elab "a8Slice%" side:num start:num count:num : term => do
  let bytes ← readArchive (← getFileName)
  let offset := if side.getNat == 0 then 0 else levels
  return mkRawNatLit (pack bytes (offset+start.getNat) count.getNat)

private def lowerPacked : ℕ := a8Slice% 0 7899 28
private def upperPacked : ℕ := a8Slice% 1 214 5926

set_option exponentiation.threshold 5000000 in
private theorem lower_slice : archiveSlice false 7899 28 = lowerPacked := rfl

set_option exponentiation.threshold 5000000 in
private theorem upper_slice : archiveSlice true 214 5926 = upperPacked := rfl

private theorem cell_eq_slice {b : Bool} {start count i packed : ℕ}
    (h : archiveSlice b start count = packed) (hi : start ≤ i) (hj : i < start+count)
    (hle : start+count ≤ levels) :
    archivedState.cell levels b i = digit packed (start+count-1-i) := by
  have haux : start+count-1-i < count := by omega
  have eq := slice_digit (word:=archivedState.side b) (start:=levels-(start+count)) haux
  change slice (archivedState.side b) (levels-(start+count)) count = packed at h
  rw [h, show levels-(start+count)+(start+count-1-i) = rev levels i by unfold rev; omega] at eq
  exact eq.symm

elab "certifyArchiveReadout%" : command => liftTermElabM do
  let bytes ← readArchive (← getFileName)
  let ns ← getCurrNamespace
  for side in [:2] do
    let (word, raw, beginAt, stop, lane) := if side == 0 then
      (``lowerPacked, ``TailEarlyArchive.lowerWord, 7899, 7927, 0) else
      (``upperPacked, ``TailEarlyArchive.upperWord, 214, 6140, levels)
    let f := .lam `j (mkConst ``Nat)
      (mkApp2 (mkConst ``digit) (mkConst word)
        (mkApp2 (mkConst ``Nat.sub) (mkRawNatLit (stop-1)) (.bvar 0))) .default
    let mut start := beginAt
    let mut before := mkApp3 (mkConst ``equalOn_empty) f (mkConst raw) (mkRawNatLit start)
    for _ in [:((stop-beginAt+15)/16)] do
      let count := min 16 (stop-start)
      let finish := start+count
      let offset := stop-finish
      let chunk := pack bytes (lane+start) count
      let name := ns ++ Name.mkSimple s!"readSide{side}Through{finish}"
      let claim := mkApp4 (mkConst ``equalOn) f (mkConst raw) (mkRawNatLit beginAt) (mkRawNatLit finish)
      let bounds ← mkEqRefl (mkConst ``Bool.true)
      let index ← mkEqRefl (mkRawNatLit finish)
      let off ← mkEqRefl (mkRawNatLit offset)
      let packed ← mkEqRefl (mkRawNatLit chunk)
      let check ← mkEqRefl (mkConst ``Bool.true)
      let proof := mkAppN (mkConst ``equalOn_append)
        #[mkConst word, mkRawNatLit offset, mkRawNatLit stop, mkRawNatLit beginAt,
          mkRawNatLit start, mkRawNatLit count, mkRawNatLit finish, mkRawNatLit chunk,
          mkConst raw, before, bounds, index, off, packed, check]
      addDecl (.thmDecl {name, type := claim, value := proof, levelParams := []})
      before := mkConst name
      start := finish

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
certifyArchiveReadout%

/-- Every address in the early base range reads the same lower deviation
from the physically checked A8 endpoint and the A10 numerical table. -/
theorem lower_cell {j : ℕ} (lo : 7899 ≤ j) (hi : j ≤ 7926) :
    archivedState.cell levels false j = TailEarlyArchive.lowerWord j :=
  (cell_eq_slice lower_slice lo (by omega) (by decide)).trans
    (readSide0Through7927 j lo (Nat.lt_succ_of_le hi))

/-- Every address in the early marked range reads the same upper deviation
from the physically checked A8 endpoint and the A10 numerical table. -/
theorem upper_cell {j : ℕ} (lo : 214 ≤ j) (hi : j ≤ 6139) :
    archivedState.cell levels true j = TailEarlyArchive.upperWord j :=
  (cell_eq_slice upper_slice lo (by omega) (by decide)).trans
    (readSide1Through6140 j lo (Nat.lt_succ_of_le hi))

open Rosser Rosser.Groups

/-- The raw lower entries bound the relative shortfall of the ordinary sieve. -/
theorem errorSM_le (buthe : TailA8Sound.ButheA8) (theta : DyadicPrimeMass.Theta4)
    {j : ℕ} (lo : 7899 ≤ j) (hi : j ≤ 7926) (z : ℝ) :
    (density mass (atThreshold 1792 z) - (model (atThreshold 1792 z)).lower j) /
        density mass (atThreshold 1792 z) ≤ frac (TailEarlyArchive.lowerWord j) := by
  have h := physical_at_archive buthe theta (j:=j) (by unfold levels; omega) false z
  rw [lower_cell lo hi] at h
  simpa [relative, error, dir, Rosser.Groups.read] using h

/-- The raw upper entries bound the relative excess used for marked primes. -/
theorem errorU_le (buthe : TailA8Sound.ButheA8) (theta : DyadicPrimeMass.Theta4)
    {j : ℕ} (lo : 214 ≤ j) (hi : j ≤ 6139) (z : ℝ) :
    ((model (atThreshold 1792 z)).upper j - density mass (atThreshold 1792 z)) /
        density mass (atThreshold 1792 z) ≤ frac (TailEarlyArchive.upperWord j) := by
  have h := physical_at_archive buthe theta (j:=j) (by unfold levels; omega) true z
  rw [upper_cell lo hi] at h
  simpa [relative, error, dir, Rosser.Groups.read] using h

/-- The early A10 heights use a real ordinary cutoff inside the checked
score 1792 range. -/
theorem early_cutoff_fits {L : ℝ} (h : TailEarlyRows.cutoffScore L ≤ 1787) :
    (Real.exp ((31/250:ℝ)*L))^4 ≤ (2:ℝ)^1792 := by
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have c : ((62/125:ℝ)*L)/Real.log 2 ≤ 1787 := Nat.ceil_le.mp h
  have gain := (div_le_iff₀ log2).mp c
  have en : Real.exp ((1792:ℕ)*Real.log 2) = (2:ℝ)^1792 := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  rw [← Real.exp_nat_mul, ← en]
  apply Real.exp_le_exp.mpr
  norm_num
  linarith only [gain, log2]

private theorem frac_mono : Monotone frac := by
  intro a b h
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

open scoped Nat

/-- The actual base deviation at real height `L` is bounded by the
archive-based maximum used in each early A10 row. -/
theorem early_errorSM_le
    (buthe : TailA8Sound.ButheA8) (theta : DyadicPrimeMass.Theta4)
    {L : ℝ} (hL : 0 ≤ L) (lo : 1782 ≤ TailEarlyRows.cutoffScore L)
    (hi : TailEarlyRows.cutoffScore L ≤ 1787) :
    let ss := atThreshold 1792 (Real.exp ((31/250:ℝ)*L))
    let j := ⌊(11/20:ℝ)*L/(Real.log 2/4)⌋₊
    errLower (model ss) (density mass ss) j ≤ frac (TailEarlyArchive.baseWord (TailEarlyRows.cutoffScore L)) := by
  obtain ⟨l,r⟩ := TailEarlyArchive.base_window hL
  obtain ⟨jl,jr⟩ := TailEarlyArchive.base_indices lo hi l r
  exact (errorSM_le buthe theta jl jr _).trans (frac_mono (TailEarlyArchive.base_max lo hi l r))

/-- The actual marked deviation at real height `L` and normalized
logarithm `t` is bounded by the archive-based maximum of its A10 bin. -/
theorem early_errorU_le
    (buthe : TailA8Sound.ButheA8) (theta : DyadicPrimeMass.Theta4)
    {L t : ℝ} (hL : 0 ≤ L) (lo : 1782 ≤ TailEarlyRows.cutoffScore L)
    (hi : TailEarlyRows.cutoffScore L ≤ 1787) {k : ℕ}
    (loc : TailEarlyArchive.binLeft k ≤ t ∧ t ≤ TailEarlyArchive.binRight k) :
    let ss := atThreshold 1792 (Real.exp ((31/250:ℝ)*L))
    let j := ⌊min (11/20-t) (2*(14/29-t))*L/(Real.log 2/4)⌋₊
    errUpper (model ss) (density mass ss) j ≤ frac (TailEarlyArchive.deviationWord (TailEarlyRows.cutoffScore L) k) := by
  obtain ⟨l,r⟩ := TailEarlyArchive.deviation_window hL loc
  obtain ⟨jl,jr⟩ := TailEarlyArchive.deviation_indices lo hi k l r
  exact (errorU_le buthe theta jl jr _).trans (frac_mono (TailEarlyArchive.deviation_max lo hi k l r))

open Finset

/-- The physical schedule has exactly the ordinary prime product as its
density throughout the checked threshold range. -/
theorem threshold_density {Z : ℕ} {z : ℝ} (hz : z^4 ≤ (2:ℝ)^Z) :
    density mass (atThreshold Z z) = BlockSieve.V (Nat.primesBelow ⌈z⌉₊) := by
  let ss := atThreshold Z z
  have product (A : List SieveStep) : density mass A =
      ((A.map SieveStep.prime).map (fun p : ℕ => 1-(p:ℝ)⁻¹)).prod := by
    induction A with
    | nil => rfl
    | cons s A ih => simp only [density, List.map_cons, List.prod_cons, ih]
  have nd : (ss.map SieveStep.prime).Nodup :=
    (DyadicRosserSchedule.nd noClip Z).sublist ((List.filter_sublist ..).map _)
  have primes : (ss.map SieveStep.prime).toFinset = Nat.primesBelow ⌈z⌉₊ := by
    ext p
    simp only [List.mem_toFinset, ss]
    rw [threshold_mem hz, Nat.mem_primesBelow, Nat.lt_ceil]
    exact and_comm
  rw [product, ← List.prod_toFinset _ nd, primes, BlockSieve.V]

/-- The marked upper deviation is nonnegative in the physical schedule. -/
theorem errorU_nonneg {Z : ℕ} {z : ℝ} (hz : z^4 ≤ (2:ℝ)^Z) (j : ℕ) :
    0 ≤ errUpper (model (atThreshold Z z)) (density mass (atThreshold Z z)) j := by
  have prob (s : SieveStep) (hs : s ∈ atThreshold Z z) : 0 ≤ mass s ∧ mass s ≤ 1 := by
    have hp := (threshold_mem hz).mp (List.mem_map.mpr ⟨s,hs,rfl⟩) |>.1
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)⟩
  obtain ⟨nonneg, bounds⟩ := sieve_brackets mass (atThreshold Z z) prob
  exact div_nonneg (sub_nonneg.mpr (bounds j).2) nonneg

noncomputable section

/-- Weight of a marked prime at logarithmic height `L`. -/
def markCharge (L : ℝ) (p : ℕ) : ℝ :=
  (1-(263/125:ℝ)*(Real.log (p:ℝ)/L))/(p:ℝ)

private def normalizedMain (L : ℝ) (P : Finset ℕ) (ss : List SieveStep)
    (j : ℕ) (rank : ℕ → ℕ) : ℝ :=
  let V := density mass ss
  let B := model ss
  (112/125)*(B.lower j/V) - ∑ p ∈ P, markCharge L p*(B.upper (rank p)/V)

/-- The exact ordinary-minus-marked Rosser model, normalized by its
ordinary prime product. The sum uses each marked prime's own rank. -/
def earlyMain (L : ℝ) (P : Finset ℕ) : ℝ :=
  let ss := atThreshold 1792 (Real.exp ((31/250:ℝ)*L))
  let j := ⌊(11/20:ℝ)*L/(Real.log 2/4)⌋₊
  let rank (p : ℕ) :=
    let t := Real.log (p:ℝ)/L
    ⌊min (11/20-t) (2*(14/29-t))*L/(Real.log 2/4)⌋₊
  normalizedMain L P ss j rank

private theorem normalizedMain_floor {L : ℝ} {c : ℕ} (lo : 1782 ≤ c)
    (hi : c ≤ 1787) (P : Finset ℕ) (bin : ℕ → ℕ)
    (ss : List SieveStep) (j : ℕ) (rank : ℕ → ℕ)
    (Vpos : 0 < density mass ss)
    (marks : ∀ p ∈ P, p.Prime ∧ Real.log (p:ℝ)/L ≤ (125/263:ℝ))
    (bins : ∀ p ∈ P, bin p < 1024)
    (ordinary : errLower (model ss) (density mass ss) j ≤ frac (TailEarlyArchive.baseWord c))
    (markUpper : ∀ p ∈ P, errUpper (model ss) (density mass ss) (rank p) ≤
      frac (TailEarlyArchive.deviationWord c (bin p)))
    (massBound : ∀ k < 1024,
      (∑ p ∈ P.filter (fun p => bin p = k), markCharge L p) ≤ frac (TailEarlyArchive.massWord k)) :
    0.00605 < normalizedMain L P ss j rank := by
  let V := density mass ss
  let B := model ss
  let weights k := ∑ p ∈ P.filter (fun p => bin p = k), markCharge L p
  let D k := frac (TailEarlyArchive.deviationWord c k)
  have weightNonnegative (p : ℕ) (hp : p ∈ P) : 0 ≤ markCharge L p := by
    unfold markCharge
    exact div_nonneg (by linarith only [(marks p hp).2]) (Nat.cast_nonneg _)
  refine TailEarlyArchive.early_model_floor lo hi (actualBase:=errLower B V j)
    (actualMass:=weights) (actualDeviation:=D) ordinary ?_ ?_ ?_
  · intro k hk
    exact ⟨sum_nonneg (fun p hp => weightNonnegative p (mem_filter.mp hp).1), massBound k hk⟩
  · intro k _
    exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), le_rfl⟩
  · have ordinary_eq : 1-errLower B V j = B.lower j/V := by
      unfold errLower
      rw [sub_div, div_self Vpos.ne']
      ring
    have upper (p : ℕ) (hp : p ∈ P) : B.upper (rank p)/V ≤ 1+D (bin p) := by
      have identity : B.upper (rank p)/V = 1+errUpper B V (rank p) := by
        unfold errUpper
        rw [sub_div, div_self Vpos.ne']
        ring
      rw [identity]
      exact add_le_add_right (markUpper p hp) 1
    have maps : ∀ p ∈ P, bin p ∈ range 1024 := fun p hp => mem_range.mpr (bins p hp)
    have total :
        (∑ p ∈ P, markCharge L p*(B.upper (rank p)/V)) ≤
          ∑ k ∈ range 1024, weights k*(1+D k) := by
      rw [← sum_fiberwise_of_maps_to maps]
      apply sum_le_sum
      intro k _
      calc
        _ ≤ ∑ p ∈ P.filter (fun p => bin p = k), markCharge L p*(1+D k) := by
          apply sum_le_sum
          intro p hp
          obtain ⟨mem, eq⟩ := mem_filter.mp hp
          have bound := upper p mem
          rw [eq] at bound
          exact mul_le_mul_of_nonneg_left bound (weightNonnegative p mem)
        _ = _ := by simp only [weights, sum_mul]
    rw [ordinary_eq]
    exact sub_le_sub le_rfl total

/-- The physical A8 replay and the early A10 archive give a lower bound on
the actual model for any marked-prime set covered by the disjoint bin
assignment. The remaining numerical premise concerns each bin's total
marked weight. -/
theorem earlyMain_floor
    (buthe : TailA8Sound.ButheA8) (theta : DyadicPrimeMass.Theta4)
    {L : ℝ} (hL : 0 ≤ L) (lo : 1782 ≤ TailEarlyRows.cutoffScore L)
    (hi : TailEarlyRows.cutoffScore L ≤ 1787)
    (P : Finset ℕ) (bin : ℕ → ℕ)
    (marks : ∀ p ∈ P, p.Prime ∧ Real.log (p:ℝ)/L ≤ (125/263:ℝ))
    (bins : ∀ p ∈ P, bin p < 1024 ∧
      TailEarlyArchive.binLeft (bin p) ≤ Real.log (p:ℝ)/L ∧
      Real.log (p:ℝ)/L ≤ TailEarlyArchive.binRight (bin p))
    (massBound : ∀ k < 1024,
      (∑ p ∈ P.filter (fun p => bin p = k), markCharge L p) ≤ frac (TailEarlyArchive.massWord k)) :
    0.00605 < earlyMain L P := by
  have denEq := threshold_density (Z:=1792) (early_cutoff_fits hi)
  have Vpos := denEq.symm ▸ BlockSieve.V_pos (fun _ hp => (Nat.mem_primesBelow.mp hp).2)
  unfold earlyMain
  exact normalizedMain_floor lo hi P bin _ _ _ Vpos marks (fun p hp => (bins p hp).1)
    (early_errorSM_le buthe theta hL lo hi)
    (fun p hp => early_errorU_le buthe theta hL lo hi (bins p hp).2) massBound

/-- The marked primes between the strict ordinary cutoff and the upper cutoff. -/
def markedPrimes (L : ℝ) : Finset ℕ := by
  classical
  exact (Nat.primesBelow ⌈Real.exp ((125/263:ℝ)*L)⌉₊).filter
    (fun p => Real.exp ((31/250:ℝ)*L) ≤ (p:ℝ))

theorem mem_markedPrimes {L : ℝ} {p : ℕ} :
    p ∈ markedPrimes L ↔ p.Prime ∧ Real.exp ((31/250:ℝ)*L) ≤ (p:ℝ) ∧
      (p:ℝ) < Real.exp ((125/263:ℝ)*L) := by
  simp only [markedPrimes, Finset.mem_filter, Nat.mem_primesBelow, Nat.lt_ceil]
  constructor
  · rintro ⟨⟨high, prime⟩, low⟩
    exact ⟨prime, low, high⟩
  · rintro ⟨prime, low, high⟩
    exact ⟨⟨high, prime⟩, low⟩

/-- The total marked weight of any subset of a bin is at most the
archived integer weight rounded outward in units of `2^48`. -/
theorem bin_charge_le (theta : DyadicPrimeMass.Theta4) {L : ℝ} (hL : 2490 ≤ L)
    (k : ℕ) (P : Finset ℕ) (members : ∀ p ∈ P, p.Prime ∧
      TailEarlyArchive.binLeft k ≤ Real.log (p:ℝ)/L ∧
      Real.log (p:ℝ)/L ≤ TailEarlyArchive.binRight k) :
    (∑ p ∈ P, markCharge L p) ≤ frac (TailEarlyArchive.massWord k) := by
  have hLp : 0 < L := by linarith only [hL]
  have ⟨left, order, right⟩ := TailEarlyArchive.bin_endpoints k
  have estimate := TailEarlyRows.marked_prime_bin
    (ExplicitPrimeEstimates.canonical_reciprocal_bound theta).2 hL left order right P (by
      intro p hp
      obtain ⟨prime, low, high⟩ := members p hp
      have pos : (0:ℝ) < p := by exact_mod_cast prime.pos
      have lo' := (le_div_iff₀ hLp).mp low
      have hi' := (div_le_iff₀ hLp).mp high
      rw [mul_comm] at lo' hi'
      exact ⟨prime, (Real.le_log_iff_exp_le pos).mp lo', (Real.log_le_iff_le_exp pos).mp hi'⟩)
  exact estimate.trans (TailEarlyArchive.bin_mass_rounding k)

/-- The actual ordinary and marked model on the six added A10 rows.
The two explicit Chebyshev bounds suffice for its analytic inputs. -/
theorem earlyActualMain_floor
    (buthe : TailA8Sound.ButheA8) (theta : DyadicPrimeMass.Theta4)
    {L : ℝ} (hL : 2490 ≤ L) (lo : 1782 ≤ TailEarlyRows.cutoffScore L)
    (hi : TailEarlyRows.cutoffScore L ≤ 1787) :
    0.00605 < earlyMain L (markedPrimes L) := by
  classical
  let P := markedPrimes L
  have hLp : 0 < L := by linarith only [hL]
  have timeBounds (p : ℕ) (hp : p ∈ P) :
      p.Prime ∧ (31/250:ℝ) ≤ Real.log (p:ℝ)/L ∧ Real.log (p:ℝ)/L < (125/263:ℝ) := by
    obtain ⟨prime, low, high⟩ := mem_markedPrimes.mp hp
    have pos : (0:ℝ) < p := by exact_mod_cast prime.pos
    have low' := (Real.le_log_iff_exp_le pos).mpr low
    have high' := (Real.log_lt_iff_lt_exp pos).mpr high
    exact ⟨prime, (le_div_iff₀ hLp).mpr low', (div_lt_iff₀ hLp).mpr high'⟩
  have cover (p : ℕ) (hp : p ∈ P) :=
    TailEarlyArchive.bin_cover (timeBounds p hp).2.1 (timeBounds p hp).2.2
  let bin (p : ℕ) := if h : p ∈ P then (cover p h).choose else 0
  have spec (p : ℕ) (hp : p ∈ P) : bin p < 1024 ∧
      TailEarlyArchive.binLeft (bin p) ≤ Real.log (p:ℝ)/L ∧
      Real.log (p:ℝ)/L ≤ TailEarlyArchive.binRight (bin p) := by
    obtain ⟨hk, left, right⟩ := (cover p hp).choose_spec
    simpa only [bin, dite_eq_left hp] using ⟨hk, left, right.le⟩
  refine earlyMain_floor buthe theta hLp.le lo hi P bin
    (fun p hp => ⟨(timeBounds p hp).1, (timeBounds p hp).2.2.le⟩) spec ?_
  intro k _
  apply bin_charge_le theta hL k
  intro p hp
  obtain ⟨mem, eq⟩ := Finset.mem_filter.mp hp
  have loc := (spec p mem).2
  rw [eq] at loc
  exact ⟨(timeBounds p mem).1, loc⟩

end

end OppermannP2.TailA8Upstream
