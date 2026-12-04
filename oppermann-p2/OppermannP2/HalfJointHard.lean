import OppermannP2.HalfGreavesHard
import LegendreP2.GreavesFullWheelSeed
import Batteries.Tactic.OpenPrivate

/-! The period-2310 seed and exact initial prime blocks on a joint half window. -/

namespace OppermannP2.HalfJoint

open Finset LegendreP2 LegendreP2.FiniteSieve
open HalfGreaves.Recurrence (WeightedSound actual_mass hardWeight hardWeight_nonneg weighted_step)
open Greaves (fold_slice GroupCertificate strideTable stretch fold_stride)
open MarkBuckets (bucket)
open Greaves.First (prior prior_union bucket_disjoint cell cell_certificate)
open Greaves.Wheel.Full (primes classes ceilings)
open Cutpoints (edge)
open private hardWeight_union from OppermannP2.HalfGreavesHard

def initial (lo : ℕ) : Table := Greaves.Wheel.Full.seed (fun s => Grid.upper ((s:ℤ)-(lo-1:ℕ)))

private theorem wheel_ratio {n lo hi d s : ℕ} (hn : 511 ≤ n) (hl : 1 ≤ lo)
    (row : InFiniteScore lo hi n) (sc : d^128 ≤ 2^s) :
    (d:ℝ)/(2*halfRadius n:ℕ) ≤ (Grid.upper ((s:ℤ)-(lo-1:ℕ)):ℝ)/Grid.Q := by
  let h := lo-1
  let H := 2*halfRadius n
  have hp : 0 < edge h := by unfold edge; positivity
  have hH : edge h ≤ (H:ℝ) := by
    have e : edge h ^ 128 = (2:ℝ)^h := by
      rw [edge, ← Real.rpow_mul_natCast (by norm_num),
        show (h:ℝ)/128*((128:ℕ):ℝ) = h by norm_num, Real.rpow_natCast]
    have len : 2^h ≤ H^128 := half_length_score hn hl row.1
    apply (pow_le_pow_iff_left₀ hp.le (Nat.cast_nonneg H) (by decide : 128 ≠ 0)).mp
    rw [e]
    exact_mod_cast len
  have hg := Grid.upper_bound ((s:ℤ)-h)
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, edge, sub_div, Real.rpow_sub (by norm_num)] at hg
  apply (div_le_div_of_nonneg_left (Nat.cast_nonneg d) hp hH).trans
  apply (div_le_div_of_nonneg_right ((scored_iff d s).mp sc) hp.le).trans
  apply (le_div_iff₀ (by norm_num [Grid.Q] : 0<(Grid.Q:ℝ))).mpr
  simpa [edge, mul_comm, h] using hg

/-- The wheel input is shifted by 128 score units, so the bound uses the
physical length `2*floor(n/2)` of either translated tent. -/
theorem row_seed_sound {lo hi n a : ℕ} (hn : 511 ≤ n) (hl : 1 ≤ lo) (row : InFiniteScore lo hi n) :
    WeightedSound Grid.Q (SieveMass.halfInterval n a) (2*halfRadius n:ℕ) (lo+639)
      primes (hardWeight n a primes) (initial lo) := by
  intro d s hd _ sc cop signum
  have div (p : ℕ) (hp : p ∈ primes) : p ∣ 2310 := by
    simp only [Greaves.Wheel.Full.primes,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide
  have pr (p : ℕ) (hp : p ∈ primes) : p.Prime := by
    simp only [Greaves.Wheel.Full.primes,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide
  have hr : 0 < (halfRadius n:ℝ) := by exact_mod_cast (by unfold halfRadius; omega : 0 < halfRadius n)
  have eq := actual_mass (a := a) hr hd (W:=2310) (by decide) primes div pr cop
  change _ = Greaves.Wheel.mass 2310 classes _ _ / _ at eq
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have qp : 0 < (Grid.Q:ℝ) := by norm_num [Grid.Q]
  have den : 0 < ((2*halfRadius n:ℕ):ℝ) := by push_cast; positivity
  let x := Grid.upper ((s:ℤ)-(lo-1:ℕ))
  have ep := (div_le_div_iff₀ den qp).mp (wheel_ratio hn hl row sc)
  change (d:ℝ)*(Grid.Q:ℝ) ≤ (x:ℝ)*(2*halfRadius n:ℕ) at ep
  push_cast at ep
  have budget : (Grid.Q:ℝ) ≤ 2*((halfRadius n:ℝ)/d)*x := by
    rw [show 2*((halfRadius n:ℝ)/d)*x = 2*(halfRadius n:ℝ)*x/d by ring, le_div_iff₀ dp]
    linarith only [ep]
  have bound := ceilings (div_pos hr dp) (((a+halfRadius n:ℕ):ℝ)/d) budget
  rw [eq]
  cases signum with
  | false => simpa [sign, Table.atSign, initial, Greaves.Wheel.Full.seed, x, mul_div_assoc] using bound.2
  | true => simpa [sign, Table.atSign, initial, Greaves.Wheel.Full.seed, x, mul_div_assoc] using bound.1

private theorem initial_prior : prior 448 = primes := by
  have power : (edge 448)^2 = 128 := by
    rw [edge, ← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have pos : 0 < edge 448 := by unfold edge; positivity
  have lb : 11 < edge 448 := by
    by_contra! bad
    have e := (sq_le_sq₀ pos.le (by norm_num : (0:ℝ) ≤ 11)).mpr bad
    linarith only [e,power]
  have ub : edge 448 ≤ 12 := by
    by_contra! bad
    have e := (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 12) pos.le).mpr bad
    linarith only [e,power]
  have cut : ⌈edge 448⌉₊ = 12 := by
    have lower : 11 < ⌈edge 448⌉₊ := Nat.lt_ceil.mpr (by norm_num; exact lb)
    have upper : ⌈edge 448⌉₊ ≤ 12 := Nat.ceil_le.mpr (by norm_num; exact ub)
    omega
  unfold prior
  norm_num only [Nat.cast_ofNat]
  rw [cut]
  decide +kernel

def hardGroups (i : ℕ) : List Group :=
  (List.range i).map (fun j => (cell (448+4*j) (452+4*j)).group)

def hardTable (lo i : ℕ) : Table :=
  (hardGroups i).foldl (fun t b => step Grid.Q (lo+639) b t) (initial lo)

/-- All exact hard groups preserve the score residue modulo four. -/
def compressedHard (lo i : ℕ) : Table :=
  ((hardGroups i).map Greaves.First.compressed).foldl
    (fun t b => step Grid.Q ((lo+639)/4) b t) (strideTable 4 (initial lo))

theorem compressedHard_eq (lo i : ℕ) :
    compressedHard lo i = strideTable 4 (hardTable lo i) := by
  unfold compressedHard hardTable
  rw [fold_stride Grid.Q (lo+639) (d:=4) (by decide)]
  have expand (g : Group) (h : 4*(g.score/4) = g.score) :
      stretch 4 (Greaves.First.compressed g) = g := by
    change {g with score := 4*(g.score/4)} = g
    rw [h]
  have exactGroup (j : ℕ) :
      stretch 4 (Greaves.First.compressed (cell (448+4*j) (452+4*j)).group) =
        (cell (448+4*j) (452+4*j)).group := by
    apply expand
    change 4*((452+4*j)/4) = 452+4*j
    omega
  have sequence : ((hardGroups i).map Greaves.First.compressed).map (stretch 4) = hardGroups i := by
    unfold hardGroups
    simp only [List.map_map, Function.comp_def, exactGroup]
  have folded := congrArg (fun gs : List Group =>
    strideTable 4 (gs.foldl (fun t b => step Grid.Q (lo+639) b t) (initial lo))) sequence
  simpa only [List.foldl_map] using folded

/-- A hard cutoff transition is valid for either an exact or an analytic prime
group once its group certificate has been verified. -/
theorem hard_step {n a top lo hi : ℕ} {g : Group} {t : Table} (order : lo ≤ hi)
    (certificate : GroupCertificate Grid.Q top (bucket lo hi) g 1)
    (old : WeightedSound Grid.Q (SieveMass.halfInterval n a) (2*halfRadius n:ℕ) top
      (prior lo) (hardWeight n a (prior lo)) t) :
    WeightedSound Grid.Q (SieveMass.halfInterval n a) (2*halfRadius n:ℕ) top
      (prior hi) (hardWeight n a (prior hi)) (step Grid.Q top g t) := by
  have next := weighted_step certificate old (by positivity) (hardWeight_nonneg _ _ _)
    (by norm_num) (by norm_num) (by decide) (fun _ hp => (Nat.mem_primesBelow.mp hp).2) bucket_disjoint
  simp_rw [← hardWeight_union, prior_union order] at next
  exact next

theorem hardTable_sound {n lo hi : ℕ} (hn : 511 ≤ n) (hl : 1 ≤ lo)
    (row : InFiniteScore lo hi n) (a i : ℕ) (ib : 448+4*i ≤ 2816) :
    WeightedSound Grid.Q (SieveMass.halfInterval n a) (2*halfRadius n:ℕ) (lo+639)
      (prior (448+4*i)) (hardWeight n a (prior (448+4*i))) (hardTable lo i) := by
  induction i with
  | zero =>
    simpa [hardTable, hardGroups, initial_prior] using row_seed_sound (a:=a) hn hl row
  | succ i ih =>
    have cert := cell_certificate (a:=448+4*i) (upper:=lo+639) (by omega : 0 < 452+4*i)
      (by omega : 452+4*i ≤ 2816)
    have next := hard_step (by omega : 448+4*i ≤ 452+4*i) cert (ih (by omega))
    simp only [hardTable, hardGroups, List.range_succ, List.map_append, List.foldl_append,
      List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [show 448+4*(i+1)=452+4*i by omega]
    exact next

/-- Read the common master at the translated row's address. -/
theorem hardTable_slice {lo master : ℕ} (hl : 1 ≤ lo) (le : lo ≤ master) (i : ℕ) :
    hardTable lo i = Greaves.slice (hardTable master i) (master-lo) := by
  let offset := master-lo
  have coordinate (s : ℕ) : ((offset+s:ℕ):ℤ)-(master-1:ℕ) = (s:ℤ)-(lo-1:ℕ) := by
    dsimp only [offset]
    push_cast [Nat.cast_sub le, Nat.cast_sub hl, Nat.cast_sub (hl.trans le)]
    ring
  have seed_eq : initial lo = Greaves.slice (initial master) offset := by
    apply congrArg₂ Table.mk <;> funext s <;>
      simp only [initial, Greaves.Wheel.Full.seed, coordinate]
  have folded := fold_slice Grid.Q (master+639) (hardGroups i) (initial master)
    (l:=offset) (by dsimp [offset]; omega)
  rw [show master+639-offset=lo+639 by dsimp [offset]; omega, ← seed_eq] at folded
  exact folded

theorem hardTable_for_cutoff {n lo hi bits : ℕ} (hn : 511 ≤ n) (hl : 1 ≤ lo)
    (row : InFiniteScore lo hi n) (hb : 4 ≤ bits) (cap : bits ≤ 22) (a : ℕ) :
    WeightedSound Grid.Q (SieveMass.halfInterval n a) (2*halfRadius n:ℕ) (lo+639)
      (Nat.primesBelow ⌈(2:ℝ)^bits⌉₊) (hardWeight n a (Nat.primesBelow ⌈(2:ℝ)^bits⌉₊))
      (hardTable lo (32*bits-112)) := by
  have bound := hardTable_sound hn hl row a (32*bits-112) (by omega)
  rw [show 448+4*(32*bits-112)=128*bits by omega] at bound
  have edge_eq : edge (128*bits:ℕ) = (2:ℝ)^bits := by
    unfold edge
    push_cast
    rw [show (128*(bits:ℝ))/128=(bits:ℝ) by ring, Real.rpow_natCast]
  simpa only [prior, edge_eq] using bound

theorem hardTable_base {n lo hi bits : ℕ} (hn : 511 ≤ n) (hl : 1 ≤ lo)
    (row : InFiniteScore lo hi n) (hb : 4 ≤ bits) (cap : bits ≤ 22) (a : ℕ) :
    -((hardTable lo (32*bits-112)).neg 0:ℝ) ≤
      (Grid.Q:ℝ)/(2*halfRadius n:ℕ)*
        ∑ m ∈ SievePointwise.halfSupport n a ((2:ℝ)^bits), HalfGreaves.peakWeight n a m := by
  apply HalfGreaves.Recurrence.base_readout
  simpa only [mul_one] using hardTable_for_cutoff hn hl row hb cap a

def hardFlow (top : ℕ) (base : Table) (group : ℕ → Group) : ℕ → Table
  | 0 => base
  | i+1 => step Grid.Q top (group i) (hardFlow top base group i)

/-- The group bank may mix exact prime blocks and analytically certified
blocks while preserving the rough cofactor bounds. -/
theorem hardFlow_sound {n a top i : ℕ} {base : Table} {group : ℕ → Group} {boundary : ℕ → ℕ}
    (mono : Monotone boundary)
    (certificates : ∀ j < i, GroupCertificate Grid.Q top (bucket (boundary j) (boundary (j+1))) (group j) 1)
    (seed : WeightedSound Grid.Q (SieveMass.halfInterval n a) (2*halfRadius n:ℕ) top
      (prior (boundary 0)) (hardWeight n a (prior (boundary 0))) base) :
    WeightedSound Grid.Q (SieveMass.halfInterval n a) (2*halfRadius n:ℕ) top
      (prior (boundary i)) (hardWeight n a (prior (boundary i))) (hardFlow top base group i) := by
  induction i with
  | zero => exact seed
  | succ i ih =>
    exact hard_step (mono (Nat.le_succ i)) (certificates i (Nat.lt_succ_self i))
      (ih (fun j hj => certificates j (hj.trans (Nat.lt_succ_self i))))

#print axioms row_seed_sound
#print axioms hardTable_sound
#print axioms hardTable_slice
#print axioms hardTable_base
#print axioms hardFlow_sound

end OppermannP2.HalfJoint
