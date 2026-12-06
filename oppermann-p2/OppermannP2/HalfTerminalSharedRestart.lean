import OppermannP2.HalfTerminalSharedPrefix
import OppermannP2.HalfTerminalSharedWitness
import OppermannP2.HalfTerminalSharedHardEndpoint

/-! An ordinary-sieve checkpoint can serve as the seed for a later, independently
parameterized marked sieve. Primes in the seed are excluded from the rough support. -/

namespace OppermannP2.HalfTerminalQuadratic.Shared.Restart

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open LegendreP2.Greaves (score)
open LegendreP2.Joint (hits)
open SieveMass (halfInterval)
open HalfTerminalFive
open HalfTerminalFive.RefinedImplicit (layoutGroup layout_group_score layout_certifies)
open HalfJoint.ImplicitGroups (MassEdgeBound)
open private prime_score_lt Sound.newWeights from OppermannP2.HalfTerminalSharedPrefix

set_option exponentiation.threshold 2500

def level (origin i : ℕ) : ℕ := if i = 0 then 0 else Layout.level (origin+i)

noncomputable def selected (origin : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | i+1 => selected origin i ∪ Layout.block (origin+i)

noncomputable def price (origin trim : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | i+1 => fun p => if p ∈ Layout.block (origin+i)
      then ((layoutGroup (origin+i)).score-2*trim:ℕ) else price origin trim i p

theorem prior_eq (origin i : ℕ) : Layout.prior origin ∪ selected origin i = Layout.prior (origin+i) := by
  induction i with
  | zero => simp [selected]
  | succ i ih => rw [selected,←union_assoc,ih,Layout.prior_union,Nat.add_assoc]

private theorem next_level (origin i : ℕ) : level origin (i+1) = (layoutGroup (origin+i)).score := by
  rw [level,ite_eq_right (Nat.add_one_ne_zero i),layout_group_score,Nat.add_assoc]

private theorem stage_le (origin i : ℕ) : level origin i ≤ (layoutGroup (origin+i)).score := by
  by_cases first : i=0
  · simp [level,first]
  · rw [level,ite_eq_right first,layout_group_score]
    exact Layout.level_grow _

private theorem agrees {origin trim i p : ℕ} (hp : p ∈ selected origin i) :
    price origin trim (i+1) p = price origin trim i p := by
  have dis := Layout.prior_disjoint (origin+i)
  rw [←prior_eq] at dis
  exact ite_eq_right (disjoint_left.mp dis (mem_union_right _ hp))

theorem origin_le {origin i p : ℕ} (member : p ∈ Layout.block (origin+i)) :
    Layout.endpoint origin ≤ p :=
  (Layout.endpoint_mono (Nat.le_add_right _ _)).trans
    (LegendreP2.Joint.Packed.Family.in_band.mp member).1

theorem marks {origin trim i : ℕ} (scale : 2*trim ≤ Layout.level origin) (mass : MassEdgeBound) :
    ∀ p ∈ selected origin i, p.Prime ∧ score p < level origin i ∧
      score p-(2*trim:ℕ) ≤ price origin trim i p ∧
      0 ≤ price origin trim i p ∧ price origin trim i p ≤ ((level origin i-2*trim:ℕ):ℝ) := by
  induction i with
  | zero => simp [selected]
  | succ i ih =>
    intro p member
    rcases mem_union.mp (show p ∈ selected origin i ∪ Layout.block (origin+i) from member) with old | fresh
    · obtain ⟨pr,small,lower,nonneg,upper⟩ := ih p old
      rw [agrees old,next_level]
      have phase := stage_le origin i
      exact ⟨pr,small.trans_le (by exact_mod_cast phase),lower,nonneg,
        upper.trans (Nat.cast_le.mpr (Nat.sub_le_sub_right phase _))⟩
    · have cert := layout_certifies mass (origin+i)
      have prime := cert.primes p fresh
      have lower := (Layout.endpoint_mono (Nat.zero_le origin)).trans (origin_le fresh)
      have notTwo : p ≠ 2 := by rw [Layout.endpoint_zero] at lower; omega
      have strict := prime_score_lt prime notTwo (cert.scored p fresh)
      have room : 2*trim ≤ (layoutGroup (origin+i)).score := by
        rw [layout_group_score]
        exact scale.trans (Layout.level_mono (by omega))
      rw [next_level]
      simp only [price,ite_eq_left fresh]
      exact ⟨prime,strict,by rw [Nat.cast_sub room]; exact sub_le_sub_right strict.le _,
        Nat.cast_nonneg _,le_rfl⟩

structure Certificates (origin trim capacity : ℕ) (seed : Table) (frames : ℕ → TerminalWords)
    (last : ℕ) : Prop where
  start : frames 0 = Rebate.seed trim seed
  hard_step : ∀ {i s}, i < last → s ≤ terminalHigh →
    (step Grid.Q terminalHigh (layoutGroup (origin+i)) (frames i).hard).pos s ≤ (frames (i+1)).hard.pos s ∧
    (step Grid.Q terminalHigh (layoutGroup (origin+i)) (frames i).hard).neg s ≤ (frames (i+1)).hard.neg s
  marked_step : ∀ {i s m up}, i < last → m < 3 →
    (m+1)*(layoutGroup (origin+i)).score ≤ s → s ≤ terminalHigh →
    ∃ offer : MarkOffer, offer.checked trim Grid.Q (level origin i) (level origin i-2*trim) capacity s m
      (frames i) (frames (i+1)) seed (decide (i=0)) up (layoutGroup (origin+i))

/-- Soundness of one checkpoint in the marked sieve restarted at `origin`. -/
abbrev StateSound (origin trim n A lower i : ℕ) (words : TerminalWords) : Prop :=
  Sound trim Grid.Q n A lower (level origin i) (decide (i=0)) (Layout.prior origin)
    (selected origin i) (price origin trim i) words

/-- A local update can use its own finite representation of the marked columns. -/
theorem replay_sound_with {n A lower origin trim first last : ℕ} {frames : ℕ → TerminalWords}
    (initial : StateSound origin trim n A lower first (frames first))
    (advance : ∀ {i}, first ≤ i → i < last → StateSound origin trim n A lower i (frames i) →
      StateSound origin trim n A lower (i+1) (frames (i+1)))
    {i : ℕ} (starts : first ≤ i) (live : i ≤ last) : StateSound origin trim n A lower i (frames i) := by
  obtain ⟨offset,rfl⟩ := Nat.exists_eq_add_of_le starts
  clear starts
  induction offset with
  | zero => simpa only [Nat.add_zero] using initial
  | succ offset ih =>
    rw [Nat.add_succ] at live ⊢
    have before : first+offset < last := Nat.lt_of_succ_le live
    exact advance (Nat.le_add_right _ _) before (ih before.le)

/-- An already sound checkpoint can be advanced using only the updates within a block. -/
theorem replay_sound_between {n A lower origin trim capacity first last : ℕ}
    {seed : Table} {frames : ℕ → TerminalWords}
    (positive : 0 < trim) (scale : 2*trim ≤ Layout.level origin) (mass : MassEdgeBound)
    (bound : ∀ i x, x ∈ halfInterval n A → (hits (Layout.block (origin+i)) x).card ≤ capacity)
    (seedBound : ∀ {d s}, TerminalCell lower (Layout.prior origin) d s →
      hardMass Grid.Q n A d (Layout.prior origin) ≤ seed.pos s ∧
      -hardMass Grid.Q n A d (Layout.prior origin) ≤ seed.neg s)
    (initial : Sound trim Grid.Q n A lower (level origin first) (decide (first=0))
      (Layout.prior origin) (selected origin first) (price origin trim first) (frames first))
    (hardStep : ∀ {i s}, first ≤ i → i < last → s ≤ terminalHigh →
      (step Grid.Q terminalHigh (layoutGroup (origin+i)) (frames i).hard).pos s ≤ (frames (i+1)).hard.pos s ∧
      (step Grid.Q terminalHigh (layoutGroup (origin+i)) (frames i).hard).neg s ≤ (frames (i+1)).hard.neg s)
    (markStep : ∀ {i s m up}, first ≤ i → i < last → m < 3 →
      (m+1)*(layoutGroup (origin+i)).score ≤ s → s ≤ terminalHigh →
      ∃ offer : MarkOffer, offer.checked trim Grid.Q (level origin i) (level origin i-2*trim) capacity s m
        (frames i) (frames (i+1)) seed (decide (i=0)) up (layoutGroup (origin+i)))
    {i : ℕ} (starts : first ≤ i) (live : i ≤ last) :
    Sound trim Grid.Q n A lower (level origin i) (decide (i=0)) (Layout.prior origin)
      (selected origin i) (price origin trim i) (frames i) := by
  refine replay_sound_with initial ?_ starts live
  intro i begins before prior
  have dis : Disjoint (Layout.prior origin ∪ selected origin i) (Layout.block (origin+i)) := by
    rw [prior_eq]
    exact Layout.prior_disjoint _
  have primes : ∀ p ∈ Layout.prior origin ∪ selected origin i, p.Prime := by
    rw [prior_eq]
    exact fun _ hp => (Nat.mem_primesBelow.mp hp).2
  have caps (p : ℕ) (hp : p∈selected origin i) :
      0 ≤ price origin trim (i+1) p ∧ price origin trim (i+1) p ≤ ((level origin i-2*trim:ℕ):ℝ) := by
    rw [agrees hp]
    exact (marks scale mass p hp).2.2.2
  have fresh (p : ℕ) (hp : p∈Layout.block (origin+i)) :
      price origin trim (i+1) p = (((layoutGroup (origin+i)).score-2*trim:ℕ):ℝ) := ite_eq_left hp
  have valid := sound_of_witnesses positive (Sound.newWeights prior (fun _ hp => agrees hp))
    (layout_certifies mass (origin+i)) (by decide) dis primes (stage_le origin i) caps
    (Nat.sub_le_sub_right (stage_le origin i) _) fresh (bound i) seed (fun c => (seedBound c).1)
    (fun _ fit => hardStep begins before fit)
    (fun {s m up} small fit top => markStep (s:=s) (m:=m) (up:=up) begins before small fit top)
  simpa only [StateSound,selected,next_level,Nat.add_one_ne_zero,decide_false] using valid

theorem replay_sound {n A lower origin trim capacity last : ℕ} {seed : Table} {frames : ℕ → TerminalWords}
    (positive : 0 < trim) (scale : 2*trim ≤ Layout.level origin) (mass : MassEdgeBound)
    (bound : ∀ i x, x ∈ halfInterval n A → (hits (Layout.block (origin+i)) x).card ≤ capacity)
    (seedBound : ∀ {d s}, TerminalCell lower (Layout.prior origin) d s →
      hardMass Grid.Q n A d (Layout.prior origin) ≤ seed.pos s ∧
      -hardMass Grid.Q n A d (Layout.prior origin) ≤ seed.neg s)
    (certificates : Certificates origin trim capacity seed frames last) {i : ℕ} (live : i≤last) :
    Sound trim Grid.Q n A lower (level origin i) (decide (i=0)) (Layout.prior origin)
      (selected origin i) (price origin trim i) (frames i) := by
  refine replay_sound_between (first:=0) (last:=last) positive scale mass bound seedBound ?_
    (fun _ before fit => certificates.hard_step before fit)
    (fun _ before small fit top => certificates.marked_step before small fit top) (Nat.zero_le i) live
  rw [certificates.start]
  exact seed_sound _ seed seedBound

theorem endpoint_of_bit {bits : ℕ} (low : 13≤bits) (high : bits≤22) :
    Layout.endpoint (128*(bits-13)) = 2^bits := by
  rw [Layout.endpoint,ite_eq_left (by omega : 128*(bits-13)≤1248),Layout.level,
    ite_eq_left (by omega : 128*(bits-13)≤1152),show 1664+128*(bits-13)=128*bits by omega]
  exact BuchstabTwoCut.Fine.cut_bit bits

theorem endpoint128 : Layout.endpoint 128 = 2^14 :=
  endpoint_of_bit (bits:=14) (by decide) (by decide)

theorem endpoint256 : Layout.endpoint 256 = 2^15 :=
  endpoint_of_bit (bits:=15) (by decide) (by decide)

theorem hard_run_sound {n A lower start count : ℕ} {begin finish : FiniteSieve.Packed.Pair}
    (mass : MassEdgeBound)
    (seedBound : ∀ {d s}, TerminalCell lower (Layout.prior start) d s →
      hardMass Grid.Q n A d (Layout.prior start) ≤ (HardColumns.table begin).pos s ∧
      -hardMass Grid.Q n A d (Layout.prior start) ≤ (HardColumns.table begin).neg s)
    (checked : HardColumns.run start begin count = some finish) {d s : ℕ}
    (cell : TerminalCell lower (Layout.prior (start+count)) d s) :
    hardMass Grid.Q n A d (Layout.prior (start+count)) ≤ (HardColumns.table finish).pos s ∧
      -hardMass Grid.Q n A d (Layout.prior (start+count)) ≤ (HardColumns.table finish).neg s := by
  induction count generalizing finish d s with
  | zero =>
    change some begin = some finish at checked
    obtain rfl := Option.some.inj checked
    simpa only [Nat.add_zero] using seedBound (by simpa only [Nat.add_zero] using cell)
  | succ i ih =>
    obtain ⟨words,first,last⟩ := Option.bind_eq_some_iff.mp checked
    rw [←Nat.add_assoc,←Layout.prior_union] at cell ⊢
    have primes : ∀ p∈Layout.prior (start+i), p.Prime := fun _ hp => (Nat.mem_primesBelow.mp hp).2
    have physical := terminal_hard_step_sound (by decide : 0<Grid.Q) (layout_certifies mass (start+i))
      (Layout.prior_disjoint (start+i)) primes cell (HardColumns.table words) (fun c => ih first c)
    obtain ⟨pos,neg⟩ := HardColumns.update_at last cell.live
    rwa [pos,neg] at physical

theorem hits_after_bit {n A lo hi m i origin bits : ℕ} (positive : 0<bits)
    (endpoint : Layout.endpoint origin = 2^bits) (band : InFiniteScore lo hi n) (scope : hi≤31296)
    (side : A=n^2 ∨ A=n*(n+1)) (member : m∈halfInterval n A) (mass : MassEdgeBound) :
    (hits (Layout.block (origin+i)) m).card ≤ (2*31296)/(128*bits) := by
  have power (p : ℕ) (hp : p∈Layout.block (origin+i)) : 2^(128*bits) ≤ p^128 := by
    have reach := origin_le hp
    rw [endpoint] at reach
    simpa only [←pow_mul,Nat.mul_comm bits 128] using Nat.pow_le_pow_left reach 128
  exact hit_limit band scope side member (by omega) (layout_certifies mass (origin+i)).primes power

theorem hits_from128 {n A lo hi m i : ℕ} (band : InFiniteScore lo hi n) (scope : hi≤31296)
    (side : A=n^2 ∨ A=n*(n+1)) (member : m∈halfInterval n A) (mass : MassEdgeBound) :
    (hits (Layout.block (128+i)) m).card ≤ 34 :=
  hits_after_bit (by decide) endpoint128 band scope side member mass

#print axioms replay_sound_with
#print axioms replay_sound_between
#print axioms replay_sound
#print axioms endpoint128
#print axioms endpoint256
#print axioms hard_run_sound
#print axioms hits_from128

end OppermannP2.HalfTerminalQuadratic.Shared.Restart
