import OppermannP2.HalfJointClamped
import OppermannP2.HalfJointReplay

/-! Numerical certificates for consecutive clamped stages. Each block can
provide only the reachable integer cells for both signs. -/

namespace OppermannP2.HalfJoint

open Finset LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint (linear marked mark_nonneg)
open LegendreP2.Joint.Direct25 (Channels)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open Greaves (GroupCertificate score)
open Greaves.First (prior bucket_disjoint)
open MarkBuckets (bucket)
open HalfGreaves (peakWeight peak_nonneg)
open SievePointwise (halfSupport mem_halfSupport)
open LegendreP2.Cutpoints (edge)
open private medium_zero union_medium medium_step from OppermannP2.HalfJointReplay

noncomputable section

def ClampedStages (Q top Y : ℕ) (D : ℤ) (level : ℕ→ℕ) (group : ℕ→Group)
    (hard : ℕ→Table) (channels : ℕ→Channels) (first count : ℕ) : Prop :=
  ∀ i, first ≤ i → i < first+count →
    ∀ m s, s ≤ top → m ≤ clampedLast D → (m+1)*level (i+1) ≤ s →
      ∀ up, clampedUpdateAt Q Y top D (group i) (hard 0) (hard i) (hard (i+1))
        (channels i) m s up ≤ channels (i+1) m s up

namespace ClampedStages

variable {Q top Y : ℕ} {D : ℤ} {level : ℕ→ℕ} {group : ℕ→Group}
    {hard : ℕ→Table} {channels : ℕ→Channels}

theorem single {i : ℕ}
    (step : ∀ m s, s ≤ top → m ≤ clampedLast D → (m+1)*level (i+1) ≤ s →
      ∀ up, clampedUpdateAt Q Y top D (group i) (hard 0) (hard i) (hard (i+1))
        (channels i) m s up ≤ channels (i+1) m s up) :
    ClampedStages Q top Y D level group hard channels i 1 := by
  intro j lower upper
  have idx : j=i := by omega
  subst j
  exact step

theorem of_exact {first count : ℕ}
    (steps : ∀ i, first ≤ i → i < first+count →
      ∀ m s, s ≤ top → m ≤ clampedLast D → (m+1)*level (i+1) ≤ s →
        ∀ up, clampedUpdateAt Q Y top D (group i) (hard 0) (hard i) (hard (i+1))
          (channels i) m s up = channels (i+1) m s up) :
    ClampedStages Q top Y D level group hard channels first count :=
  fun i lower upper m s live countFits score up => (steps i lower upper m s live countFits score up).le

theorem append {first left right : ℕ}
    (front : ClampedStages Q top Y D level group hard channels first left)
    (back : ClampedStages Q top Y D level group hard channels (first+left) right) :
    ClampedStages Q top Y D level group hard channels first (left+right) := by
  intro i lower upper
  rcases lt_or_ge i (first+left) with earlier | later
  · exact front i lower earlier
  · exact back i later (by omega)

end ClampedStages

structure ClampedReplay (Q top Y stages : ℕ) (D : ℤ)
    (level : ℕ→ℕ) (group : ℕ→Group) (hard : ℕ→Table) (channels : ℕ→Channels) : Prop where
  seed : ∀ m s, s ≤ top → m ≤ clampedLast D → (m+1)*level 0 ≤ s →
    ∀ up, linear (if up then clampedAmount Y D m s else -clampedAmount Y D m s)
      ((hard 0).pos s) ((hard 0).neg s) ≤ channels 0 m s up
  steps : ClampedStages Q top Y D level group hard channels 0 stages

/-- An address grid restricts which cells need a numerical certificate. -/
def ClampedStagesOn (grid : ℕ→Prop) (Q top Y : ℕ) (D : ℤ) (level : ℕ→ℕ) (group : ℕ→Group)
    (hard : ℕ→Table) (channels : ℕ→Channels) (first count : ℕ) : Prop :=
  ∀ i, first ≤ i → i < first+count →
    ∀ m s, grid s → s ≤ top → m ≤ clampedLast D → (m+1)*level (i+1) ≤ s →
      ∀ up, clampedUpdateAt Q Y top D (group i) (hard 0) (hard i) (hard (i+1))
        (channels i) m s up ≤ channels (i+1) m s up

namespace ClampedStagesOn

variable {grid : ℕ→Prop} {Q top Y : ℕ} {D : ℤ} {level : ℕ→ℕ} {group : ℕ→Group}
    {hard : ℕ→Table} {channels : ℕ→Channels}

theorem single {i : ℕ}
    (step : ∀ m s, grid s → s ≤ top → m ≤ clampedLast D → (m+1)*level (i+1) ≤ s →
      ∀ up, clampedUpdateAt Q Y top D (group i) (hard 0) (hard i) (hard (i+1))
        (channels i) m s up ≤ channels (i+1) m s up) :
    ClampedStagesOn grid Q top Y D level group hard channels i 1 := by
  intro j lower upper
  have idx : j=i := by omega
  subst j
  exact step

theorem of_exact {first count : ℕ}
    (steps : ∀ i, first ≤ i → i < first+count →
      ∀ m s, grid s → s ≤ top → m ≤ clampedLast D → (m+1)*level (i+1) ≤ s →
        ∀ up, clampedUpdateAt Q Y top D (group i) (hard 0) (hard i) (hard (i+1))
          (channels i) m s up = channels (i+1) m s up) :
    ClampedStagesOn grid Q top Y D level group hard channels first count :=
  fun i lo hi m s atGrid live fits score up => (steps i lo hi m s atGrid live fits score up).le

theorem append {first left right : ℕ}
    (front : ClampedStagesOn grid Q top Y D level group hard channels first left)
    (back : ClampedStagesOn grid Q top Y D level group hard channels (first+left) right) :
    ClampedStagesOn grid Q top Y D level group hard channels first (left+right) := by
  intro i lower upper
  rcases lt_or_ge i (first+left) with earlier | later
  · exact front i lower earlier
  · exact back i later (by omega)

end ClampedStagesOn

structure ClampedReplayOn (grid : ℕ→Prop) (Q top Y stages : ℕ) (D : ℤ)
    (level : ℕ→ℕ) (group : ℕ→Group) (hard : ℕ→Table) (channels : ℕ→Channels) : Prop where
  seed : ∀ m s, grid s → s ≤ top → m ≤ clampedLast D → (m+1)*level 0 ≤ s →
    ∀ up, linear (if up then clampedAmount Y D m s else -clampedAmount Y D m s)
      ((hard 0).pos s) ((hard 0).neg s) ≤ channels 0 m s up
  steps : ClampedStagesOn grid Q top Y D level group hard channels 0 stages

/-- A sequence of checked numerical blocks bounds the residual on each
actual half-window at every checked stage. -/
theorem clamped_replay_sound_on {grid : ℕ→Prop} {Q n left top Y stages : ℕ} {D : ℤ}
    {level : ℕ→ℕ} {group : ℕ→Group} {hard : ℕ→Table} {channels : ℕ→Channels}
    (qpos : 0 < Q) (order : Monotone level) (startCost : 0 ≤ (level 0:ℤ)+D)
    (w : ℕ→ℝ)
    (labels : ∀ i < stages, (group i).score = level (i+1))
    (groups : ∀ i < stages, GroupCertificate Q top (bucket (level i) (level (i+1))) (group i) 1)
    (full : ∀ i < stages, (group i).size*(group i).score ≤ top →
      (bucket (level i) (level (i+1))).card=(group i).size)
    (weights : ∀ i < stages, ∀ q∈bucket (level i) (level (i+1)), w q=((group i).score:ℤ)+D)
    (closed : ∀ i < stages, ∀ s, grid s → ∀ j, grid (s+j*(group i).score))
    (hardSound : ∀ i ≤ stages, HardBounds Q n left top (prior (level i)) (hard i))
    (certificate : ClampedReplayOn grid Q top Y stages D level group hard channels) :
    ∀ i ≤ stages, ClampedBoundsOn grid Q n left top Y D (prior (level 0))
      (mediumAt level i) w (level i) (channels i) := by
  have weightsBefore : ∀ i ≤ stages, ∀ p∈mediumAt level i,
      0 ≤ w p ∧ w p ≤ ((level i:ℤ)+D:ℤ) := by
    intro i
    induction i with
    | zero => simp [medium_zero]
    | succ i ih =>
      intro bound p hp
      rw [←medium_step order] at hp
      rcases mem_union.mp hp with previous | newest
      · obtain ⟨nonneg,up⟩ := ih (by omega) p previous
        have inc : (level i:ℤ)+D ≤ (level (i+1):ℤ)+D := by
          have natBound := order (show i ≤ i+1 by omega)
          omega
        exact ⟨nonneg,up.trans (by exact_mod_cast inc)⟩
      · rw [weights i (by omega) p newest,labels i (by omega)]
        have nonneg : (0:ℤ) ≤ (level (i+1):ℤ)+D := by
          have natBound := order (Nat.zero_le (i+1))
          omega
        push_cast
        exact ⟨by exact_mod_cast nonneg,le_rfl⟩
  intro i bound
  induction i with
  | zero =>
    rw [medium_zero]
    exact ((clamped_start (Y:=Y) D (prior (level 0)) w (level 0)
      (hardSound 0 (Nat.zero_le _))).on (grid:=grid)).mono certificate.seed
  | succ i ih =>
    have index : i < stages := by omega
    have before : HardBounds Q n left top (prior (level 0) ∪ mediumAt level i) (hard i) := by
      rw [union_medium order]
      exact hardSound i index.le
    have after : HardBounds Q n left top
        (prior (level 0) ∪ (mediumAt level i ∪ bucket (level i) (level (i+1)))) (hard (i+1)) := by
      rw [medium_step order,union_medium order]
      exact hardSound (i+1) bound
    have disjoint : Disjoint (prior (level 0) ∪ mediumAt level i) (bucket (level i) (level (i+1))) := by
      rw [union_medium order]
      exact bucket_disjoint.symm
    have prime (q : ℕ) (hq : q∈prior (level 0) ∪ mediumAt level i) : q.Prime := by
      rw [union_medium order] at hq
      exact (Nat.mem_primesBelow.mp hq).2
    have load : 0 ≤ ((group i).score:ℤ)+D := by
      rw [labels i index]
      have h := order (Nat.zero_le (i+1))
      omega
    have result : ClampedBoundsOn grid Q n left top Y D (prior (level 0))
        (mediumAt level i ∪ bucket (level i) (level (i+1))) w
        (group i).score (channels (i+1)) := by
      refine ClampedBoundsOn.mono (table:=clampedUpdateAt Q Y top D (group i)
        (hard 0) (hard i) (hard (i+1)) (channels i)) ?_ ?_
      · apply clamped_update_sound_on (level:=level i) (old:=channels i) (base:=hard 0)
          (before:=hard i) (after:=hard (i+1)) (groups i index) qpos (full i index) load prime disjoint
        · intro q member
          obtain ⟨nonneg,up⟩ := weightsBefore i index.le q member
          refine ⟨nonneg,up.trans ?_⟩
          rw [labels i index]
          exact_mod_cast (show (level i:ℤ)+D ≤ (level (i+1):ℤ)+D by
            have h := order (show i ≤ i+1 by omega); omega)
        · intro q hq
          simpa only [Int.cast_add,Int.cast_natCast] using weights i index q hq
        · rw [labels i index]
          exact order (show i ≤ i+1 by omega)
        · exact closed i index
        · exact ih index.le
        · exact hardSound 0 (Nat.zero_le _)
        · exact before
        · exact after
      · intro m s onGrid live inside anchor up
        rw [labels i index] at anchor
        exact certificate.steps i (Nat.zero_le _) (by simpa only [Nat.zero_add] using index)
          m s onGrid live inside anchor up
    rw [medium_step order,labels i index] at result
    exact result

theorem clamped_replay_sound {Q n left top Y stages : ℕ} {D : ℤ}
    {level : ℕ→ℕ} {group : ℕ→Group} {hard : ℕ→Table} {channels : ℕ→Channels}
    (qpos : 0 < Q) (order : Monotone level) (startCost : 0 ≤ (level 0:ℤ)+D)
    (w : ℕ→ℝ)
    (labels : ∀ i < stages, (group i).score = level (i+1))
    (groups : ∀ i < stages, GroupCertificate Q top (bucket (level i) (level (i+1))) (group i) 1)
    (full : ∀ i < stages, (group i).size*(group i).score ≤ top →
      (bucket (level i) (level (i+1))).card=(group i).size)
    (weights : ∀ i < stages, ∀ q∈bucket (level i) (level (i+1)), w q=((group i).score:ℤ)+D)
    (hardSound : ∀ i ≤ stages, HardBounds Q n left top (prior (level i)) (hard i))
    (certificate : ClampedReplay Q top Y stages D level group hard channels) :
    ∀ i ≤ stages, ClampedBounds Q n left top Y D (prior (level 0))
      (mediumAt level i) w (level i) (channels i) := by
  let ledger : ClampedReplayOn (fun _ => True) Q top Y stages D level group hard channels :=
    ⟨fun m s _ => certificate.seed m s, fun i lo hi m s _ => certificate.steps i lo hi m s⟩
  intro i hi d s m
  exact clamped_replay_sound_on qpos order startCost w labels groups full weights
    (fun _ _ _ _ _ => trivial) hardSound ledger i hi d s m trivial

theorem clamped_replay_sound_stride {stride Q n left top Y stages : ℕ} {D : ℤ}
    {level : ℕ→ℕ} {group : ℕ→Group} {hard : ℕ→Table} {channels : ℕ→Channels}
    (qpos : 0 < Q) (order : Monotone level) (startCost : 0 ≤ (level 0:ℤ)+D)
    (w : ℕ→ℝ)
    (labels : ∀ i < stages, (group i).score = level (i+1))
    (groups : ∀ i < stages, GroupCertificate Q top (bucket (level i) (level (i+1))) (group i) 1)
    (full : ∀ i < stages, (group i).size*(group i).score ≤ top →
      (bucket (level i) (level (i+1))).card=(group i).size)
    (weights : ∀ i < stages, ∀ q∈bucket (level i) (level (i+1)), w q=((group i).score:ℤ)+D)
    (aligned : ∀ i < stages, stride ∣ (group i).score)
    (hardSound : ∀ i ≤ stages, HardBounds Q n left top (prior (level i)) (hard i))
    (certificate : ClampedReplayOn (stride ∣ ·) Q top Y stages D level group hard channels) :
    ∀ i ≤ stages, ClampedBoundsOn (stride ∣ ·) Q n left top Y D (prior (level 0))
      (mediumAt level i) w (level i) (channels i) :=
  clamped_replay_sound_on qpos order startCost w labels groups full weights
    (fun i hi _ onGrid j => Nat.dvd_add onGrid (dvd_mul_of_dvd_right (aligned i hi) j))
    hardSound certificate

structure ClampedSample where
  stage : ℕ
  modulus : ℕ
  count : ℕ
  score : ℕ
  weight : ℝ

/-- Sum signed residuals at different checked stages, with a nonnegative
weight for each addressed modulus. The stored negative lane supplies the
lower bound, including when some residuals are negative. -/
theorem clamped_residual_sum_bounds {ι : Type*} {Q n left top Y stages : ℕ} {D : ℤ}
    {A : Finset ℕ} {P : ℕ→Finset ℕ} {level : ℕ→ℕ} {channels : ℕ→Channels} {w : ℕ→ℝ}
    (sound : ∀ i ≤ stages, ClampedBounds Q n left top Y D A (P i) w (level i) (channels i))
    (samples : Finset ι) (sample : ι→ClampedSample)
    (reachable : ∀ i∈samples, let t := sample i
      t.stage ≤ stages ∧ 0 < t.modulus ∧ t.score ≤ top ∧ t.count ≤ clampedLast D ∧
        (t.count+1)*level t.stage ≤ t.score ∧ t.modulus^128 ≤ 2^t.score)
    (coprime : ∀ i∈samples, let t := sample i; ∀ p∈A∪P t.stage,t.modulus.Coprime p)
    (positive : ∀ i∈samples, 0 ≤ (sample i).weight) :
    let value (i : ι) := let t := sample i
      signed Q n left t.modulus
        (jointWeight n left A (P t.stage) w (clampedAmount Y D t.count t.score)) true
    let bound (i : ι) (up : Bool) : ℤ := let t := sample i; channels t.stage t.count t.score up
    let total := ∑ i∈samples, (sample i).weight*value i
    (-(∑ i∈samples, (sample i).weight*bound i false) ≤ total) ∧
      (total ≤ ∑ i∈samples, (sample i).weight*bound i true) := by
  intro value bound total
  have cell (i : ι) (hi : i∈samples) : -(bound i false:ℝ) ≤ value i ∧ value i ≤ bound i true := by
    obtain ⟨stage, modPos, live, count, address, power⟩ := reachable i hi
    have point := sound (sample i).stage stage (sample i).modulus (sample i).score
      (sample i).count modPos live count address power (coprime i hi)
    have lower := point false
    rw [signed_eq_hard] at lower
    simp only [sign,Bool.false_eq_true,ite_false,neg_one_mul] at lower
    exact ⟨neg_le.mp lower, point true⟩
  constructor
  · rw [←sum_neg_distrib]
    apply sum_le_sum
    intro i hi
    rw [←mul_neg]
    exact mul_le_mul_of_nonneg_left (cell i hi).1 (positive i hi)
  · exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (cell i hi).2 (positive i hi))

/-- The master column bounds the requested residual `Y-k` after an
affine shift with a hard-table slope from the same checked stage. -/
def clampedRootFee (Y masterY : ℕ) (D : ℤ) (hard : Table) (t : Channels) (s k : ℕ) : ℤ :=
  t 0 s true + linear ((Y:ℤ)-(k:ℤ)-clampedAmount masterY D 0 s) (hard.pos s) (hard.neg s)

theorem fee_at_clamped_address_on {grid : ℕ→Prop} {Q n left p z Y masterY J top level s f : ℕ}
    {B : Finset ℕ} {w : ℕ→ℝ} {hard : Table} {t : Channels}
    (zpos : 0 < z) (ypos : 0 < Y) (prime : p.Prime) (large : z ≤ p)
    (lastPrime : (p:ℝ) < edge Y) (lev : level ≤ smallScore p)
    (address : smallScore p+1 ≤ s) (onGrid : grid s) (limit : s ≤ top) (space : 2*level+Y ≤ J)
    (rough : (J:ℝ)-2*Y ≤ score z)
    (members : ∀ q∈B, q.Prime ∧ q<p ∧ score q<level ∧ score q-((J:ℝ)-2*Y) ≤ w q)
    (hardSound : HardBounds Q n left top (z.primesBelow∪B) hard)
    (bounds : ClampedBoundsOn grid Q n left top masterY ((2:ℤ)*Y-J) z.primesBelow B w level t)
    (read : clampedRootFee Y masterY ((2:ℤ)*Y-J) hard t s (smallScore p) ≤ (Y:ℤ)*f) :
    (p:ℝ)*((Q:ℝ)/width n)*localFee n left p z J Y/Y ≤ f := by
  let k := smallScore p
  let D := (2:ℤ)*Y-J
  let shift := (Y:ℤ)-(k:ℤ)-clampedAmount masterY D 0 s
  have kt : k<Y := (BuchstabTwoCut.score_lt_edge prime).mpr lastPrime
  have ek : edge k ≤ p :=
    le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge prime).mpr (lt_irrefl k))
  have kp := (Joint.Packed.in_bucket_score (Joint.Packed.bucket_mem.mpr
    ⟨prime,ek,(BuchstabTwoCut.score_lt_edge prime).mp (Nat.lt_succ_self k)⟩)).1
  have cop (q : ℕ) (hq : q∈z.primesBelow∪B) : p.Coprime q := by
    rcases mem_union.mp hq with small|mid
    · obtain ⟨lt,qp⟩ := Nat.mem_primesBelow.mp small
      exact (Nat.coprime_primes prime qp).mpr (ne_of_gt (lt.trans_le large))
    · exact (Nat.coprime_primes prime (members q mid).1).mpr (ne_of_gt (members q mid).2.1)
  have pcap : p^128 ≤ 2^(k+1) := Nat.lt_log2_self.le
  have cap := pcap.trans (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) address)
  have ⟨pos,neg⟩ := hardMass_bounds hardSound prime.pos limit cap cop
  have state := bounds p s 0 onGrid prime.pos limit (Nat.zero_le _)
    (by simpa using lev.trans (Nat.le_of_succ_le address)) cap cop true
  have shiftEq : (clampedAmount masterY D 0 s:ℝ)+(shift:ℝ) = (Y:ℝ)-k := by
    unfold shift
    push_cast
    ring
  have raw : signed Q n left p (jointWeight n left z.primesBelow B w ((Y:ℝ)-k)) true ≤
      clampedRootFee Y masterY D hard t s k := by
    rw [←shiftEq]
    exact signed_translate_bound state pos neg
  have ceiling : (clampedRootFee Y masterY D hard t s k:ℝ) ≤ (Y:ℝ)*f := by
    have casted : (clampedRootFee Y masterY D hard t s k:ℝ) ≤ (((Y:ℤ)*f:ℤ):ℝ) :=
      Int.cast_le.mpr read
    simpa only [Int.cast_mul,Int.cast_natCast] using casted
  have room : 2*(level:ℝ) ≤ J-Y := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast space
  have bill := fee_of_half_state zpos rough kp (by exact_mod_cast kt.le)
    room le_rfl members (raw.trans ceiling)
  exact bill.trans_eq (mul_div_cancel_left₀ (f:ℝ) (by exact_mod_cast ypos.ne'))

theorem fee_at_clamped_address {Q n left p z Y masterY J top level s f : ℕ}
    {B : Finset ℕ} {w : ℕ→ℝ} {hard : Table} {t : Channels}
    (zpos : 0 < z) (ypos : 0 < Y) (prime : p.Prime) (large : z ≤ p)
    (lastPrime : (p:ℝ) < edge Y) (lev : level ≤ smallScore p)
    (address : smallScore p+1 ≤ s) (limit : s ≤ top) (space : 2*level+Y ≤ J)
    (rough : (J:ℝ)-2*Y ≤ score z)
    (members : ∀ q∈B, q.Prime ∧ q<p ∧ score q<level ∧ score q-((J:ℝ)-2*Y) ≤ w q)
    (hardSound : HardBounds Q n left top (z.primesBelow∪B) hard)
    (bounds : ClampedBounds Q n left top masterY ((2:ℤ)*Y-J) z.primesBelow B w level t)
    (read : clampedRootFee Y masterY ((2:ℤ)*Y-J) hard t s (smallScore p) ≤ (Y:ℤ)*f) :
    (p:ℝ)*((Q:ℝ)/width n)*localFee n left p z J Y/Y ≤ f :=
  fee_at_clamped_address_on (grid:=fun _ => True) zpos ypos prime large lastPrime lev
    address trivial limit space rough members hardSound bounds.on read

/-- The original marked sum has a zero lower bound on rough integers.
Its upper bound is the same normalized integer word used in the row. -/
theorem marked_debit_bounds (theta : Theta4) (root : ThetaRoot) {n left bits J Y Q : ℕ}
    (bitsBound : bits ≤ 22) (live : 2816 ≤ Y)
    (inside : ∀ m∈halfSupport n left ((2^bits:ℕ):ℝ), 0 < m)
    (roughFloor : (J:ℝ)-2*Y ≤ score (2^bits:ℕ))
    (cost : ℕ→ℕ)
    (fee : ∀ p : ℕ, p.Prime → 2^bits ≤ p → (p:ℝ) < edge Y →
      (p:ℝ)*((Q:ℝ)/width n)*localFee n left p (2^bits) J Y/Y ≤ cost (smallScore p)) :
    let value := (Q:ℝ)/width n*(∑ m∈halfSupport n left ((2^bits:ℕ):ℝ),
      peakWeight n left m * marked J Y m)/Y
    0 ≤ value ∧ value ≤ markWord bits Y cost := by
  dsimp only
  have total : 0 ≤ ∑ m∈halfSupport n left ((2^bits:ℕ):ℝ),
      peakWeight n left m * marked J Y m := by
    apply sum_nonneg
    intro m hm
    apply mul_nonneg (peak_nonneg n left m)
    unfold marked
    apply sum_nonneg
    intro p _
    apply mark_nonneg _ p
    intro q hq
    have pr := Nat.prime_of_mem_primeFactors hq
    have lower := (mem_halfSupport.mp hm).2 q pr (Nat.dvd_of_mem_primeFactors hq)
    exact roughFloor.trans (Greaves.score_mono (by positivity) lower)
  refine ⟨div_nonneg (mul_nonneg ?_ total) (Nat.cast_nonneg _), ?_⟩
  · dsimp [width]
    positivity
  · exact marked_readout theta root bitsBound live inside cost fee

end

end OppermannP2.HalfJoint
