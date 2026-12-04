import OppermannP2.HalfJointFee

/-! Checked signed recurrences for any joint-sieve schedule on a half interval. -/

namespace OppermannP2.HalfJoint

open Finset LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Direct25 (Channels charge amount updateAt)
open Greaves (GroupCertificate)
open Greaves.First (prior prior_union bucket_disjoint)
open MarkBuckets (bucket)

noncomputable section

def mediumAt (level : ℕ → ℕ) (i : ℕ) : Finset ℕ := bucket (level 0) (level i)

private theorem medium_zero (level : ℕ → ℕ) : mediumAt level 0=∅ := by
  ext p
  simp [mediumAt,bucket]

private theorem union_medium {level : ℕ → ℕ} (order : Monotone level) (i : ℕ) :
    prior (level 0) ∪ mediumAt level i = prior (level i) :=
  prior_union (order (Nat.zero_le i))

private theorem medium_step {level : ℕ → ℕ} (order : Monotone level) (i : ℕ) :
    mediumAt level i ∪ bucket (level i) (level (i+1)) = mediumAt level (i+1) := by
  have edge_le {a b : ℕ} (bound : a ≤ b) : Cutpoints.edge a ≤ Cutpoints.edge b :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_div_of_nonneg_right (by exact_mod_cast bound) (by norm_num))
  have leftR := edge_le (order (Nat.zero_le i))
  have rightR := edge_le (order (show i ≤ i+1 by omega))
  ext p
  simp only [mediumAt,mem_union,Joint.Packed.bucket_mem]
  constructor
  · rintro (⟨prime,lo,hi⟩ | ⟨prime,lo,hi⟩)
    · exact ⟨prime,lo,hi.trans_le rightR⟩
    · exact ⟨prime,leftR.trans lo,hi⟩
  · rintro ⟨prime,lo,hi⟩
    rcases lt_or_ge (p:ℝ) (Cutpoints.edge (level i)) with below | above
    · exact Or.inl ⟨prime,lo,below⟩
    · exact Or.inr ⟨prime,above,hi⟩

/-- The integer comparisons for each signed table. All addresses are tested
only where the corresponding number of factors fits the score bound. -/
structure Replay (Q top last Y stages : ℕ) (D : ℤ)
    (level : ℕ → ℕ) (group : ℕ → Group) (hard : ℕ → Table) (channels : ℕ → Channels) : Prop where
  seed : ∀ m s, s ≤ top → m ≤ last → (m+1)*level 0 ≤ s →
    let u := decide (Even m)
    charge (if u then amount Y D m s else -amount Y D m s)
      ((hard 0).pos s) ((hard 0).neg s) Y ≤ channels 0 m s u
  step : ∀ i < stages, ∀ m s, s ≤ top → m ≤ last → (m+1)*level (i+1) ≤ s →
    let u := decide (Even m)
    updateAt Q Y top last D (group i) (hard 0) (hard i) (hard (i+1))
      (channels i) m s u ≤ channels (i+1) m s u

/-- A checked prefix of the recurrence bounds the actual half-window residual. -/
theorem replay_sound {Q n left top last Y stages : ℕ} {D : ℤ}
    {level : ℕ → ℕ} {group : ℕ → Group} {hard : ℕ → Table} {channels : ℕ → Channels}
    (qpos : 0 < Q) (ypos : 0 < Y) (order : Monotone level)
    (startCost : 0 ≤ (level 0:ℤ)+D)
    (w : ℕ → ℝ)
    (labels : ∀ i < stages, (group i).score = level (i+1))
    (groups : ∀ i < stages, GroupCertificate Q top (bucket (level i) (level (i+1))) (group i) 1)
    (full : ∀ i < stages, (group i).size*(group i).score ≤ top →
      (bucket (level i) (level (i+1))).card=(group i).size)
    (weights : ∀ i < stages, ∀ q ∈ bucket (level i) (level (i+1)), w q=((group i).score:ℤ)+D)
    (hardSound : ∀ i ≤ stages, HardBounds Q n left top (prior (level i)) (hard i))
    (ledger : Replay Q top last Y stages D level group hard channels) :
    ∀ i ≤ stages, ChannelBounds Q n left top last Y D (prior (level 0))
      (mediumAt level i) w (level i) (channels i) := by
  have weightsBefore : ∀ i ≤ stages, ∀ p ∈ mediumAt level i,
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
    have seed := channel_start (last:=last) ypos D (prior (level 0)) w (level 0)
      (hardSound 0 (Nat.zero_le _))
    intro d s m pd live inside anchor cap cop u par
    apply (seed d s m pd live inside anchor cap cop u par).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg Y)
    subst u
    exact_mod_cast ledger.seed m s live inside anchor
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
    have prime (q : ℕ) (hq : q ∈ prior (level 0) ∪ mediumAt level i) : q.Prime := by
      rw [union_medium order] at hq
      exact (Nat.mem_primesBelow.mp hq).2
    have load : 0 ≤ ((group i).score:ℤ)+D := by
      rw [labels i index]
      have h := order (Nat.zero_le (i+1))
      omega
    have result : ChannelBounds Q n left top last Y D (prior (level 0))
        (mediumAt level i ∪ bucket (level i) (level (i+1))) w
        (group i).score (channels (i+1)) := by
      apply update_sound (v:=level i) (old:=channels i) (base:=hard 0) (before:=hard i)
        (after:=hard (i+1)) (groups i index) qpos (full i index) ypos load prime disjoint
      · intro q member
        obtain ⟨nonneg,up⟩ := weightsBefore i index.le q member
        refine ⟨nonneg,up.trans ?_⟩
        rw [labels i index]
        exact_mod_cast (show (level i:ℤ)+D≤(level (i+1):ℤ)+D by
          have h := order (show i ≤ i+1 by omega); omega)
      · intro q hq
        simpa only [Int.cast_add,Int.cast_natCast] using weights i index q hq
      · rw [labels i index]
        exact order (show i ≤ i+1 by omega)
      · exact ih index.le
      · exact hardSound 0 (Nat.zero_le _)
      · exact before
      · exact after
      · intro m s live inside anchor
        rw [labels i index] at anchor
        exact ledger.step i index m s live inside anchor
    rw [medium_step order,labels i index] at result
    exact result

#print axioms replay_sound

end
end OppermannP2.HalfJoint
