import LegendreP2.Joint
import LegendreP2.JointWindow
import OppermannP2.HalfJointFee
import OppermannP2.HalfTerminalSharedRestart
import Mathlib.Tactic

/-! A first-hit upper bound using one marked anchor and ordinary
survival at the same address. -/

namespace OppermannP2.FirstHitEnvelopes

open Finset LegendreP2.Joint
noncomputable section

theorem extension_at_cap {S T : Finset ℕ} {w : ℕ → ℝ} {cap : ℝ}
    (included : S ⊆ T) (cap0 : 0 ≤ cap)
    (nonneg : ∀ p∈S, 0 ≤ w p) (added : ∀ p∈T, p∉S → w p ≤ cap) :
    value (emptyWeight T) (singleWeight T w) cap ≤
      value (emptyWeight S) (singleWeight S w) cap := by
  by_cases same : S=T
  · rw [same]
  have card : S.card < T.card := card_lt_card ⟨included,fun h => same (Subset.antisymm included h)⟩
  have tpos : T.card ≠ 0 := by omega
  by_cases single : T.card=1
  · have empty : S=∅ := card_eq_zero.mp (by omega)
    obtain ⟨p,hp⟩ := card_eq_one.mp single
    have weight := added p (hp ▸ mem_singleton_self p) (by simp [empty])
    simpa [hp,empty,value,emptyWeight,singleWeight] using weight
  · have right : 0 ≤ value (emptyWeight S) (singleWeight S w) cap := by
      have zero : 0 ≤ emptyWeight S := by unfold emptyWeight; split <;> norm_num
      have one : 0 ≤ singleWeight S w := by
        unfold singleWeight
        split <;> [exact sum_nonneg nonneg; rfl]
      exact add_nonneg (mul_nonneg zero cap0) one
    simpa [tpos,single,value,emptyWeight,singleWeight] using right

abbrev survival (P : Finset ℕ) (m : ℕ) : ℝ := emptyWeight (hits P m)

theorem actual_shift (P : Finset ℕ) (w : ℕ → ℝ) (m : ℕ) (a b : ℝ) :
    actual P w m a = actual P w m b+(a-b)*survival P m := by
  unfold actual value survival
  ring

/-- The caps used to read the hard states may vary with the group. Their
monotonicity is needed only when replacing hard mass by an upper proof. -/
theorem first_hit_bound (P : ℕ → Finset ℕ) (w : ℕ → ℝ) (cap : ℕ → ℝ)
    (nested : ∀ k, P k ⊆ P (k+1)) (cap0 : ∀ k, 0 ≤ cap k)
    (positive : ∀ k p, p∈P k → 0 ≤ w p)
    (added : ∀ k p, p∈P (k+1) → p∉P k → w p ≤ cap (k+1))
    (m j len : ℕ) (a : ℝ) :
    actual (P (j+1+len)) w m a ≤
      actual (P j) w m (cap (j+1)) +
      (a-cap (j+1+len))*survival (P (j+1+len)) m +
      ∑ t ∈ range len, (cap (j+1+t+1)-cap (j+1+t))*survival (P (j+1+t)) m := by
  let F (i : ℕ) (v : ℝ) := actual (P i) w m v
  let C (t : ℕ) := (cap (j+1+t+1)-cap (j+1+t))*survival (P (j+1+t)) m
  have step (i : ℕ) : F (i+1) (cap (i+1)) ≤ F i (cap (i+1)) := by
    apply extension_at_cap (filter_subset_filter _ (nested i)) (cap0 _)
    · intro p hp
      exact positive _ _ (mem_filter.mp hp).1
    · intro p hp hn
      obtain ⟨h,div⟩ := mem_filter.mp hp
      exact added i p h (fun pin => hn (mem_filter.mpr ⟨pin,div⟩))
  have run (k : ℕ) : F (j+1+k) (cap (j+1+k)) ≤
      F j (cap (j+1)) + ∑ t ∈ range k, C t := by
    induction k with
    | zero => simpa only [Nat.add_zero,range_zero,sum_empty,add_zero] using step j
    | succ k hk =>
      calc
        _ ≤ F (j+1+k) (cap (j+1+k+1)) := step (j+1+k)
        _ = F (j+1+k) (cap (j+1+k))+C k :=
          actual_shift _ _ _ _ _
        _ ≤ _ := by rw [sum_range_succ,←add_assoc]; exact add_le_add hk le_rfl
  rw [actual_shift _ _ _ a (cap (j+1+len))]
  change F (j+1+len) (cap (j+1+len))+(a-cap (j+1+len))*survival (P (j+1+len)) m ≤
    F j (cap (j+1))+(a-cap (j+1+len))*survival (P (j+1+len)) m+∑ t ∈ range len, C t
  linarith only [run len]

def weightedMark (S : Finset ℕ) (P : Finset ℕ) (w v : ℕ → ℝ) (a : ℝ) : ℝ :=
  ∑ m ∈ S, v m * actual P w m a

def weightedHard (S : Finset ℕ) (P : Finset ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ m ∈ S, v m * survival P m

/-- Summing the pointwise envelope preserves the same physical address
on every ordinary hard mass. -/
theorem weighted_first_hit_bound (S : Finset ℕ) (P : ℕ → Finset ℕ) (w v : ℕ → ℝ)
    (cap : ℕ → ℝ) (nested : ∀ k, P k ⊆ P (k+1)) (cap0 : ∀ k, 0 ≤ cap k)
    (positive : ∀ k p, p∈P k → 0 ≤ w p)
    (added : ∀ k p, p∈P (k+1) → p∉P k → w p ≤ cap (k+1))
    (window : ∀ m∈S, 0 ≤ v m) (j len : ℕ) (a : ℝ) :
    weightedMark S (P (j+1+len)) w v a ≤
      weightedMark S (P j) w v (cap (j+1)) +
      (a-cap (j+1+len))*weightedHard S (P (j+1+len)) v +
      ∑ t ∈ range len, (cap (j+1+t+1)-cap (j+1+t))*weightedHard S (P (j+1+t)) v := by
  unfold weightedMark weightedHard
  calc
    _ ≤ ∑ m ∈ S, v m * (actual (P j) w m (cap (j+1))+
        (a-cap (j+1+len))*survival (P (j+1+len)) m+
        ∑ t ∈ range len, (cap (j+1+t+1)-cap (j+1+t))*survival (P (j+1+t)) m) :=
      sum_le_sum (fun m hm => mul_le_mul_of_nonneg_left
        (first_hit_bound P w cap nested cap0 positive added m j len a) (window m hm))
    _ = _ := by
      simp_rw [mul_add, sum_add_distrib, mul_sum]
      congr 1
      · congr 1
        apply sum_congr rfl
        intro m _
        ring
      · rw [sum_comm]
        apply sum_congr rfl
        intro t _
        apply sum_congr rfl
        intro m _
        ring

#print axioms extension_at_cap
#print axioms first_hit_bound
#print axioms weighted_first_hit_bound

/-- Replacing hard masses by upper estimates is sound at one fixed
address, because the consecutive cap increments are nonnegative. -/
theorem quote_from_hard (S : Finset ℕ) (P : ℕ → Finset ℕ) (w v : ℕ → ℝ)
    (cap hard : ℕ → ℝ) (nested : ∀ k, P k ⊆ P (k+1)) (cap0 : ∀ k, 0 ≤ cap k)
    (cap_mono : Monotone cap)
    (positive : ∀ k p, p∈P k → 0 ≤ w p)
    (added : ∀ k p, p∈P (k+1) → p∉P k → w p ≤ cap (k+1))
    (window : ∀ m∈S, 0 ≤ v m) (j len : ℕ) {a anchor : ℝ}
    (target : cap (j+1+len) ≤ a)
    (old : weightedMark S (P j) w v (cap (j+1)) ≤ anchor)
    (upper : ∀ k, weightedHard S (P k) v ≤ hard k) :
    weightedMark S (P (j+1+len)) w v a ≤
      anchor+(a-cap (j+1+len))*hard (j+1+len) +
      ∑ t ∈ range len, (cap (j+1+t+1)-cap (j+1+t))*hard (j+1+t) := by
  apply (weighted_first_hit_bound S P w v cap nested cap0 positive added window j len a).trans
  apply add_le_add (add_le_add old (mul_le_mul_of_nonneg_left (upper _) (sub_nonneg.mpr target)))
  apply sum_le_sum
  intro t _
  exact mul_le_mul_of_nonneg_left (upper _) (sub_nonneg.mpr (cap_mono (Nat.le_succ _)))

#print axioms quote_from_hard

open OppermannP2.HalfJoint
open OppermannP2.HalfGreaves.Recurrence (hardWeight hardWeight_nonneg multiples)
open OppermannP2.SieveMass (halfInterval)

/-- The first-hit inequality for the actual window, with its fixed wheel
and the same normalization as the ordinary-channel seed and readouts. -/
theorem signed_first_hit_bound (Q n A d : ℕ) (base : Finset ℕ) (P : ℕ → Finset ℕ)
    (w cap : ℕ → ℝ) (nested : ∀ k, P k ⊆ P (k+1)) (cap0 : ∀ k, 0 ≤ cap k)
    (positive : ∀ k p, p∈P k → 0 ≤ w p)
    (added : ∀ k p, p∈P (k+1) → p∉P k → w p ≤ cap (k+1))
    (j len : ℕ) (a : ℝ) :
    signed Q n A d (jointWeight n A base (P (j+1+len)) w a) true ≤
      signed Q n A d (jointWeight n A base (P j) w (cap (j+1))) true +
      (a-cap (j+1+len))*hardMass Q n A d (base ∪ P (j+1+len)) +
      ∑ t ∈ range len, (cap (j+1+t+1)-cap (j+1+t))*hardMass Q n A d (base ∪ P (j+1+t)) := by
  classical
  let v (m : ℕ) := if d ∣ m then hardWeight n A base m else 0
  let c := (Q:ℝ)*((d:ℝ)/width n)
  have c0 : 0 ≤ c := by dsimp [c, width]; positivity
  have window (m : ℕ) (_ : m ∈ halfInterval n A) : 0 ≤ v m := by
    unfold v
    split <;> first | exact hardWeight_nonneg n A base m | rfl
  have mark (k : ℕ) (r : ℝ) :
      signed Q n A d (jointWeight n A base (P k) w r) true =
        c * weightedMark (halfInterval n A) (P k) w v r := by
    unfold signed weightedMark multiples
    simp only [LegendreP2.FiniteSieve.sign, ite_true, one_mul, c]
    congr 1
    apply sum_congr rfl
    intro m _
    by_cases dm : d ∣ m <;> simp [dm, v, jointWeight]
  have hard (k : ℕ) : hardMass Q n A d (base ∪ P k) =
      c * weightedHard (halfInterval n A) (P k) v := by
    unfold hardMass signed weightedHard multiples
    simp only [LegendreP2.FiniteSieve.sign, ite_true, one_mul, c]
    congr 1
    apply sum_congr rfl
    intro m _
    by_cases dm : d ∣ m <;> simp [dm, v, hard_union, survival, emptyWeight]
  simp_rw [mark, hard]
  have inequality := mul_le_mul_of_nonneg_left
    (weighted_first_hit_bound (halfInterval n A) P w v cap nested cap0 positive added window j len a) c0
  rw [mul_add, mul_add, mul_sum] at inequality
  exact inequality.trans_eq (by simp only [mul_left_comm])

/-- The actual finite sieve may choose its last group past the requested
residual cap. Only the final term then reads the lower ordinary channel. -/
theorem signed_quote_from_hard (Q n A d : ℕ) (base : Finset ℕ) (P : ℕ → Finset ℕ)
    (w : ℕ → ℝ) (cap upper lower : ℕ → ℤ)
    (nested : ∀ k, P k ⊆ P (k+1)) (cap0 : ∀ k, 0 ≤ cap k) (cap_mono : Monotone cap)
    (positive : ∀ k p, p∈P k → 0 ≤ w p)
    (added : ∀ k p, p∈P (k+1) → p∉P k → w p ≤ cap (k+1))
    (j len : ℕ) {a anchor : ℤ}
    (old : signed Q n A d (jointWeight n A base (P j) w (cap (j+1))) true ≤ anchor)
    (bounds : ∀ k ≤ j+1+len, hardMass Q n A d (base ∪ P k) ≤ upper k ∧
      -hardMass Q n A d (base ∪ P k) ≤ lower k) :
    signed Q n A d (jointWeight n A base (P (j+1+len)) w a) true ≤
      ((anchor + linear (a-cap (j+1+len)) (upper (j+1+len)) (lower (j+1+len)) +
        ∑ t ∈ range len, (cap (j+1+t+1)-cap (j+1+t))*upper (j+1+t) : ℤ) : ℝ) := by
  have first := signed_first_hit_bound Q n A d base P w (fun k => (cap k : ℝ)) nested
    (fun k => by exact_mod_cast cap0 k) positive added j len a
  have finalBounds := bounds (j+1+len) le_rfl
  have last := linear_ge (c:=a-cap (j+1+len)) finalBounds.1 finalBounds.2
  push_cast at last ⊢
  refine first.trans (add_le_add (add_le_add old last) ?_)
  apply sum_le_sum
  intro t ht
  have ordered : (cap (j+1+t):ℝ) ≤ cap (j+1+t+1) := by
    exact_mod_cast cap_mono (Nat.le_succ _)
  exact mul_le_mul_of_nonneg_left (bounds _ (Nat.add_le_add_left (mem_range.mp ht).le _)).1
    (sub_nonneg.mpr ordered)

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Greaves (score)
open LegendreP2.Cutpoints (edge)
open private lt_edge from LegendreP2.JointWindow

/-- Connect a two-sided ordinary-channel quote at the physical residual
to the exact marked-prime fee imported by the finite count theorem. -/
theorem physical_fee_from_signed_bound {Q n A p z J Y level fee : ℕ}
    {P : Finset ℕ} {w : ℕ → ℝ} (zpos : 0 < z) (ypos : 0 < Y)
    (prime : p.Prime) (last : (p:ℝ) < edge Y) (before : level ≤ smallScore p)
    (space : 2*level+Y ≤ J) (rough : (J:ℝ)-2*Y ≤ score z)
    (marks : ∀ q∈P, q.Prime ∧ score q < (level:ℝ) ∧ score q-((J:ℝ)-2*Y) ≤ w q)
    (paid : signed Q n A p (jointWeight n A z.primesBelow P w ((Y:ℝ)-smallScore p)) true ≤
      (Y:ℝ)*fee) :
    (p:ℝ)*((Q:ℝ)/width n)*localFee n A p z J Y/Y ≤ fee := by
  have live : smallScore p < Y := (BuchstabTwoCut.score_lt_edge prime).mpr last
  have ek : edge (smallScore p) ≤ (p:ℝ) :=
    le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge prime).mpr (lt_irrefl _))
  have start := (Joint.Packed.in_bucket_score (Joint.Packed.bucket_mem.mpr
    ⟨prime, ek, (BuchstabTwoCut.score_lt_edge prime).mp (Nat.lt_succ_self _)⟩)).1
  have pEdge : edge level ≤ (p:ℝ) :=
    le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge prime).mpr (not_lt_of_ge before))
  have members : ∀ q∈P, q.Prime ∧ q<p ∧ score q<(level:ℝ) ∧
      score q-((J:ℝ)-2*Y) ≤ w q := by
    intro q hq
    obtain ⟨qp, qs, qw⟩ := marks q hq
    have earlier := (lt_edge qp _).mp qs
    exact ⟨qp, by exact_mod_cast earlier.trans_le pEdge, qs, qw⟩
  have enough : 2*(level:ℝ) ≤ J-Y := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast space
  have bound := fee_of_half_state zpos rough start (by exact_mod_cast live.le)
    enough le_rfl members paid
  exact bound.trans_eq (mul_div_cancel_left₀ (fee:ℝ) (by exact_mod_cast ypos.ne'))

#print axioms signed_first_hit_bound
#print axioms signed_quote_from_hard
#print axioms physical_fee_from_signed_bound

open OppermannP2.HalfTerminalFive
open OppermannP2.HalfTerminalQuadratic.Shared.Restart
open OppermannP2.HalfJoint.ImplicitGroups (MassEdgeBound)
open private agrees next_level stage_le from OppermannP2.HalfTerminalSharedRestart

/-- The cap attached to a physical group, before any row-specific residual. -/
def groupCap (origin trim k : ℕ) : ℤ := ((level origin k-2*trim:ℕ):ℤ)

private theorem selected_mono (origin : ℕ) : Monotone (selected origin) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

private theorem level_mono (origin : ℕ) : Monotone (level origin) :=
  monotone_nat_of_le_succ fun k => by rw [next_level]; exact stage_le origin k

private theorem price_stable {origin trim first last p : ℕ}
    (later : first ≤ last) (hp : p∈selected origin first) :
    price origin trim last p = price origin trim first p := by
  induction last, later using Nat.le_induction with
  | base => rfl
  | succ k later ih => exact (agrees (selected_mono origin later hp)).trans ih

/-- For the released group definitions, the entire marked quote can be
made from the ordinary mass at each stage of a single physical address. -/
theorem restart_quote (Q n A d origin trim len : ℕ) (upper lower : ℕ → ℤ) (a : ℤ)
    (scale : 2*trim ≤ Layout.level origin) (mass : MassEdgeBound)
    (bounds : ∀ k ≤ 1+len, hardMass Q n A d (Layout.prior (origin+k)) ≤ upper k ∧
      -hardMass Q n A d (Layout.prior (origin+k)) ≤ lower k) :
    signed Q n A d (jointWeight n A (Layout.prior origin) (selected origin (1+len))
      (price origin trim (1+len)) a) true ≤
      ((groupCap origin trim 1*upper 0 +
        linear (a-groupCap origin trim (1+len)) (upper (1+len)) (lower (1+len)) +
        ∑ t ∈ range len, (groupCap origin trim (1+t+1)-groupCap origin trim (1+t))*upper (1+t) : ℤ) : ℝ) := by
  let stop := 1+len
  let stage (i : ℕ) := min i stop
  let P : ℕ → Finset ℕ := fun k => selected origin (stage k)
  let cap : ℕ → ℤ := fun k => groupCap origin trim (stage k)
  let w := price origin trim stop
  have stage_le_stop (k : ℕ) : stage k ≤ stop := min_le_right _ _
  have stage_mono : Monotone stage := fun _ _ le => min_le_min_right _ le
  have stage_eq (k : ℕ) (hk : k ≤ stop) : stage k = k := min_eq_left hk
  have stable {k p : ℕ} (hp : p∈P k) : w p = price origin trim (stage k) p :=
    price_stable (stage_le_stop k) hp
  have mono : Monotone cap := fun _ _ le => by
    unfold cap groupCap
    exact_mod_cast Nat.sub_le_sub_right (level_mono origin (stage_mono le)) (2*trim)
  have positive (k p : ℕ) (hp : p∈P k) : 0 ≤ w p := by
    rw [stable hp]
    exact (marks scale mass p hp).2.2.2.1
  have weight (k p : ℕ) (hp : p∈P (k+1)) (_ : p∉P k) : w p ≤ cap (k+1) := by
    rw [stable hp]
    simpa only [cap, groupCap, Int.cast_natCast] using (marks scale mass p hp).2.2.2.2
  have old : signed Q n A d (jointWeight n A (Layout.prior origin) (P 0) w (cap 1)) true ≤
      ((groupCap origin trim 1*upper 0:ℤ):ℝ) := by
    rw [show P 0 = ∅ by simp [P, stage, selected], signed_empty]
    have bound := (bounds 0 (Nat.zero_le _)).1
    rw [Nat.add_zero] at bound
    have nonnegative : 0 ≤ (cap 1:ℝ) := by unfold cap groupCap; positivity
    simpa only [cap, stage_eq 1 (by dsimp [stop]; omega), Int.cast_mul] using
      mul_le_mul_of_nonneg_left bound nonnegative
  have out := signed_quote_from_hard Q n A d (Layout.prior origin) P w cap upper lower
    (fun k => selected_mono origin (stage_mono (Nat.le_succ k)))
    (fun _ => Int.natCast_nonneg _) mono positive weight 0 len (a:=a) old (by
      intro k hk
      unfold P
      rw [stage_eq k (by simpa only [Nat.zero_add] using hk), prior_eq]
      exact bounds k (by simpa only [Nat.zero_add] using hk))
  simp only [Nat.zero_add] at out
  have sum_eq : ∑ t ∈ range len, (cap (1+t+1)-cap (1+t))*upper (1+t) =
      ∑ t ∈ range len, (groupCap origin trim (1+t+1)-groupCap origin trim (1+t))*upper (1+t) := by
    apply sum_congr rfl
    intro t ht
    have lt := mem_range.mp ht
    simp only [cap, stage_eq (1+t+1) (by dsimp [stop]; omega), stage_eq (1+t) (by dsimp [stop]; omega)]
  rw [sum_eq] at out
  simpa only [P, cap, stage_eq stop le_rfl, w, stop] using out

#print axioms restart_quote

/-- An ordinary sieve that skips the first block detects the two-hit loss
of the envelope. The right side needs only one nonprefix survival value. -/
theorem two_block_hits_eq (P B C : Finset ℕ) (m : ℕ) :
    (if (hits P m).card = 0 ∧ (hits B m).card ≠ 0 ∧ (hits C m).card ≠ 0
       then 1 else 0 : ℝ) =
      survival P m - survival (P ∪ B) m - survival (P ∪ C) m + survival (P ∪ B ∪ C) m := by
  classical
  have hit_union (U V : Finset ℕ) : hits (U∪V) m = hits U m ∪ hits V m := by
    ext p
    simp only [hits, mem_filter, mem_union]
    tauto
  simp only [survival, emptyWeight, hit_union, card_eq_zero, union_eq_empty]
  by_cases hp : hits P m = ∅ <;> by_cases hb : hits B m = ∅ <;>
    by_cases hc : hits C m = ∅ <;> simp [hp, hb, hc]

#print axioms two_block_hits_eq

/-- A confirmed second hit allows the first group's entire cap to be
deducted from the telescoping bound. -/
theorem first_hit_with_block_refund (P : ℕ → Finset ℕ) (B C : Finset ℕ)
    (w cap : ℕ → ℝ) (nested : ∀ k, P k ⊆ P (k+1))
    (cap0 : ∀ k, 0 ≤ cap k) (cap_mono : Monotone cap)
    (positive : ∀ k p, p∈P k → 0 ≤ w p)
    (added : ∀ k p, p∈P (k+1) → p∉P k → w p ≤ cap (k+1))
    (m j len : ℕ) (a : ℝ) (hb : B ⊆ P (j+1+len))
    (hc : C ⊆ P (j+1+len)) (dis : Disjoint B C) :
    actual (P (j+1+len)) w m a ≤
      actual (P j) w m (cap (j+1)) +
      (a-cap (j+1+len))*survival (P (j+1+len)) m +
      ∑ t ∈ range len, (cap (j+1+t+1)-cap (j+1+t))*survival (P (j+1+t)) m -
      cap (j+1)*(survival (P j) m - survival (P j ∪ B) m - survival (P j ∪ C) m +
        survival (P j ∪ B ∪ C) m) := by
  classical
  rw [← two_block_hits_eq]
  split
  · rename_i event
    obtain ⟨q, hq⟩ := card_pos.mp (Nat.pos_of_ne_zero event.2.1)
    obtain ⟨r, hr⟩ := card_pos.mp (Nat.pos_of_ne_zero event.2.2)
    obtain ⟨qb, qd⟩ := mem_filter.mp hq
    obtain ⟨rc, rd⟩ := mem_filter.mp hr
    have distinct : q ≠ r := fun eq => disjoint_left.mp dis qb (eq ▸ rc)
    have both : {q,r} ⊆ hits (P (j+1+len)) m := by
      intro p hp
      rcases mem_insert.mp hp with rfl | other
      · exact mem_filter.mpr ⟨hb qb, qd⟩
      · have eq := mem_singleton.mp other
        subst p
        exact mem_filter.mpr ⟨hc rc, rd⟩
    have at_least : 2 ≤ (hits (P (j+1+len)) m).card :=
      (by simp [distinct] : 2 ≤ ({q,r}:Finset ℕ).card).trans (card_le_card both)
    have nonneg : 0 ≤ ∑ t ∈ range len, (cap (j+1+t+1)-cap (j+1+t))*survival (P (j+1+t)) m := by
      apply sum_nonneg
      intro t _
      apply mul_nonneg (sub_nonneg.mpr (cap_mono (Nat.le_succ _)))
      unfold survival emptyWeight
      split <;> norm_num
    simp only [actual, survival, value, emptyWeight, singleWeight, event.1,
      show (hits (P (j+1+len)) m).card ≠ 0 by omega,
      show (hits (P (j+1+len)) m).card ≠ 1 by omega,
      Nat.zero_ne_one, ite_true, ite_false, zero_mul, one_mul, mul_zero, mul_one, add_zero]
    simp only [survival, emptyWeight] at nonneg
    linarith only [nonneg]
  · simp only [mul_zero, sub_zero]
    exact first_hit_bound P w cap nested cap0 positive added m j len a

#print axioms first_hit_with_block_refund

end
end OppermannP2.FirstHitEnvelopes

