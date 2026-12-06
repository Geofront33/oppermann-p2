import OppermannP2.Analytic.ScoreSievePhysicalSupport
import OppermannP2.Analytic.ScoreSieveScoreGeometry
import LegendreP2.NestedCuts

/-! Exact lattice comparisons for the accepted score word. The prefix and
terminal scores are separate coordinates. -/

namespace OppermannP2.ScoreSieveWordMasks

open LegendreP2.NestedWeights LegendreP2.NestedGeometry

def score (charge : ℕ → ℤ) (xs : List ℕ) : ℕ := (xs.map (fun p => (charge p).toNat)).sum

def addRank (cost rank : ℕ) : ℕ := if rank = 0 then 0 else cost + rank

/-- Zero represents a block with no tested positions. A positive rank is the
least lattice level satisfying all strict tests in the block. -/
def rank (terminal charge : ℕ → ℤ) (checked : Bool) : List ℕ → ℕ
  | [] => 0
  | p :: ps => max (if checked then (terminal p).toNat+1 else 0)
      (addRank (charge p).toNat (rank terminal charge (!checked) ps))

private theorem addRank_max (cost a b : ℕ) :
    addRank cost (max a b) = max (addRank cost a) (addRank cost b) := by
  have step : Monotone (addRank cost) := by
    intro x y order
    unfold addRank
    split_ifs <;> omega
  exact step.map_max

private theorem addRank_add (a b r : ℕ) : addRank a (addRank b r) = addRank (a+b) r := by
  by_cases zero : r=0
  · simp [addRank,zero]
  · simp [addRank,zero,Nat.add_assoc]

private theorem addRank_fits (a r : ℕ) (level : ℤ) :
    addRank a r ≤ level.toNat ↔ r ≤ (level-(a:ℤ)).toNat := by
  by_cases empty : r=0
  · simp [addRank,empty]
  · unfold addRank
    rw [ite_eq_right empty]
    omega

theorem accepted_iff_rank {terminal charge : ℕ → ℤ} {level : ℤ} {checked : Bool} {xs : List ℕ}
    (scores : ∀ p ∈ xs, 0 ≤ charge p ∧ 0 ≤ terminal p) :
    accepted (fun s p => s-charge p) (fun s p => terminal p < s) level checked xs ↔
      rank terminal charge checked xs ≤ level.toNat := by
  induction xs generalizing level checked with
  | nil => simp [accepted,rank]
  | cons p ps ih =>
    have h := scores p List.mem_cons_self
    have tail := ih (level:=level-charge p) (checked:=!checked)
      (fun q hq => scores q (List.mem_cons_of_mem p hq))
    rw [rank,max_le_iff,addRank_fits,Int.toNat_of_nonneg h.1]
    change ((checked=true → terminal p < level) ∧
      accepted (fun s p => s-charge p) (fun s p => terminal p < s) (level-charge p) (!checked) ps) ↔ _
    rw [tail]
    cases checked
    · simp
    · simp
      omega

@[simp] theorem score_append (charge : ℕ → ℤ) (xs ys : List ℕ) :
    score charge (xs++ys) = score charge xs+score charge ys := by
  simp [score]

theorem after_parity (checked : Bool) (xs : List ℕ) :
    «after» checked xs = if xs.length%2=0 then checked else !checked := by
  induction xs generalizing checked with
  | nil => simp [«after»]
  | cons p ps ih =>
    simp only [«after»,List.length_cons,ih]
    by_cases even : ps.length%2=0
    · have odd : (ps.length+1)%2≠0 := by omega
      simp [even,odd]
    · have nextEven : (ps.length+1)%2=0 := by omega
      simp [even,nextEven]

theorem rank_append (terminal charge : ℕ → ℤ) (checked : Bool) (xs ys : List ℕ) :
    rank terminal charge checked (xs++ys) = max (rank terminal charge checked xs)
      (addRank (score charge xs) (rank terminal charge («after» checked xs) ys)) := by
  induction xs generalizing checked with
  | nil => simp [rank,«after»,score,addRank]
  | cons p ps ih =>
    simp only [List.cons_append,rank,ih,addRank_max,addRank_add,score,List.map_cons,List.sum_cons,«after»]
    rw [max_assoc]

theorem rank_three (terminal charge : ℕ → ℤ) (checked : Bool) (s c h : List ℕ) (level : ℕ) :
    rank terminal charge checked (s++c++h) ≤ level ↔
      rank terminal charge checked s ≤ level ∧
      addRank (score charge s) (rank terminal charge («after» checked s) c) ≤ level ∧
      addRank (score charge s) (rank terminal charge («after» («after» checked s) c) h) ≤ level-score charge c := by
  rw [rank_append,rank_append,after_append,score_append,max_le_iff,max_le_iff,and_assoc]
  unfold addRank
  split_ifs <;> omega

noncomputable section

open scoped Classical

def bit {R : Type*} [Zero R] [One R] (p : Prop) : R := if p then 1 else 0

def levelRight (J level : ℕ) : ℕ := min J level+1

def prefixLeft (terminal charge : ℕ → ℤ) (J : ℕ) (checked : Bool) (xs : List ℕ) : ℕ :=
  min (rank terminal charge checked xs) (J+1)

def middleLeft (charge : ℕ → ℤ) (J : ℕ) (xs : List ℕ) : ℕ := min (score charge xs) (J+1)

def middleRight (terminal charge : ℕ → ℤ) (J level : ℕ) (checked : Bool) (xs : List ℕ) : ℕ :=
  let r := rank terminal charge checked xs
  if r=0 then J+2 else levelRight J level-r

def suffixLeft (terminal charge : ℕ → ℤ) (J : ℕ) (checked : Bool) (s h : List ℕ) : ℕ :=
  min (addRank (score charge s) (rank terminal charge checked h)) (J+1)

def suffixRight (charge : ℕ → ℤ) (J level : ℕ) (xs : List ℕ) : ℕ :=
  min J level-score charge xs+1

theorem levelLeft_bounds (terminal charge : ℕ → ℤ) (J : ℕ) (checked : Bool) (s h : List ℕ) :
    prefixLeft terminal charge J checked s ≤ J+1 ∧ middleLeft charge J s ≤ J+1 ∧
      suffixLeft terminal charge J checked s h ≤ J+1 := ⟨min_le_right ..,min_le_right ..,min_le_right ..⟩

theorem levelRight_bounds (terminal charge : ℕ → ℤ) (J level : ℕ) (checked : Bool) (xs : List ℕ) :
    levelRight J level ≤ J+2 ∧ middleRight terminal charge J level checked xs ≤ J+2 ∧
      suffixRight charge J level xs ≤ J+2 := by
  have minimum := min_le_left J level
  simp only [middleRight,levelRight,suffixRight]
  split <;> omega

theorem prefix_cut (terminal charge : ℕ → ℤ) {J level : ℕ} (fits : level ≤ J) (checked : Bool) (xs : List ℕ) :
    prefixLeft terminal charge J checked xs < levelRight J level ↔ rank terminal charge checked xs ≤ level := by
  unfold prefixLeft levelRight
  rw [min_eq_right fits]
  omega

theorem middle_cut (terminal charge : ℕ → ℤ) {J level : ℕ} (fits : level ≤ J) (checked : Bool) (s c : List ℕ) :
    middleLeft charge J s < middleRight terminal charge J level checked c ↔
      addRank (score charge s) (rank terminal charge checked c) ≤ level := by
  simp only [middleLeft,middleRight,levelRight,addRank,min_eq_right fits]
  split <;> omega

theorem suffix_cut (terminal charge : ℕ → ℤ) {J level : ℕ} (fits : level ≤ J) (checked : Bool) (s c h : List ℕ) :
    suffixLeft terminal charge J checked s h < suffixRight charge J level c ↔
      addRank (score charge s) (rank terminal charge checked h) ≤ level-score charge c := by
  unfold suffixLeft suffixRight
  rw [min_eq_right fits]
  omega

/-- Each level comparison has one coordinate on each axis. The level, which
may depend on the marked prime, is read exclusively on the column. -/
def levelMask (terminal charge : ℕ → ℤ) (J level : ℕ) (b bC bH : Bool) (s c h : List ℕ) : ℂ :=
  bit (prefixLeft terminal charge J b s < levelRight J level) *
    bit (middleLeft charge J s < middleRight terminal charge J level bC c) *
    bit (suffixLeft terminal charge J bH s h < suffixRight charge J level c)

theorem levelMask_exact {terminal charge : ℕ → ℤ} {J level : ℕ} (fits : level ≤ J)
    {b bC bH : Bool} {s c h : List ℕ}
    (afterPrefix : «after» b s = bC) (afterMiddle : «after» bC c = bH)
    (scores : ∀ p ∈ s++c++h, 0 ≤ charge p ∧ 0 ≤ terminal p) :
    levelMask terminal charge J level b bC bH s c h =
      bit (accepted (fun l p => l-charge p) (fun l p => terminal p < l) (level:ℤ) b (s++c++h)) := by
  rw [accepted_iff_rank scores,Int.toNat_natCast,rank_three,afterPrefix,afterMiddle]
  rw [levelMask,prefix_cut _ _ fits,middle_cut _ _ fits,suffix_cut _ _ fits]
  unfold bit
  split_ifs <;> simp_all

theorem levelMask_front {terminal charge : ℕ → ℤ} {J level : ℕ} (fits : level ≤ J)
    {b bC : Bool} {s c : List ℕ} (afterPrefix : «after» b s = bC)
    (scores : ∀ p ∈ s++c, 0 ≤ charge p ∧ 0 ≤ terminal p) :
    (bit (prefixLeft terminal charge J b s < levelRight J level) : ℂ) *
       bit (middleLeft charge J s < middleRight terminal charge J level bC c) =
      bit (accepted (fun l p => l-charge p) (fun l p => terminal p < l) (level:ℤ) b (s++c)) := by
  have h := levelMask_exact fits afterPrefix (rfl : «after» bC c = «after» bC c)
    (h:=[]) (by simpa using scores)
  have vacuous : suffixLeft terminal charge J («after» bC c) s [] < suffixRight charge J level c := by
    rw [suffix_cut _ _ fits]
    simp [rank,addRank]
  simpa [levelMask,bit,vacuous] using h

/-- When there is no ordinary column, the two row blocks need only one
comparison with the marked level. -/
theorem levelMask_row_only {terminal charge : ℕ → ℤ} {J level : ℕ} (fits : level ≤ J)
    {b : Bool} {s h : List ℕ} (scores : ∀ p ∈ s++h, 0 ≤ charge p ∧ 0 ≤ terminal p) :
    (bit (prefixLeft terminal charge J b (s++h) < levelRight J level) : ℂ) =
      bit (accepted (fun l p => l-charge p) (fun l p => terminal p < l) (level:ℤ) b (s++h)) := by
  rw [prefix_cut _ _ fits,accepted_iff_rank scores,Int.toNat_natCast]

/-- The actual Euler law supplies the rank hypotheses without any bound
on the size of the score words. -/
theorem actual_scores {terminal : ℕ → ℤ} {xs : List ℕ}
    (odd : ∀ p ∈ xs, 3 ≤ p) (choices : ∀ p ∈ xs, ∃ w > 0, (terminal p,w) ∈ EulerScoreLaw.law p) :
    ∀ p ∈ xs, 0 ≤ EulerScoreLaw.charge p ∧ 0 ≤ terminal p := by
  intro p hp
  obtain ⟨w,positive,member⟩ := choices p hp
  have support := EulerScoreLaw.terminal_support (odd p hp) member positive
  have nonneg : 0 ≤ EulerScoreLaw.charge p := Int.natCast_nonneg _
  exact ⟨nonneg,by omega⟩

/-- Since both coordinates are monotone along the primes, their sum is an
order-preserving rank of the actual keys, with exactly the original ties. -/
def actualKey (terminal : ℕ → ℤ) (p : ℕ) : ℕ := (EulerScoreLaw.charge p+terminal p).toNat

theorem actual_key_order {terminal : ℕ → ℤ} {p q : ℕ} (hp : p.Prime) (pq : p < q)
    (samplesP : ∃ w > 0, (terminal p,w) ∈ EulerScoreLaw.law p)
    (samplesQ : ∃ w > 0, (terminal q,w) ∈ EulerScoreLaw.law q) :
    actualKey terminal p ≤ actualKey terminal q := by
  obtain ⟨wp,positiveP,memberP⟩ := samplesP
  obtain ⟨wq,positiveQ,memberQ⟩ := samplesQ
  unfold actualKey
  apply Int.toNat_le_toNat
  exact add_le_add (EulerScoreLaw.charge_mono pq.le)
    (EulerScoreLaw.terminal_order hp pq memberP memberQ positiveP positiveQ)

theorem actual_key_eq {terminal : ℕ → ℤ} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (samplesP : ∃ w > 0, (terminal p,w) ∈ EulerScoreLaw.law p)
    (samplesQ : ∃ w > 0, (terminal q,w) ∈ EulerScoreLaw.law q) :
    actualKey terminal p = actualKey terminal q ↔
      (EulerScoreLaw.charge p,terminal p) = (EulerScoreLaw.charge q,terminal q) := by
  obtain ⟨wp,positiveP,memberP⟩ := samplesP
  obtain ⟨wq,positiveQ,memberQ⟩ := samplesQ
  have positiveScoreP : 0 ≤ EulerScoreLaw.charge p+terminal p :=
    add_nonneg (Int.natCast_nonneg _) (EulerScoreLaw.law_entry memberP).1
  have positiveScoreQ : 0 ≤ EulerScoreLaw.charge q+terminal q :=
    add_nonneg (Int.natCast_nonneg _) (EulerScoreLaw.law_entry memberQ).1
  constructor
  · intro same
    have sums : EulerScoreLaw.charge p+terminal p=EulerScoreLaw.charge q+terminal q := by
      have cast := congrArg Int.ofNat same
      change ((EulerScoreLaw.charge p+terminal p).toNat:ℤ) =
        ((EulerScoreLaw.charge q+terminal q).toNat:ℤ) at cast
      rwa [Int.toNat_of_nonneg positiveScoreP,Int.toNat_of_nonneg positiveScoreQ] at cast
    rw [Prod.mk.injEq]
    rcases lt_trichotomy p q with less | rfl | greater
    · have lo := EulerScoreLaw.charge_mono less.le
      have hi := EulerScoreLaw.terminal_order hp less memberP memberQ positiveP positiveQ
      omega
    · exact ⟨rfl,rfl⟩
    · have lo := EulerScoreLaw.charge_mono greater.le
      have hi := EulerScoreLaw.terminal_order hq greater memberQ memberP positiveQ positiveP
      omega
  · intro same
    obtain ⟨c,t⟩ := Prod.mk.inj same
    simp only [actualKey,c,t]

theorem actual_envelope {terminal : ℕ → ℤ} {budget : ℤ} {b : Bool} {xs : List ℕ}
    (ordered : xs.Pairwise (· ≥ ·)) (odd : ∀ p ∈ xs, 3 ≤ p)
    (choices : ∀ p ∈ xs, ∃ w > 0, (terminal p,w) ∈ EulerScoreLaw.law p)
    (first : ∀ p rest, xs=p::rest → b=false → 2*EulerScoreLaw.charge p < budget)
    (passes : accepted (fun l p => l-EulerScoreLaw.charge p) (fun l p => terminal p < l) budget b xs) :
    ScoreSieveScoreGeometry.Envelope (ScoreSieveScoreGeometry.scaledIntCharge EulerScoreLaw.delta EulerScoreLaw.charge)
      (EulerScoreLaw.delta*(budget:ℝ)) xs := by
  apply ScoreSieveScoreGeometry.envelope_scaledIntCharge (by norm_num)
  apply ScoreSievePhysicalSupport.prefix_budget (ordered.imp fun h => EulerScoreLaw.charge_mono h)
    (fun p hp => (actual_scores odd choices p hp).1) _ first passes
  intro p hp
  obtain ⟨w,hpos,hmem⟩ := choices p hp
  exact EulerScoreLaw.terminal_support (odd p hp) hmem hpos

/-- The signed coefficient also separates across the actual two axes. -/
theorem sign_split (s c h : List ℕ) :
    (-1:ℂ)^(s++c++h).length = (-1:ℂ)^(s.length+h.length)*(-1:ℂ)^c.length := by
  simp only [List.length_append,pow_add]
  ring

#print axioms accepted_iff_rank
#print axioms levelMask_exact
#print axioms levelMask_front
#print axioms actual_envelope
#print axioms actual_key_eq

end
end OppermannP2.ScoreSieveWordMasks
