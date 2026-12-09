import SharedZeroTailOffers

/-! Head stages partition the score axis. Tail stages partition the
physical-address axis. These two covers turn one computation per stage
into offers for every width-32 row. -/

namespace OppermannP2.FiniteFeeChord.Zero800

open HalfTerminalQuadratic.Rebased (stageCap_le)
open HalfTerminalQuadratic.Shared
open OppermannP2.CoupledLattice.Packed.Extended (State)

def stageScore (t : ℕ) : ℕ := Restart.level 128 t

theorem stageScore_mono : Monotone stageScore := by
  apply monotone_nat_of_le_succ
  intro i
  have order := stageCap_le 0 i
  have cast : (stageScore i:ℤ) ≤ (stageScore (i+1):ℤ) := by
    simpa only [HalfTerminalQuadratic.Rebased.stageCap,stageScore,Nat.mul_zero,Nat.sub_zero] using order
  exact_mod_cast cast

def headStart (stage : ℕ) : ℕ := max firstScore (stageScore stage)
def headPast (stage count : ℕ) : ℕ :=
  if stage < count then min headSplit (stageScore (stage+1)) else headSplit

def tailPast (stage : ℕ) : ℕ :=
  if stage=0 then reference+34 else min (reference+34) (32*((reference+2-stageScore stage)/32)+1)

def tailFirst (stage count : ℕ) : ℕ :=
  if stage < count then max tailStart (tailPast (stage+1)) else tailStart

private theorem upCross {f : ℕ → ℕ} {k count : ℕ} (first : f 0 ≤ k) (last : k < f count) :
    ∃ t < count, f t ≤ k ∧ k < f (t+1) := by
  induction count with
  | zero => omega
  | succ count ih =>
    by_cases live : f count ≤ k
    · exact ⟨count,Nat.lt_succ_self _,live,last⟩
    · obtain ⟨t,inside,lower,upper⟩ := ih (by omega)
      exact ⟨t,inside.trans (Nat.lt_succ_self _),lower,upper⟩

private theorem downCross {f : ℕ → ℕ} {k count : ℕ} (first : k < f 0) (last : f count ≤ k) :
    ∃ t < count, f (t+1)≤k ∧ k < f t := by
  induction count with
  | zero => omega
  | succ count ih =>
    by_cases live : k < f count
    · exact ⟨count,Nat.lt_succ_self _,last,live⟩
    · obtain ⟨t,inside,lower,upper⟩ := ih (by omega)
      exact ⟨t,inside.trans (Nat.lt_succ_self _),lower,upper⟩

theorem headStage {k count : ℕ} (level : stageScore count=headSplit)
    (first : firstScore ≤ k) (inside : k < headSplit) :
    ∃ t < count, headStart t ≤ k ∧ k < headPast t count := by
  obtain ⟨t,live,lower,upper⟩ := upCross (f:=stageScore) (Nat.zero_le k) (level.symm ▸ inside)
  exact ⟨t,live,max_le first lower,by simp only [headPast,ite_eq_left live,lt_min_iff]; exact ⟨inside,upper⟩⟩

theorem tailStage {s count : ℕ} (first : tailStart ≤ s) (inside : s < reference+34) :
    ∃ t ≤ count, tailFirst t count ≤ s ∧ s < tailPast t := by
  by_cases last : s < tailPast count
  · exact ⟨count,le_rfl,by simpa only [tailFirst,lt_irrefl,ite_false] using first,last⟩
  · obtain ⟨t,live,lower,upper⟩ := downCross (f:=tailPast) inside (Nat.le_of_not_gt last)
    exact ⟨t,live.le,by simpa only [tailFirst,ite_eq_left live] using max_le first lower,upper⟩

def checkHeadStage (a b stage count : ℕ) (state : State) (head0 head1 : ℕ → ℕ) : Bool :=
  let first := headStart stage
  (List.range (headPast stage count-first)).all fun i =>
    let k := first+i
    checkHeadStripe a b k stage (head0 k) (head1 k) state == some true

def checkTailStage (stage count : ℕ) (state : State) (tail : ℕ) : Bool :=
  checkTailRange stage (tailFirst stage count) (tailPast stage) state tail

theorem headOffers_of_stages {a b count : ℕ} {states : ℕ → State} {head0 head1 : ℕ → ℕ}
    (chordScope : b ≤ maxRow) (capacity : b-a < 256) (level : stageScore count=headSplit)
    (verified : ∀ t ≤ count, checkHeadStage a b t count (states t) head0 head1=true) :
    HeadOffers (fun t => (states t).frame lastLattice) count a b head0 head1 := by
  intro k first inside
  obtain ⟨t,live,begin,finish⟩ := headStage level first inside
  let i := k-headStart t
  have present : i < headPast t count-headStart t := by omega
  have address : headStart t+i=k := by omega
  have quoted : checkHeadStripe a b k t (head0 k) (head1 k) (states t)=some true := eq_of_beq (by
    have check := List.all_eq_true.mp (verified t live.le) i (List.mem_range.mpr present)
    simpa only [address] using check)
  refine ⟨t,live.le,le_trans (le_max_right _ _) begin,?_⟩
  intro j left right _
  have score : k < rowHeight j := by unfold rowHeight rowLo headSplit at *; omega
  exact checkHeadStripe_at left right chordScope capacity score quoted

theorem tailOffers_of_stages {count tail : ℕ} {states : ℕ → State}
    (level : stageScore count=headSplit)
    (verified : ∀ t ≤ count, checkTailStage t count (states t) tail=true) :
    TailOffers (fun t => (states t).frame lastLattice) count (tailAt tail) := by
  intro s first inside
  obtain ⟨t,live,begin,finish⟩ := tailStage (count:=count) first inside
  have lower : tailStart ≤ tailFirst t count := by
    unfold tailFirst
    split <;> solve | exact le_max_left .. | rfl
  have upper : tailPast t ≤ reference+34 := by
    unfold tailPast
    split <;> solve | exact min_le_left .. | rfl
  exact ⟨t,live,(stageScore_mono live).trans_eq level,
    checkTailRange_at lower upper begin finish (verified t live)⟩

#print axioms headOffers_of_stages
#print axioms tailOffers_of_stages

end OppermannP2.FiniteFeeChord.Zero800
