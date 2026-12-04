import OppermannP2.HalfTerminalQuadraticPackedSuffixHard
import OppermannP2.HalfTerminalQuadraticTransition

/-! A terminal update at or above a cutoff is independent of all earlier addresses. -/

namespace OppermannP2.HalfTerminalQuadratic

open LegendreP2 LegendreP2.FiniteSieve
open private translatedOffer channelOffers from OppermannP2.HalfTerminalQuadraticWords
open private hardAfter from OppermannP2.HalfTerminalQuadraticUpdate

set_option Elab.async false
set_option maxRecDepth 5500
attribute [local irreducible] step

structure TerminalWords.SameSuffix (a b : TerminalWords) (offset : ℕ) : Prop where
  pos : ∀ s, offset ≤ s → a.hard.pos s=b.hard.pos s
  neg : ∀ s, offset ≤ s → a.hard.neg s=b.hard.neg s
  mark : ∀ s, offset ≤ s → ∀ m up, a.marks m s up=b.marks m s up

namespace TerminalWords.SameSuffix

variable {a b : TerminalWords} {offset s : ℕ}

theorem child {base : Table} (same : a.SameSuffix b offset) (inside : offset ≤ s)
    (initial : Bool) (weight m : ℕ) (up : Bool) :
    a.childAt base initial weight s m up=b.childAt base initial weight s m up := by
  simp only [childAt,same.pos s inside,same.neg s inside,same.mark s inside]

theorem read_eq (same : a.SameSuffix b offset) (inside : offset ≤ s)
    (initial : Bool) (level residual : ℕ) (up : Bool) :
    a.read initial level s residual up=b.read initial level s residual up := by
  have branches :
      channelOffers a.hard a.marks s (TerminalWords.lastChannel initial level s) residual up =
        channelOffers b.hard b.marks s (TerminalWords.lastChannel initial level s) residual up := by
    funext m
    simp only [channelOffers,translatedOffer,same.pos s inside,same.neg s inside,same.mark s inside]
  simp only [TerminalWords.read,signedWordAt,branches,translatedOffer,
    same.pos s inside,same.neg s inside,same.mark s inside]

theorem correction_eq (same : a.SameSuffix b offset) (inside : offset ≤ s)
    (Q m degree : ℕ) (g : Group) :
    a.correction Q s m degree g=b.correction Q s m degree g := by
  have shifted := inside.trans (Nat.le_add_right s ((degree+1)*g.score))
  simp only [TerminalWords.correction,same.pos _ shifted]

theorem truncated_eq (same : a.SameSuffix b offset) (inside : offset ≤ s)
    (base : Table) (initial up : Bool) (Q weight m degree : ℕ) (g : Group) :
    a.truncated base initial up Q weight s m degree g (a.correction Q s m degree g)=
      b.truncated base initial up Q weight s m degree g (b.correction Q s m degree g) := by
  have children (i : ℕ) :
      a.childAt base initial weight (s+i*g.score) (m+i) (FiniteSieve.flip up i)=
        b.childAt base initial weight (s+i*g.score) (m+i) (FiniteSieve.flip up i) :=
    same.child (inside.trans (Nat.le_add_right ..)) initial weight (m+i) (FiniteSieve.flip up i)
  simp only [TerminalWords.truncated,same.correction_eq inside,children]

theorem occupied_eq (same : a.SameSuffix b offset) (inside : offset ≤ s)
    (initial : Bool) (Q level m x y M : ℕ) (g : Group) :
    a.occupied initial Q level s m x y M g=b.occupied initial Q level s m x y M g := by
  simp only [TerminalWords.occupied,same.mark s inside,
    same.read_eq (inside.trans (Nat.le_add_right s g.score))]

theorem quadratic_eq (same : a.SameSuffix b offset) (inside : offset ≤ s)
    (initial : Bool) (Q root level m x y M : ℕ) (g : Group) :
    a.quadratic initial Q root level s m x y M g=b.quadratic initial Q root level s m x y M g := by
  simp only [TerminalWords.quadratic,same.mark s inside,
    same.read_eq (inside.trans (Nat.le_add_right s g.score)),
    same.read_eq (inside.trans (Nat.le_add_right s (2*g.score)))]

theorem ordinaryHard_eq (same : a.SameSuffix b offset) (inside : offset ≤ s)
    (live : s ≤ terminalHigh) (Q : ℕ) (g : Group) :
    (step Q terminalHigh g a.hard).pos s=(step Q terminalHigh g b.hard).pos s ∧
      (step Q terminalHigh g a.hard).neg s=(step Q terminalHigh g b.hard).neg s := by
  have suffix : tableSuffix offset a.hard=tableSuffix offset b.hard :=
    congrArg₂ Table.mk (funext fun i => same.pos _ (Nat.le_add_right offset i))
      (funext fun i => same.neg _ (Nat.le_add_right offset i))
  have localFit : s-offset ≤ terminalHigh-offset := Nat.sub_le_sub_right live _
  have x := hard_step_suffix_read Q (terminalHigh-offset) offset g a.hard localFit
  have y := hard_step_suffix_read Q (terminalHigh-offset) offset g b.hard localFit
  rw [suffix,Nat.add_sub_of_le (inside.trans live),Nat.add_sub_of_le inside] at x
  rw [Nat.add_sub_of_le (inside.trans live),Nat.add_sub_of_le inside] at y
  exact ⟨x.1.symm.trans y.1,x.2.symm.trans y.2⟩

private theorem hard_update_eq (same : a.SameSuffix b offset) (inside : offset ≤ s)
    {top Q M : ℕ} {g : Group}
    (next : (step Q top g a.hard).pos s=(step Q top g b.hard).pos s ∧
      (step Q top g a.hard).neg s=(step Q top g b.hard).neg s) :
    (hardAfter top Q M g a.hard).pos s=(hardAfter top Q M g b.hard).pos s ∧
      (hardAfter top Q M g a.hard).neg s=(hardAfter top Q M g b.hard).neg s := by
  simp only [hardAfter,next.1,next.2,same.pos s inside,
    same.neg _ (inside.trans (Nat.le_add_right s g.score)),
    same.pos _ (inside.trans (Nat.le_add_right s (2*g.score))),eq_self,true_and]

theorem hard_eq (same : a.SameSuffix b offset) (inside : offset ≤ s)
    (live : s ≤ terminalHigh) (Q M : ℕ) (g : Group) :
    (terminalHardAfter Q M g a.hard).pos s=(terminalHardAfter Q M g b.hard).pos s ∧
      (terminalHardAfter Q M g a.hard).neg s=(terminalHardAfter Q M g b.hard).neg s :=
  same.hard_update_eq inside (M:=M) (same.ordinaryHard_eq inside live Q g)

theorem marked_eq (same : a.SameSuffix b offset) (inside : offset ≤ s) (live : s ≤ terminalHigh)
    (base : Table) (initial up : Bool) (Q level previousWeight M m : ℕ) (g : Group) :
    (a.advance base initial Q level previousWeight M g).marks m s up=
      (b.advance base initial Q level previousWeight M g).marks m s up := by
  have hard := same.hard_eq inside live Q M g
  have ordinary (channel : ℕ) :
      truncationOffers a base initial up Q previousWeight s channel g =
        truncationOffers b base initial up Q previousWeight s channel g := by
    simp only [truncationOffers,same.truncated_eq inside]
  have occupied (channel : ℕ) :
      occupancyOffers a initial up Q level s channel M g=occupancyOffers b initial up Q level s channel M g := by
    simp only [occupancyOffers,same.occupied_eq inside,same.quadratic_eq inside]
  have localEq (channel : ℕ) :
      localMark a base (terminalHardAfter Q M g a.hard) initial up Q level previousWeight s channel M g=
        localMark b base (terminalHardAfter Q M g b.hard) initial up Q level previousWeight s channel M g := by
    simp only [localMark,ordinary,occupied,fallbackAt,hard.1,hard.2]
  induction m with
  | zero => exact localEq 0
  | succ m earlier =>
    simp only [TerminalWords.advance,nextMark.eq_2] at earlier ⊢
    simp only [localEq,neighborAt,hard.1,hard.2,earlier]

end TerminalWords.SameSuffix

def TerminalWords.patchSuffix (before stored : TerminalWords) (offset : ℕ) : TerminalWords :=
  ⟨⟨fun s => if s < offset then before.hard.pos s else stored.hard.pos s,
     fun s => if s < offset then before.hard.neg s else stored.hard.neg s⟩,
    fun m s up => if s < offset then before.marks m s up else stored.marks m s up⟩

theorem TerminalWords.patchSuffix_agrees (before stored : TerminalWords) (offset : ℕ) :
    (before.patchSuffix stored offset).SameSuffix stored offset := by
  constructor
  · intro s inside
    simp only [TerminalWords.patchSuffix,ite_eq_right (not_lt_of_ge inside)]
  · intro s inside
    simp only [TerminalWords.patchSuffix,ite_eq_right (not_lt_of_ge inside)]
  · intro s inside m up
    simp only [TerminalWords.patchSuffix,ite_eq_right (not_lt_of_ge inside)]

theorem TerminalWords.patchSuffix_sound {Q n A lower level offset : ℕ} {initial : Bool}
    {base P : Finset ℕ} {w : ℕ → ℝ} {before stored : TerminalWords}
    (prior : before.Sound Q n A lower level initial base P w)
    (hard : ∀ {d s}, offset ≤ s → TerminalCell lower (base∪P) d s →
      HalfJoint.hardMass Q n A d (base∪P) ≤ stored.hard.pos s ∧
      -HalfJoint.hardMass Q n A d (base∪P) ≤ stored.hard.neg s)
    (marks : ∀ {d s m}, offset ≤ s → TerminalCell lower (base∪P) d s → m < 4 →
      initial=true ∨ (m+1)*level ≤ s → ∀ up,
      HalfJoint.signed Q n A d (HalfJoint.jointWeight n A base P w (channelResidual s m)) up ≤
        stored.marks m s up) :
    (before.patchSuffix stored offset).Sound Q n A lower level initial base P w := by
  constructor
  · intro d s cell
    by_cases early : s < offset
    · simpa only [TerminalWords.patchSuffix,ite_eq_left early] using prior.hard cell
    · simpa only [TerminalWords.patchSuffix,ite_eq_right early] using hard (le_of_not_gt early) cell
  · intro d s m cell small fits up
    by_cases early : s < offset
    · simpa only [TerminalWords.patchSuffix,ite_eq_left early] using prior.marked cell small fits up
    · simpa only [TerminalWords.patchSuffix,ite_eq_right early] using marks (le_of_not_gt early) cell small fits up

#print axioms TerminalWords.SameSuffix.marked_eq
#print axioms TerminalWords.patchSuffix_sound

end OppermannP2.HalfTerminalQuadratic
