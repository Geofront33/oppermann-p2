import OppermannP2.HalfTerminalQuadraticStateSuffix

/-! Address dependence of an update on a finite window. -/

namespace OppermannP2.HalfTerminalQuadratic

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Direct25 (term)
open private translatedOffer channelOffers from OppermannP2.HalfTerminalQuadraticWords
open private hardAfter from OppermannP2.HalfTerminalQuadraticUpdate

set_option Elab.async false
set_option maxRecDepth 9000
attribute [local irreducible] step

structure TerminalWords.SameWindow (a b : TerminalWords) (first stop : ℕ) : Prop where
  pos : ∀ s, first ≤ s → s < stop → a.hard.pos s=b.hard.pos s
  neg : ∀ s, first ≤ s → s < stop → a.hard.neg s=b.hard.neg s
  mark : ∀ s, first ≤ s → s < stop → ∀ m up, a.marks m s up=b.marks m s up

/-- Agreement at any collection of physical addresses. -/
structure TerminalWords.SameOn (a b : TerminalWords) (selected : ℕ → Prop) : Prop where
  pos : ∀ s, selected s → a.hard.pos s=b.hard.pos s
  neg : ∀ s, selected s → a.hard.neg s=b.hard.neg s
  mark : ∀ s, selected s → ∀ m up, a.marks m s up=b.marks m s up

namespace TerminalWords.SameOn

variable {a b : TerminalWords} {selected : ℕ → Prop} {s : ℕ}

/-- Every address used by a single stage is selected, including its unshifted address. -/
def Covers (selected : ℕ → Prop) (s : ℕ) (g : Group) : Prop :=
  ∀ j ≤ max 2 g.size, s+j*g.score ≤ terminalHigh → selected (s+j*g.score)

private theorem layer {g : Group} (covers : Covers selected s g) {j : ℕ}
    (bounded : j ≤ max 2 g.size) (live : s+j*g.score ≤ terminalHigh) :
    selected (s+j*g.score) := covers j bounded live

private theorem layer_zero {g : Group} (covers : Covers selected s g) (live : s ≤ terminalHigh) :
    selected s := by
  simpa only [Nat.zero_mul,Nat.add_zero] using layer covers (Nat.zero_le _) (by simpa using live : s+0*g.score ≤ terminalHigh)

private theorem atSign (same : a.SameOn b selected) {x : ℕ}
    (inside : selected x) (up : Bool) : a.hard.atSign up x=b.hard.atSign up x := by
  cases up <;> simp [Table.atSign,same.pos x inside,same.neg x inside]

private theorem scan_eq (same : a.SameOn b selected) {g : Group}
    (covers : Covers selected s g) (live : s ≤ terminalHigh) (Q : ℕ) (up : Bool) {j : ℕ}
    (bound : j ≤ min g.size ((terminalHigh-s)/g.score)) (positive : 0 < g.score) :
    scan Q g a.hard up s j=scan Q g b.hard up s j := by
  induction j with
  | zero =>
    have localAddress := layer_zero covers live
    simp only [scan,atSign same localAddress,same.pos s localAddress]
  | succ j ih =>
    have cap := (le_min_iff.mp bound)
    have shifted : s+(j+1)*g.score ≤ terminalHigh := by
      have legal := (Nat.le_div_iff_mul_le positive).mp cap.2
      omega
    have localAddress := layer covers (cap.1.trans (le_max_right ..)) shifted
    simp only [scan,ih (Nat.le_of_succ_le bound),atSign same localAddress]

private theorem step_get (Q top s : ℕ) (g : Group) (old : Table) (live : s ≤ top) :
    (step Q top g old).pos s=best Q top g old true s ∧
      (step Q top g old).neg s=best Q top g old false s := by
  have inside : s<top+1 := by omega
  simp only [step,Array.getElem?_eq_getElem,Array.size_ofFn,inside,Array.getElem_ofFn,
    Option.getD_some,and_self]

theorem ordinaryHard_eq (same : a.SameOn b selected) {g : Group}
    (covers : Covers selected s g) (live : s ≤ terminalHigh) (positive : 0 < g.score) (Q : ℕ) :
    (step Q terminalHigh g a.hard).pos s=(step Q terminalHigh g b.hard).pos s ∧
      (step Q terminalHigh g a.hard).neg s=(step Q terminalHigh g b.hard).neg s := by
  have best_eq (up : Bool) : best Q terminalHigh g a.hard up s=best Q terminalHigh g b.hard up s := by
    unfold best
    split
    · exact atSign same (layer_zero covers live) up
    · rw [scan_eq same covers live Q up le_rfl positive]
  obtain ⟨ap,an⟩ := step_get Q terminalHigh s g a.hard live
  obtain ⟨bp,bn⟩ := step_get Q terminalHigh s g b.hard live
  rw [ap,an,bp,bn,best_eq true,best_eq false]
  exact ⟨rfl,rfl⟩

private theorem hardAfter_eq {top Q M : ℕ} {g : Group} {x y : Table}
    (ordinary : (step Q top g x).pos s=(step Q top g y).pos s ∧
      (step Q top g x).neg s=(step Q top g y).neg s)
    (zero : x.pos s=y.pos s)
    (firstLayer : s+g.score ≤ top → x.neg (s+g.score)=y.neg (s+g.score))
    (secondLayer : s+2*g.score ≤ top → x.pos (s+2*g.score)=y.pos (s+2*g.score)) :
    (hardAfter top Q M g x).pos s=(hardAfter top Q M g y).pos s ∧
      (hardAfter top Q M g x).neg s=(hardAfter top Q M g y).neg s := by
  have occupied :
      (if s+g.score ≤ top then min ((step Q top g x).pos s)
        (occupiedPrice Q M g (x.pos s) (x.neg (s+g.score))) else (step Q top g x).pos s) =
      (if s+g.score ≤ top then min ((step Q top g y).pos s)
        (occupiedPrice Q M g (y.pos s) (y.neg (s+g.score))) else (step Q top g y).pos s) := by
    split
    · rename_i available
      rw [ordinary.1,zero,firstLayer available]
    · exact ordinary.1
  constructor
  · simp only [hardAfter]
    split
    · rename_i available
      rw [occupied,zero,firstLayer (by omega),secondLayer available.2]
    · exact occupied
  · exact ordinary.2

theorem hard_eq (same : a.SameOn b selected) {g : Group}
    (covers : Covers selected s g) (live : s ≤ terminalHigh) (positive : 0 < g.score) (Q M : ℕ) :
    (terminalHardAfter Q M g a.hard).pos s=(terminalHardAfter Q M g b.hard).pos s ∧
      (terminalHardAfter Q M g a.hard).neg s=(terminalHardAfter Q M g b.hard).neg s := by
  have ordinary := ordinaryHard_eq same covers live positive Q
  have here := layer_zero covers live
  have zero := same.pos s here
  have firstLayer (legal : s+g.score ≤ terminalHigh) : a.hard.neg (s+g.score)=b.hard.neg (s+g.score) := by
    have one := layer covers (j:=1) (by omega : 1 ≤ max 2 g.size) (by simpa only [Nat.one_mul] using legal)
    simp only [Nat.one_mul] at one
    exact same.neg _ one
  have secondLayer (legal : s+2*g.score ≤ terminalHigh) : a.hard.pos (s+2*g.score)=b.hard.pos (s+2*g.score) := by
    have two := layer covers (le_max_left ..) legal
    exact same.pos _ two
  exact hardAfter_eq (M:=M) ordinary zero firstLayer secondLayer

private theorem read_eq (same : a.SameOn b selected) {x : ℕ}
    (inside : selected x) (initial : Bool) (level residual : ℕ) (up : Bool) :
    a.read initial level x residual up=b.read initial level x residual up := by
  have branches :
      channelOffers a.hard a.marks x (TerminalWords.lastChannel initial level x) residual up =
        channelOffers b.hard b.marks x (TerminalWords.lastChannel initial level x) residual up := by
    funext m
    simp only [channelOffers,translatedOffer,same.pos x inside,same.neg x inside,
      same.mark x inside]
  simp only [TerminalWords.read,signedWordAt,branches,translatedOffer,same.pos x inside,
    same.neg x inside,same.mark x inside]

private theorem layer_of_degree {g : Group} (covers : Covers selected s g) (live : s ≤ terminalHigh)
    (positive : 0 < g.score) {j : ℕ} (valid : j ≤ stageDegree g s) :
    selected (s+j*g.score) := by
  have small := valid.trans (min_le_right ..)
  have capped := small.trans (min_le_left ..)
  have inside := (Nat.le_div_iff_mul_le positive).mp (small.trans (min_le_right ..))
  exact layer covers (capped.trans (le_max_right ..)) (by omega)

private theorem correction_eq (same : a.SameOn b selected) {g : Group}
    (covers : Covers selected s g) (live : s ≤ terminalHigh) (positive : 0 < g.score)
    {m j : ℕ} {up : Bool} (available : truncationAvailable g s m j up) (Q : ℕ) :
    a.correction Q s m j g=b.correction Q s m j g := by
  unfold TerminalWords.correction
  split
  · rename_i more
    by_cases charged : channelResidual s m < ((j+1:ℕ):ℤ)*(g.score-944:ℕ)
    · have inside := layer_of_degree covers live positive (available.2.2 more charged)
      rw [same.pos _ inside]
    · rw [show max 0 (((j+1:ℕ):ℤ)*(g.score-944:ℕ)-channelResidual s m)=0 from max_eq_left (by omega)]
      simp
  · rfl

private theorem truncated_eq (same : a.SameOn b selected) {g : Group}
    (covers : Covers selected s g) (live : s ≤ terminalHigh) (positive : 0 < g.score)
    (base : Table) (initial : Bool) (Q previousWeight : ℕ) {m j : ℕ} {up : Bool}
    (available : truncationAvailable g s m j up) :
    a.truncated base initial up Q previousWeight s m j g (a.correction Q s m j g)=
      b.truncated base initial up Q previousWeight s m j g (b.correction Q s m j g) := by
  unfold TerminalWords.truncated
  rw [correction_eq same covers live positive available Q]
  congr 1
  apply Finset.sum_congr rfl
  intro i used
  have bound : i ≤ j := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using used
  have inside := layer_of_degree covers live positive (bound.trans available.1)
  have child :
      a.childAt base initial previousWeight (s+i*g.score) (m+i) (flip up i) =
        b.childAt base initial previousWeight (s+i*g.score) (m+i) (flip up i) := by
    simp only [TerminalWords.childAt,same.pos _ inside,same.neg _ inside,
      same.mark _ inside]
  by_cases zero : i=0
  · subst i
    simpa only [term,ite_eq_left rfl,ite_true] using child
  · simp only [term,ite_eq_right zero,child]

private theorem occupancy_eq (same : a.SameOn b selected) {g : Group}
    (covers : Covers selected s g) (live : s ≤ terminalHigh) (positive : 0 < g.score)
    (initial up : Bool) (Q level m M : ℕ) :
    occupancyOffers a initial up Q level s m M g=occupancyOffers b initial up Q level s m M g := by
  have here := layer_zero covers live
  have one (allowed : s+g.score ≤ terminalHigh) : selected (s+g.score) := by
    simpa only [Nat.one_mul] using layer covers (j:=1) (by omega : 1 ≤ max 2 g.size)
      (by simpa only [Nat.one_mul] using allowed)
  have earlier (allowed : 2 ≤ stageDegree g s) : s+g.score ≤ terminalHigh := by
    have cap := allowed.trans ((min_le_right ..).trans (min_le_right ..))
    have fits := (Nat.le_div_iff_mul_le positive).mp cap
    omega
  have firstOffer (x y : ℕ) :
      (if s+g.score ≤ terminalHigh then [a.occupied initial Q level s m x y M g] else []) =
      (if s+g.score ≤ terminalHigh then [b.occupied initial Q level s m x y M g] else []) := by
    split
    · rename_i allowed
      simp only [TerminalWords.occupied,same.mark s here,read_eq same (one allowed)]
    · rfl
  have secondOffer (x y : ℕ) :
      (if 2 ≤ stageDegree g s then [a.quadratic initial Q 2 level s m x y M g,
        a.quadratic initial Q 3 level s m x y M g] else []) =
      (if 2 ≤ stageDegree g s then [b.quadratic initial Q 2 level s m x y M g,
        b.quadratic initial Q 3 level s m x y M g] else []) := by
    split
    · rename_i allowed
      have two := layer_of_degree covers live positive allowed
      simp only [TerminalWords.quadratic,same.mark s here,
        read_eq same (one (earlier allowed)),read_eq same two]
    · rfl
  simp only [occupancyOffers,firstOffer,secondOffer]

theorem marked_eq (same : a.SameOn b selected) {g : Group}
    (covers : Covers selected s g) (live : s ≤ terminalHigh) (positive : 0 < g.score)
    (base : Table) (initial up : Bool) (Q level previousWeight M m : ℕ) :
    (a.advance base initial Q level previousWeight M g).marks m s up=
      (b.advance base initial Q level previousWeight M g).marks m s up := by
  have hard := hard_eq same covers live positive Q M
  have ordinary (channel : ℕ) :
      truncationOffers a base initial up Q previousWeight s channel g =
        truncationOffers b base initial up Q previousWeight s channel g := by
    unfold truncationOffers
    apply List.map_congr_left
    intro j used
    have valid : truncationAvailable g s channel j up := of_decide_eq_true (List.mem_filter.mp used).2
    exact truncated_eq same covers live positive base initial Q previousWeight valid
  have occupied (channel : ℕ) := occupancy_eq same covers live positive initial up Q level channel M
  have localEq (channel : ℕ) :
      localMark a base (terminalHardAfter Q M g a.hard) initial up Q level previousWeight s channel M g=
        localMark b base (terminalHardAfter Q M g b.hard) initial up Q level previousWeight s channel M g := by
    simp only [localMark,ordinary,occupied,fallbackAt,hard.1,hard.2]
  induction m with
  | zero => exact localEq 0
  | succ m earlier =>
    simp only [TerminalWords.advance,nextMark.eq_2] at earlier ⊢
    simp only [localEq,neighborAt,hard.1,hard.2,earlier]

end TerminalWords.SameOn

namespace TerminalWords.SameWindow

variable {a b : TerminalWords} {first stop s : ℕ}

theorem of_suffix (same : a.SameSuffix b first) : a.SameWindow b first stop :=
  ⟨fun s lo _ => same.pos s lo,fun s lo _ => same.neg s lo,fun s lo _ => same.mark s lo⟩

theorem toSameOn (same : a.SameWindow b first stop) :
    a.SameOn b (fun s => first ≤ s ∧ s < stop) :=
  ⟨fun s h => same.pos s h.1 h.2,fun s h => same.neg s h.1 h.2,fun s h => same.mark s h.1 h.2⟩

def Covers (first stop s : ℕ) (g : Group) : Prop :=
  first ≤ s ∧ ∀ j ≤ max 2 g.size, s+j*g.score ≤ terminalHigh → s+j*g.score < stop

theorem Covers.toSameOn {g : Group} (covers : Covers first stop s g) :
    SameOn.Covers (fun x => first ≤ x ∧ x < stop) s g :=
  fun j bound live => ⟨covers.1.trans (Nat.le_add_right ..),covers.2 j bound live⟩

theorem ordinaryHard_eq (same : a.SameWindow b first stop) {g : Group}
    (covers : Covers first stop s g) (live : s ≤ terminalHigh) (positive : 0 < g.score) (Q : ℕ) :
    (step Q terminalHigh g a.hard).pos s=(step Q terminalHigh g b.hard).pos s ∧
      (step Q terminalHigh g a.hard).neg s=(step Q terminalHigh g b.hard).neg s :=
  same.toSameOn.ordinaryHard_eq covers.toSameOn live positive Q

theorem marked_eq (same : a.SameWindow b first stop) {g : Group}
    (covers : Covers first stop s g) (live : s ≤ terminalHigh) (positive : 0 < g.score)
    (base : Table) (initial up : Bool) (Q level previousWeight M m : ℕ) :
    (a.advance base initial Q level previousWeight M g).marks m s up=
      (b.advance base initial Q level previousWeight M g).marks m s up :=
  same.toSameOn.marked_eq covers.toSameOn live positive base initial up Q level previousWeight M m

end TerminalWords.SameWindow

def TerminalWords.patchWindow (before stored : TerminalWords) (first stop : ℕ) : TerminalWords :=
  ⟨⟨fun s => if first ≤ s ∧ s < stop then stored.hard.pos s else before.hard.pos s,
     fun s => if first ≤ s ∧ s < stop then stored.hard.neg s else before.hard.neg s⟩,
    fun m s up => if first ≤ s ∧ s < stop then stored.marks m s up else before.marks m s up⟩

theorem TerminalWords.patchWindow_agrees (before stored : TerminalWords) (first stop : ℕ) :
    (before.patchWindow stored first stop).SameWindow stored first stop := by
  constructor
  · intro s lo hi
    simp only [TerminalWords.patchWindow,ite_eq_left (show first ≤ s ∧ s < stop from ⟨lo,hi⟩)]
  · intro s lo hi
    simp only [TerminalWords.patchWindow,ite_eq_left (show first ≤ s ∧ s < stop from ⟨lo,hi⟩)]
  · intro s lo hi m up
    simp only [TerminalWords.patchWindow,ite_eq_left (show first ≤ s ∧ s < stop from ⟨lo,hi⟩)]

theorem TerminalWords.patchWindow_sound {Q n A lower level first stop : ℕ} {initial : Bool}
    {base P : Finset ℕ} {w : ℕ → ℝ} {before stored : TerminalWords}
    (prior : before.Sound Q n A lower level initial base P w)
    (hard : ∀ {d s}, first ≤ s → s < stop → TerminalCell lower (base∪P) d s →
      HalfJoint.hardMass Q n A d (base∪P) ≤ stored.hard.pos s ∧
      -HalfJoint.hardMass Q n A d (base∪P) ≤ stored.hard.neg s)
    (marks : ∀ {d s m}, first ≤ s → s < stop → TerminalCell lower (base∪P) d s → m < 4 →
      initial=true ∨ (m+1)*level ≤ s → ∀ up,
      HalfJoint.signed Q n A d (HalfJoint.jointWeight n A base P w (channelResidual s m)) up ≤
        stored.marks m s up) :
    (before.patchWindow stored first stop).Sound Q n A lower level initial base P w := by
  constructor
  · intro d s cell
    by_cases inside : first ≤ s ∧ s < stop
    · simpa only [TerminalWords.patchWindow,ite_eq_left inside] using hard inside.1 inside.2 cell
    · simpa only [TerminalWords.patchWindow,ite_eq_right inside] using prior.hard cell
  · intro d s m cell small fits up
    by_cases inside : first ≤ s ∧ s < stop
    · simpa only [TerminalWords.patchWindow,ite_eq_left inside] using marks inside.1 inside.2 cell small fits up
    · simpa only [TerminalWords.patchWindow,ite_eq_right inside] using prior.marked cell small fits up

theorem TerminalWords.combine_adjacent {Q n A lower level first middle stop : ℕ} {initial : Bool}
    {base P : Finset ℕ} {w : ℕ → ℝ} {left right leftWords rightWords : TerminalWords}
    (leftSound : left.Sound Q n A lower level initial base P w)
    (rightSound : right.Sound Q n A lower level initial base P w)
    (leftMatches : left.SameWindow leftWords first middle)
    (rightMatches : right.SameWindow rightWords middle stop) :
    ∃ joined : TerminalWords,joined.Sound Q n A lower level initial base P w ∧
      joined.SameWindow (leftWords.patchWindow rightWords middle stop) first stop := by
  refine ⟨left.patchWindow rightWords middle stop,?_,?_⟩
  · apply TerminalWords.patchWindow_sound leftSound
    · intro d s lo hi cell
      rw [←rightMatches.pos s lo hi,←rightMatches.neg s lo hi]
      exact rightSound.hard cell
    · intro d s m lo hi cell small reached up
      rw [←rightMatches.mark s lo hi m up]
      exact rightSound.marked cell small reached up
  · constructor
    · intro s lo hi
      by_cases middleFits : middle ≤ s
      · simp only [TerminalWords.patchWindow,ite_eq_left (show middle ≤ s ∧ s < stop from ⟨middleFits,hi⟩)]
      · simp only [TerminalWords.patchWindow,ite_eq_right (show ¬(middle ≤ s ∧ s < stop) from fun both => middleFits both.1)]
        exact leftMatches.pos s lo (Nat.lt_of_not_ge middleFits)
    · intro s lo hi
      by_cases middleFits : middle ≤ s
      · simp only [TerminalWords.patchWindow,ite_eq_left (show middle ≤ s ∧ s < stop from ⟨middleFits,hi⟩)]
      · simp only [TerminalWords.patchWindow,ite_eq_right (show ¬(middle ≤ s ∧ s < stop) from fun both => middleFits both.1)]
        exact leftMatches.neg s lo (Nat.lt_of_not_ge middleFits)
    · intro s lo hi m up
      by_cases middleFits : middle ≤ s
      · simp only [TerminalWords.patchWindow,ite_eq_left (show middle ≤ s ∧ s < stop from ⟨middleFits,hi⟩)]
      · simp only [TerminalWords.patchWindow,ite_eq_right (show ¬(middle ≤ s ∧ s < stop) from fun both => middleFits both.1)]
        exact leftMatches.mark s lo (Nat.lt_of_not_ge middleFits) m up

#print axioms TerminalWords.SameWindow.ordinaryHard_eq
#print axioms TerminalWords.SameWindow.marked_eq
#print axioms TerminalWords.patchWindow_sound
#print axioms TerminalWords.combine_adjacent

end OppermannP2.HalfTerminalQuadratic
