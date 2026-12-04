import OppermannP2.HalfTerminalQuadraticLattice
import OppermannP2.HalfTerminalQuadraticEvenPilot

/-! Local checkpoint comparisons that reuse already checked columns and channels. -/

namespace OppermannP2.HalfTerminalQuadratic

open LegendreP2 LegendreP2.FiniteSieve

def storedMarkOffer (old stored : TerminalWords) (base : Table) (initial up : Bool)
    (Q level previousWeight M : ℕ) (g : Group) (s m : ℕ) : ℤ :=
  let current := localMark old base stored.hard initial up Q level previousWeight s m M g
  match m with
  | 0 => current
  | i+1 => min current (neighborAt stored.hard s (stored.marks i s up) up)

private theorem foldMin_le_start (words : List ℤ) (start : ℤ) : words.foldl min start ≤ start := by
  induction words generalizing start with
  | nil => exact le_rfl
  | cons word tail ih => exact (ih (min start word)).trans (min_le_left _ _)

private theorem foldMin_le_member (words : List ℤ) (start found : ℤ) (member : found ∈ words) :
    words.foldl min start ≤ found := by
  induction words generalizing start with
  | nil => simp at member
  | cons word tail ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact (foldMin_le_start tail (min start found)).trans (min_le_right _ _)
    · exact ih (min start word) later

/-- Finding one admissible offer suffices. Trying the neighboring channel first
avoids evaluating the more expensive truncations when that channel already works. -/
def markOfferFits (old stored : TerminalWords) (base : Table) (initial up : Bool)
    (Q level previousWeight M : ℕ) (g : Group) (s m : ℕ) : Bool :=
  let target := stored.marks m s up
  let neighbor := match m with
    | 0 => false
    | i+1 => decide (neighborAt stored.hard s (stored.marks i s up) up ≤ target)
  neighbor || decide (fallbackAt base stored.hard s m (g.score-944) up ≤ target) ||
    ((truncationOffers old base initial up Q previousWeight s m g) ++
      occupancyOffers old initial up Q level s m M g).any (fun word=>decide (word ≤ target))

theorem markOfferFits_sound {old stored : TerminalWords} {base : Table} {initial up : Bool}
    {Q level previousWeight M : ℕ} {g : Group} {s m : ℕ}
    (accepted : markOfferFits old stored base initial up Q level previousWeight M g s m=true) :
    storedMarkOffer old stored base initial up Q level previousWeight M g s m ≤ stored.marks m s up := by
  simp only [markOfferFits,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at accepted
  have ofLocal (bound : localMark old base stored.hard initial up Q level previousWeight s m M g ≤
      stored.marks m s up) :
      storedMarkOffer old stored base initial up Q level previousWeight M g s m ≤ stored.marks m s up := by
    cases m with
    | zero => exact bound
    | succ i => exact (min_le_left _ _).trans bound
  rcases accepted with (nearby | fallback) | ⟨found,member,cost⟩
  · cases m with
    | zero => contradiction
    | succ i =>
      exact (min_le_right _ _).trans (of_decide_eq_true nearby)
  · exact ofLocal ((foldMin_le_start _ _).trans fallback)
  · exact ofLocal ((foldMin_le_member _ _ _ member).trans cost)

inductive MarkOfferChoice
  | neighbor
  | fallback
  | truncation (order : ℕ)
  | occupied
  | quadratic (root : ℕ)

/-- Check an offered witness directly. Its legality and directed price
matter even when the proposed source is chosen by an external generator. -/
def chosenMarkOffer (old stored : TerminalWords) (base : Table) (initial up : Bool)
    (Q level previousWeight M : ℕ) (g : Group) (s m : ℕ) (choice : MarkOfferChoice) : Bool :=
  let target := stored.marks m s up
  let b := g.score-944
  let a := (channelResidual s m).toNat
  match choice with
  | .neighbor =>
    match m with
    | 0 => false
    | i+1 => decide (neighborAt stored.hard s (stored.marks i s up) up ≤ target)
  | .fallback => decide (fallbackAt base stored.hard s m b up ≤ target)
  | .truncation j =>
    decide (truncationAvailable g s m j up) &&
      decide (old.truncated base initial up Q previousWeight s m j g (old.correction Q s m j g) ≤ target)
  | .occupied =>
    decide (up=true ∧ (b:ℤ) ≤ channelResidual s m ∧ s+g.score ≤ terminalHigh) &&
      decide (old.occupied initial Q level s m a b M g ≤ target)
  | .quadratic root =>
    decide (up=true ∧ (b:ℤ) ≤ channelResidual s m ∧ 2 ≤ stageDegree g s ∧ (root=2 ∨ root=3)) &&
      decide (old.quadratic initial Q root level s m a b M g ≤ target)

theorem chosenMarkOffer_sound {old stored : TerminalWords} {base : Table} {initial up : Bool}
    {Q level previousWeight M : ℕ} {g : Group} {s m : ℕ} {choice : MarkOfferChoice}
    (accepted : chosenMarkOffer old stored base initial up Q level previousWeight M g s m choice=true) :
    storedMarkOffer old stored base initial up Q level previousWeight M g s m ≤ stored.marks m s up := by
  have localEnough (bound : localMark old base stored.hard initial up Q level previousWeight s m M g ≤
      stored.marks m s up) : storedMarkOffer old stored base initial up Q level previousWeight M g s m ≤
        stored.marks m s up := by
    cases m with
    | zero => exact bound
    | succ i => exact (min_le_left _ _).trans bound
  have fromList {word : ℤ}
      (listed : word ∈ truncationOffers old base initial up Q previousWeight s m g ++
        occupancyOffers old initial up Q level s m M g)
      (priced : word ≤ stored.marks m s up) :
      storedMarkOffer old stored base initial up Q level previousWeight M g s m ≤ stored.marks m s up :=
    localEnough ((foldMin_le_member _ _ _ listed).trans priced)
  cases choice with
  | neighbor =>
    cases m with
    | zero => simp [chosenMarkOffer] at accepted
    | succ i =>
      exact (min_le_right _ _).trans (of_decide_eq_true accepted)
  | fallback =>
    exact localEnough ((foldMin_le_start _ _).trans (of_decide_eq_true accepted))
  | truncation j =>
    simp only [chosenMarkOffer,Bool.and_eq_true,decide_eq_true_eq] at accepted
    refine fromList (List.mem_append_left _ ?_) accepted.2
    exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr (by
      have allowed := accepted.1.1
      omega),decide_eq_true accepted.1⟩,rfl⟩
  | occupied =>
    simp only [chosenMarkOffer,Bool.and_eq_true,decide_eq_true_eq] at accepted
    obtain ⟨⟨sign,space,live⟩,cost⟩ := accepted
    refine fromList (List.mem_append_right _ ?_) cost
    rw [occupancyOffers,ite_eq_left ⟨sign,space⟩,ite_eq_left live]
    exact List.mem_append_left _ (by simp)
  | quadratic root =>
    simp only [chosenMarkOffer,Bool.and_eq_true,decide_eq_true_eq] at accepted
    obtain ⟨⟨sign,space,live,rfl | rfl⟩,cost⟩ := accepted
    all_goals
      refine fromList (List.mem_append_right _ ?_) cost
      rw [occupancyOffers,ite_eq_left ⟨sign,space⟩,ite_eq_left live]
      exact List.mem_append_right _ (by simp)

def markOfferFromCode : ℕ → Option MarkOfferChoice
  | 0 => some .neighbor
  | 1 => some .fallback
  | 8 => some .occupied
  | 9 => some (.quadratic 2)
  | 10 => some (.quadratic 3)
  | code => if code < 8 then some (.truncation (code-2)) else none

private def checkMarkOfferCode (old stored : TerminalWords) (base : Table) (initial up : Bool)
    (Q level previousWeight M : ℕ) (g : Group) (s m word : ℕ) : Bool :=
  let code := (word >>> (4*(2*m+(if up then 0 else 1)))) % 16
  match markOfferFromCode code with
  | none => false
  | some choice => chosenMarkOffer old stored base initial up Q level previousWeight M g s m choice

private theorem checkMarkOfferCode_sound {old stored : TerminalWords} {base : Table} {initial up : Bool}
    {Q level previousWeight M : ℕ} {g : Group} {s m word : ℕ}
    (accepted : checkMarkOfferCode old stored base initial up Q level previousWeight M g s m word=true) :
    storedMarkOffer old stored base initial up Q level previousWeight M g s m ≤ stored.marks m s up := by
  unfold checkMarkOfferCode at accepted
  dsimp only at accepted
  split at accepted
  · contradiction
  · exact chosenMarkOffer_sound accepted

def CheckStepAt (old stored : TerminalWords) (base : Table) (initial : Bool)
    (Q level previousWeight M : ℕ) (g : Group) (s : ℕ) : Prop :=
  let bounds := hardAt Q M g old.hard s
  bounds.1=stored.hard.pos s ∧ bounds.2=stored.hard.neg s ∧
    ∀ j : Fin 4, (j.val+1)*g.score ≤ s →
      storedMarkOffer old stored base initial true Q level previousWeight M g s j ≤ stored.marks j s true ∧
      storedMarkOffer old stored base initial false Q level previousWeight M g s j ≤ stored.marks j s false

instance (old stored : TerminalWords) (base : Table) (initial : Bool)
    (Q level previousWeight M : ℕ) (g : Group) (s : ℕ) :
    Decidable (CheckStepAt old stored base initial Q level previousWeight M g s) := by
  unfold CheckStepAt
  infer_instance

theorem covers_of_checked_step {old stored : TerminalWords} {base : Table} {initial : Bool}
    {Q level previousWeight M : ℕ} {g : Group} {s : ℕ}
    (words : CheckStepAt old stored base initial Q level previousWeight M g s) :
    CoversAt (old.advanceLocal base initial Q level previousWeight M g) stored false g.score s := by
  obtain ⟨positive,negative,marks⟩ := words
  let bounds := hardAt Q M g old.hard s
  let rowHard : Table := ⟨fun _=>bounds.1,fun _=>bounds.2⟩
  let offer (i t : ℕ) (up : Bool) : ℤ := localMark old base rowHard initial up Q level previousWeight t i M g
  have localEq (i : ℕ) (up : Bool) : offer i s up =
      localMark old base stored.hard initial up Q level previousWeight s i M g := by
    simp only [offer,localMark,fallbackAt,rowHard,bounds,positive,negative]
  have neighborEq (a : ℤ) (up : Bool) :
      neighborAt rowHard s a up = neighborAt stored.hard s a up := by
    simp only [neighborAt,rowHard,bounds,positive,negative]
  have savedBound (up : Bool) (i : ℕ) (channel : i<4) (live : (i+1)*g.score ≤ s) :
      storedMarkOffer old stored base initial up Q level previousWeight M g s i ≤ stored.marks i s up := by
    cases up
    · exact (marks ⟨i,channel⟩ live).2
    · exact (marks ⟨i,channel⟩ live).1
  have marked (up : Bool) (i : ℕ) (channel : i<4) (live : (i+1)*g.score ≤ s) :
      nextMark offer rowHard i s up ≤ stored.marks i s up := by
    induction i with
    | zero =>
      simpa only [nextMark.eq_1,localEq,storedMarkOffer] using savedBound up 0 channel live
    | succ i previous =>
      have wasLive := (Nat.mul_le_mul_right g.score (Nat.le_succ (i+1))).trans live
      have earlier := previous (by omega) wasLive
      calc
        _ ≤ storedMarkOffer old stored base initial up Q level previousWeight M g s (i+1) := by
          rw [nextMark.eq_2,localEq,neighborEq]
          apply min_le_min le_rfl
          unfold neighborAt
          exact add_le_add_left earlier _
        _ ≤ _ := savedBound up (i+1) channel live
  refine ⟨le_of_eq positive,le_of_eq negative,?_⟩
  intro i available
  have live := available.resolve_left (by decide : ¬false=true)
  exact ⟨marked true i i.isLt live,marked false i i.isLt live⟩

def checkStepWindow (old stored : TerminalWords) (base : Table) (initial : Bool)
    (Q level previousWeight M : ℕ) (g : Group) (stepSize start count : ℕ) : Bool :=
  (List.range count).all
    (fun j=>decide (CheckStepAt old stored base initial Q level previousWeight M g (stepSize*(start+j))))

theorem stride_of_step_check {old stored : TerminalWords} {base : Table} {initial : Bool}
    {Q level previousWeight M : ℕ} {g : Group} {stepSize start count : ℕ}
    (checked : checkStepWindow old stored base initial Q level previousWeight M g stepSize start count=true) :
    checkStrideWindow (old.advanceLocal base initial Q level previousWeight M g) stored false g.score
      stepSize start count=true := by
  unfold checkStepWindow at checked
  unfold checkStrideWindow
  apply List.all_eq_true.mpr
  intro j member
  exact decide_eq_true (covers_of_checked_step (of_decide_eq_true (List.all_eq_true.mp checked _ member)))

def checkFastStepAt (old stored : TerminalWords) (base : Table) (initial : Bool)
    (Q level previousWeight M : ℕ) (g : Group) (s : ℕ) : Bool :=
  decide (hardAt Q M g old.hard s=(stored.hard.pos s,stored.hard.neg s)) &&
    (List.range 4).all fun m=>
      if (m+1)*g.score ≤ s then
        markOfferFits old stored base initial true Q level previousWeight M g s m &&
        markOfferFits old stored base initial false Q level previousWeight M g s m
      else true

private theorem checkFastStepAt_sound {old stored : TerminalWords} {base : Table} {initial : Bool}
    {Q level previousWeight M : ℕ} {g : Group} {s : ℕ}
    (checked : checkFastStepAt old stored base initial Q level previousWeight M g s=true) :
    CheckStepAt old stored base initial Q level previousWeight M g s := by
  simp only [checkFastStepAt,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at checked
  refine ⟨congrArg Prod.fst checked.1,congrArg Prod.snd checked.1,?_⟩
  intro j live
  have marks := checked.2 j (List.mem_range.mpr j.isLt)
  rw [ite_eq_left live,Bool.and_eq_true] at marks
  exact ⟨markOfferFits_sound marks.1,markOfferFits_sound marks.2⟩

def checkFastStepWindow (old stored : TerminalWords) (base : Table) (initial : Bool)
    (Q level previousWeight M : ℕ) (g : Group) (stepSize start count : ℕ) : Bool :=
  (List.range count).all
    (fun j=>checkFastStepAt old stored base initial Q level previousWeight M g (stepSize*(start+j)))

theorem stride_of_fast_step_check {old stored : TerminalWords} {base : Table} {initial : Bool}
    {Q level previousWeight M : ℕ} {g : Group} {stepSize start count : ℕ}
    (checked : checkFastStepWindow old stored base initial Q level previousWeight M g stepSize start count=true) :
    checkStrideWindow (old.advanceLocal base initial Q level previousWeight M g) stored false g.score
      stepSize start count=true := by
  apply stride_of_step_check
  apply List.all_eq_true.mpr
  intro j member
  exact decide_eq_true (checkFastStepAt_sound (List.all_eq_true.mp checked _ member))

/-- One four-bit candidate code for each sign of each marked channel. -/
def checkChosenStepAt (old stored : TerminalWords) (base : Table) (initial : Bool)
    (Q level previousWeight M : ℕ) (g : Group) (s word : ℕ) : Bool :=
  decide (hardAt Q M g old.hard s=(stored.hard.pos s,stored.hard.neg s)) &&
    (List.range 4).all fun m=>
      if (m+1)*g.score ≤ s then
        checkMarkOfferCode old stored base initial true Q level previousWeight M g s m word &&
        checkMarkOfferCode old stored base initial false Q level previousWeight M g s m word
      else true

private theorem checkChosenStepAt_sound {old stored : TerminalWords} {base : Table} {initial : Bool}
    {Q level previousWeight M : ℕ} {g : Group} {s word : ℕ}
    (checked : checkChosenStepAt old stored base initial Q level previousWeight M g s word=true) :
    CheckStepAt old stored base initial Q level previousWeight M g s := by
  simp only [checkChosenStepAt,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at checked
  refine ⟨congrArg Prod.fst checked.1,congrArg Prod.snd checked.1,?_⟩
  intro j live
  have marks := checked.2 j (List.mem_range.mpr j.isLt)
  rw [ite_eq_left live,Bool.and_eq_true] at marks
  exact ⟨checkMarkOfferCode_sound marks.1,checkMarkOfferCode_sound marks.2⟩

/-- Check the supplied address sequence once, allowing a nonzero residue for a strided column. -/
def checkChosenAddressWindow (old stored : TerminalWords) (base : Table) (initial : Bool)
    (Q level previousWeight M : ℕ) (g : Group) (address choices : ℕ → ℕ) (count : ℕ) : Bool :=
  (List.range count).all fun j => checkChosenStepAt old stored base initial Q level previousWeight M g
    (address j) (choices j)

theorem covers_of_chosen_addresses {old stored : TerminalWords} {base : Table} {initial : Bool}
    {Q level previousWeight M : ℕ} {g : Group} {address choices : ℕ → ℕ} {count j : ℕ}
    (checked : checkChosenAddressWindow old stored base initial Q level previousWeight M g address choices count=true)
    (inside : j<count) :
    CoversAt (old.advanceLocal base initial Q level previousWeight M g) stored false g.score (address j) :=
  covers_of_checked_step (checkChosenStepAt_sound (List.all_eq_true.mp checked j (List.mem_range.mpr inside)))

theorem checkChosenAddressWindow_from_chunks {old stored : TerminalWords} {base : Table} {initial : Bool}
    {Q level previousWeight M : ℕ} {g : Group} {address choices : ℕ→ℕ} {count chunk blocks : ℕ}
    (positive : 0<chunk) (length : count=chunk*blocks)
    (checks : ∀ part : Fin blocks, checkChosenAddressWindow old stored base initial Q level previousWeight M g
      (fun j => address (chunk*part.val+j)) (fun j => choices (chunk*part.val+j)) chunk=true) :
    checkChosenAddressWindow old stored base initial Q level previousWeight M g address choices count=true := by
  unfold checkChosenAddressWindow
  apply List.all_eq_true.mpr
  intro j within
  have live := List.mem_range.mp within
  have part : j/chunk < blocks := (Nat.div_lt_iff_lt_mul positive).mpr (by rwa [Nat.mul_comm,←length])
  have checked := checks ⟨j/chunk,part⟩
  unfold checkChosenAddressWindow at checked
  have bound := List.all_eq_true.mp checked (j%chunk) (List.mem_range.mpr (Nat.mod_lt _ positive))
  simpa only [Nat.div_add_mod] using bound

/-- Read proposed codes by the index in the window, independently of the address stride. -/
def checkChosenStepWindow (old stored : TerminalWords) (base : Table) (initial : Bool)
    (Q level previousWeight M : ℕ) (g : Group) (stepSize start count : ℕ) (choices : ℕ → ℕ) : Bool :=
  (List.range count).all fun j => checkChosenStepAt old stored base initial Q level previousWeight M g
    (stepSize*(start+j)) (choices j)

theorem stride_of_chosen_step_check {old stored : TerminalWords} {base : Table} {initial : Bool}
    {Q level previousWeight M : ℕ} {g : Group} {stepSize start count : ℕ} {choices : ℕ → ℕ}
    (checked : checkChosenStepWindow old stored base initial Q level previousWeight M g stepSize start count choices=true) :
    checkStrideWindow (old.advanceLocal base initial Q level previousWeight M g) stored false g.score
      stepSize start count=true := by
  apply stride_of_step_check
  apply List.all_eq_true.mpr
  intro j member
  exact decide_eq_true (checkChosenStepAt_sound (List.all_eq_true.mp checked _ member))

theorem EvenPilot.first_stride_of_fast_check {stored : TerminalWords} {start count : ℕ}
    (checked : checkFastStepWindow (TerminalWords.seed HardReplay.cachedPages.table) stored
      HardReplay.cachedPages.table true Grid.Q 0 0 9 EvenPilot.firstGroup 2 start count=true) :
    checkStrideWindow EvenPilot.firstExpected stored false 1602 2 start count=true :=
  stride_of_fast_step_check (old:=TerminalWords.seed HardReplay.cachedPages.table)
    (base:=HardReplay.cachedPages.table) (initial:=true) (Q:=Grid.Q) (level:=0)
    (previousWeight:=0) (M:=9) (g:=EvenPilot.firstGroup) (stepSize:=2) checked

theorem checkStride_append_at {expected stored : TerminalWords} {initial : Bool}
    {level stepSize start next first second count : ℕ}
    (total : count=first+second) (offset : next=start+first)
    (left : checkStrideWindow expected stored initial level stepSize start first=true)
    (right : checkStrideWindow expected stored initial level stepSize next second=true) :
    checkStrideWindow expected stored initial level stepSize start count=true := by
  subst count next
  exact checkStride_append left right

#print axioms covers_of_checked_step
#print axioms chosenMarkOffer_sound
#print axioms stride_of_step_check
#print axioms stride_of_fast_step_check
#print axioms stride_of_chosen_step_check
#print axioms covers_of_chosen_addresses
#print axioms checkChosenAddressWindow_from_chunks
#print axioms EvenPilot.first_stride_of_fast_check

end OppermannP2.HalfTerminalQuadratic
