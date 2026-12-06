import OppermannP2.HalfTerminalSharedRunCover
import OppermannP2.HalfTerminalSharedFallbackAccept

/-! Certify a whole run of inclusion offers. The end conditions are shared
by translated reads and by runs whose last read uses the ordinary sieve. -/

namespace OppermannP2.HalfTerminalQuadratic.Shared.RunSegment

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Terminal.Machine (coords coords_get)
open private correctionGap from OppermannP2.HalfTerminalSharedRoundingBudget

structure Segment where
  lane : ℕ
  up : Bool
  first : ℕ
  count : ℕ
  picks : List ℕ
  coarse : Bool

def Segment.span (r : Segment) : RunCover.Span := ⟨r.lane,r.up,r.first,r.count⟩
def Segment.depth (r : Segment) : ℕ := r.picks.length + if r.coarse then 1 else 0
def Segment.pick (r : Segment) (k : ℕ) : ℕ := (r.picks[k-1]?).getD 0

structure Input where
  prior : Group
  current : Group
  old : Packed.Frame
  base : Packed.Frame
  next : Packed.Frame
  oldDemand : ℕ → Bool → ℕ
  nextDemand : ℕ → Bool → ℕ

def Input.cap (x : Input) : ℕ := x.prior.score-960

def Input.oldWords (x : Input) : TerminalWords :=
  completeMarks 480 x.prior x.base.hard x.old.words (fun m s up => (x.oldDemand m up).testBit s)

def Input.nextWords (x : Input) : TerminalWords :=
  completeMarks 480 x.current x.base.hard x.next.words (fun m s up => (x.nextDemand m up).testBit s)

private def affordable (x : Input) (r : Segment) (k : ℕ) : Bool :=
  (r.pick k < liveCount x.prior.score (r.first+k*x.current.score)) &&
  RunCover.present (x.oldDemand (r.pick k) (flip r.up k)) (r.first+k*x.current.score) r.count

noncomputable def check (x : Input) (r : Segment) : Bool :=
  decide (r.count≤34176) &&
  decide (r.depth≤depth x.current (r.first+r.count-1)) &&
  (r.up==decide (Even r.depth)) &&
  (correctionGap 480 (r.first+r.count-1) r.lane r.depth x.current==0) &&
  (List.range' 1 r.picks.length).all (affordable x r) &&
  RunCover.present (x.oldDemand r.lane r.up) r.first r.count &&
  RunCover.present (x.nextDemand r.lane r.up) r.first r.count &&
  (if r.coarse then
    FallbackAccept.check r.count r.first 480 Grid.Q x.cap r.lane r.depth coords
      x.old x.base x.next r.up x.current r.pick
  else ShiftRuns.check r.count r.first 480 Grid.Q r.lane r.depth x.old x.next r.up x.current r.pick)

theorem check_at {x : Input} {r : Segment} {i : ℕ} (score : 2*480≤x.current.score)
    (live : i<r.count) (passed : check x r=true) :
    (MarkOffer.inclusion r.depth).checked 480 Grid.Q x.prior.score x.cap 37 (r.first+i) r.lane
      x.oldWords x.nextWords x.base.hard false r.up x.current := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at passed
  rcases passed with ⟨⟨⟨⟨⟨⟨⟨coordinateBound, last⟩, direction⟩, gap⟩, budget⟩, carry⟩, target⟩, checked⟩
  have term (k : ℕ) (pos : 0<k) (needed : k≤r.picks.length) := by
    have mem : k ∈ List.range' 1 r.picks.length := by
      rw [List.mem_range']
      refine ⟨k-1, by omega, ?_⟩
      simp only [Nat.one_mul]
      omega
    have found := List.all_eq_true.mp budget k mem
    simpa only [affordable,Bool.and_eq_true,decide_eq_true_eq] using found
  obtain ⟨degree, legal, noCorrection, canRead⟩ :=
    ShiftRuns.range_conditions live last direction gap (fun k pos used => (term k pos used).1)
  have available (k : ℕ) (pos : 0<k) (used : k≤r.picks.length) :
      (x.oldDemand (r.pick k) (flip r.up k)).testBit (r.first+i+k*x.current.score)=true := by
    rw [show r.first+i+k*x.current.score=r.first+k*x.current.score+i by omega]
    exact RunCover.present_at live (term k pos used).2
  have fromOld := RunCover.present_at live carry
  have intoNext := RunCover.present_at live target
  cases option : r.coarse
  · have allRead : r.depth=r.picks.length := by simp [Segment.depth,option]
    rw [ite_eq_right (by simp [option])] at checked
    exact ShiftRuns.check_completed_at (by decide) (by decide) score live degree legal noCorrection
      (fun k pos used => canRead k pos (by omega))
      fromOld (fun k pos used => available k pos (by omega)) intoNext checked
  · have priorRead : r.depth=r.picks.length+1 := by simp [Segment.depth,option]
    rw [ite_eq_left (by simp [option])] at checked
    exact FallbackAccept.check_completed_at (by decide) (by decide) (by omega) score live
      (coords_get (live.trans_le coordinateBound)) degree legal noCorrection
      (fun k pos used => canRead k pos (by omega))
      fromOld (fun k pos used => available k pos (by omega)) intoNext checked

theorem witnesses {x : Input} {runs : List Segment} (score : 2*480≤x.current.score)
    (checks : runs.all (check x)=true) {r : RunCover.Span} {m s : ℕ} {up : Bool}
    (mem : r∈runs.map Segment.span) (hit : r.Inside m s up) :
    ∃ offer : MarkOffer, offer.checked 480 Grid.Q x.prior.score x.cap 37 s m
      x.oldWords x.nextWords x.base.hard false up x.current := by
  obtain ⟨segment, used, rfl⟩ := List.mem_map.mp mem
  rcases hit with ⟨rfl,rfl,start,stop⟩
  let i := s-segment.first
  have atAddress : segment.first+i=s := by
    change segment.first ≤ s at start
    dsimp [i]
    omega
  have inside : i<segment.count := by
    change s < segment.first + segment.count at stop
    dsimp [i]
    omega
  refine ⟨.inclusion segment.depth, ?_⟩
  rw [←atAddress]
  exact check_at score inside (List.all_eq_true.mp checks segment used)

theorem complete {x : Input} {runs : List Segment} {short : ℕ → Bool → ℕ}
    (score : 2*480≤x.current.score) (checked : runs.all (check x)=true)
    (coverage : RunCover.check x.nextDemand short (runs.map Segment.span)=true)
    (remainder : ∀ {m s up}, m<3 → (short m up).testBit s=true →
      ∃ offer : MarkOffer, offer.checked 480 Grid.Q x.prior.score x.cap 37 s m
        x.oldWords x.nextWords x.base.hard false up x.current)
    {m s : ℕ} {up : Bool} (small : m<3) :
    ∃ offer : MarkOffer, offer.checked 480 Grid.Q x.prior.score x.cap 37 s m
      x.oldWords x.nextWords x.base.hard false up x.current :=
  RunCover.witnesses coverage (witnesses score checked) remainder small

abbrev Points := ℕ → Bool → List (ℕ × ℕ)

def pointMask : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (address,_)::rest => 2^address ||| pointMask rest

theorem pointMask_at (entries : List (ℕ × ℕ)) (s : ℕ) :
    (pointMask entries).testBit s=true ↔ ∃ route, (s,route)∈entries := by
  induction entries with
  | nil => simp [pointMask]
  | cons row rest ih =>
    obtain ⟨s',route'⟩ := row
    simp only [pointMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    constructor
    · rintro (rfl | ⟨route,inside⟩)
      · exact ⟨route',Or.inl rfl⟩
      · exact ⟨route,Or.inr inside⟩
    · rintro ⟨route,head | tail⟩
      · exact Or.inl (congrArg Prod.fst head).symm
      · exact Or.inr ⟨route,tail⟩

def checkPointOffers (entries : Points) (base : Table) (old next : TerminalWords) (demand : ℕ → Bool → ℕ)
    (initial : Bool) (level cap : ℕ) (g : Group) : Bool :=
  (List.range 3).all fun m =>
    let checked (up : Bool) := (entries m up).all fun (s,route) =>
      (demand m up).testBit s && checkRoundedPick 480 Grid.Q level cap 37 s m old next base initial up g route
    checked true && checked false

theorem point_offer {entries : Points} {base : Table} {old next : TerminalWords}
    {demand : ℕ → Bool → ℕ} {initial : Bool} {level cap : ℕ} {g : Group}
    (checks : checkPointOffers entries base old next demand initial level cap g=true)
    {m s : ℕ} {up : Bool} (small : m<3) (used : (pointMask (entries m up)).testBit s=true) :
    ∃ offer : MarkOffer, offer.checked 480 Grid.Q level cap 37 s m old next base initial up g := by
  obtain ⟨route,listed⟩ := (pointMask_at _ _).mp used
  have byLane := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks m (List.mem_range.mpr small))
  cases up
  · exact checkRoundedPick_sound (by decide) (by decide)
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp byLane.2 _ listed)).2
  · exact checkRoundedPick_sound (by decide) (by decide)
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp byLane.1 _ listed)).2

def checkPoints (x : Input) (entries : Points) : Bool :=
  checkPointOffers entries x.base.hard x.oldWords x.nextWords x.nextDemand false x.prior.score x.cap x.current

theorem point_witness {x : Input} {entries : Points} (checks : checkPoints x entries=true)
    {m s : ℕ} {up : Bool} (small : m<3) (used : (pointMask (entries m up)).testBit s=true) :
    ∃ offer : MarkOffer, offer.checked 480 Grid.Q x.prior.score x.cap 37 s m
      x.oldWords x.nextWords x.base.hard false up x.current :=
  point_offer checks small used

structure Recipe where
  runs : List Segment
  points : Points

noncomputable def Recipe.check (recipe : Recipe) (input : Input) : Bool :=
  recipe.runs.all (RunSegment.check input) &&
  checkPoints input recipe.points &&
  RunCover.check input.nextDemand (fun m up => pointMask (recipe.points m up))
    (recipe.runs.map Segment.span)

theorem Recipe.sound {recipe : Recipe} {input : Input} (score : 2*480 ≤ input.current.score)
    (verified : recipe.check input=true) {m s : ℕ} {up : Bool} (small : m<3) :
    ∃ offer : MarkOffer, offer.checked 480 Grid.Q input.prior.score input.cap 37 s m
      input.oldWords input.nextWords input.base.hard false up input.current := by
  obtain ⟨⟨batch,points⟩,cover⟩ := by simpa only [Recipe.check,Bool.and_eq_true] using verified
  exact complete score batch cover (point_witness points) small

#print axioms check_at
#print axioms witnesses
#print axioms complete
#print axioms point_witness
#print axioms Recipe.sound

end OppermannP2.HalfTerminalQuadratic.Shared.RunSegment
