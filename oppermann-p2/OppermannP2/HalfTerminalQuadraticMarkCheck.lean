import OppermannP2.HalfTerminalQuadraticLocalReplay

/-! Chunked comparison of concrete marked words against the local recurrence. -/

namespace OppermannP2.HalfTerminalQuadratic

open LegendreP2.FiniteSieve

/-- A checkpoint checks the two hard columns and both signs of four channels. -/
def MatchesAt (expected stored : TerminalWords) (s : ℕ) : Prop :=
  expected.hard.pos s=stored.hard.pos s ∧ expected.hard.neg s=stored.hard.neg s ∧
    ∀ j : Fin 4, expected.marks j s true=stored.marks j s true ∧
      expected.marks j s false=stored.marks j s false

instance (expected stored : TerminalWords) (s : ℕ) : Decidable (MatchesAt expected stored s) := by
  unfold MatchesAt
  infer_instance

def checkWindow (expected stored : TerminalWords) (start count : ℕ) : Bool :=
  (List.range count).all (fun j=>decide (MatchesAt expected stored (start+j)))

theorem matches_of_check {expected stored : TerminalWords} {start count s : ℕ}
    (checked : checkWindow expected stored start count=true) (lo : start ≤ s) (hi : s < start+count) :
    MatchesAt expected stored s := by
  unfold checkWindow at checked
  have member : s-start ∈ List.range count := List.mem_range.mpr (by omega)
  have exactWord := of_decide_eq_true (List.all_eq_true.mp checked _ member)
  rwa [Nat.add_sub_of_le lo] at exactWord

theorem TerminalWords.Sound.transfer {Q n A lower level : ℕ} {initial : Bool}
    {base P : Finset ℕ} {w : ℕ → ℝ} {expected stored : TerminalWords}
    (sound : expected.Sound Q n A lower level initial base P w)
    (words : ∀ s ≤ terminalHigh,MatchesAt expected stored s) :
    stored.Sound Q n A lower level initial base P w := by
  constructor
  · intro d s c
    obtain ⟨positive,negative,_⟩ := words s c.live
    simpa only [positive,negative] using sound.hard c
  · intro d s m c channel live up
    have both := (words s c.live).2.2 ⟨m,channel⟩
    have result := sound.marked c channel live up
    cases up
    · simpa only [both.2] using result
    · simpa only [both.1] using result

/-- Any number of independently checked address chunks suffice. The caller
may generate the stored words using an ordinary program. -/
theorem TerminalWords.Sound.transfer_chunks {Q n A lower level : ℕ} {initial : Bool}
    {base P : Finset ℕ} {w : ℕ → ℝ} {expected stored : TerminalWords}
    (sound : expected.Sound Q n A lower level initial base P w)
    (chunks : List (ℕ×ℕ))
    (covers : ∀ s ≤ terminalHigh,∃ c ∈ chunks,c.1 ≤ s ∧ s < c.1+c.2)
    (words : ∀ c ∈ chunks,checkWindow expected stored c.1 c.2=true) :
    stored.Sound Q n A lower level initial base P w := by
  apply sound.transfer
  intro s live
  obtain ⟨c,hc,low,high⟩ := covers s live
  exact matches_of_check (words c hc) low high

/-- The numeric replay may round upwards and omit channels that the stage
cannot read. This comparison needs only the entries used by `Sound`. -/
def CoversAt (expected stored : TerminalWords) (initial : Bool) (level s : ℕ) : Prop :=
  expected.hard.pos s ≤ stored.hard.pos s ∧ expected.hard.neg s ≤ stored.hard.neg s ∧
    ∀ j : Fin 4, initial=true ∨ (j.val+1)*level ≤ s →
      expected.marks j s true ≤ stored.marks j s true ∧
      expected.marks j s false ≤ stored.marks j s false

instance (expected stored : TerminalWords) (initial : Bool) (level s : ℕ) :
    Decidable (CoversAt expected stored initial level s) := by
  unfold CoversAt
  infer_instance

def checkLiveWindow (expected stored : TerminalWords) (initial : Bool) (level start count : ℕ) : Bool :=
  (List.range count).all (fun j=>decide (CoversAt expected stored initial level (start+j)))

theorem covers_of_live_check {expected stored : TerminalWords} {initial : Bool} {level start count s : ℕ}
    (checked : checkLiveWindow expected stored initial level start count=true)
    (lo : start ≤ s) (hi : s < start+count) : CoversAt expected stored initial level s := by
  unfold checkLiveWindow at checked
  have idx : s-start ∈ List.range count := List.mem_range.mpr (by omega)
  have exactWord := of_decide_eq_true (List.all_eq_true.mp checked _ idx)
  rwa [Nat.add_sub_of_le lo] at exactWord

theorem TerminalWords.Sound.transfer_live_chunks {Q n A lower level : ℕ} {initial : Bool}
    {base P : Finset ℕ} {w : ℕ → ℝ} {expected stored : TerminalWords}
    (sound : expected.Sound Q n A lower level initial base P w)
    (chunks : List (ℕ×ℕ))
    (covers : ∀ s ≤ terminalHigh,∃ c ∈ chunks,c.1 ≤ s ∧ s < c.1+c.2)
    (words : ∀ c ∈ chunks,checkLiveWindow expected stored initial level c.1 c.2=true) :
    stored.Sound Q n A lower level initial base P w := by
  have covered (s : ℕ) (valid : s ≤ terminalHigh) : CoversAt expected stored initial level s := by
    obtain ⟨c,hc,lo,hi⟩ := covers s valid
    exact covers_of_live_check (words c hc) lo hi
  constructor
  · intro d s cell
    obtain ⟨positive,negative,_⟩ := covered s cell.live
    obtain ⟨a,b⟩ := sound.hard cell
    exact ⟨a.trans (by exact_mod_cast positive),b.trans (by exact_mod_cast negative)⟩
  · intro d s m cell channel live up
    have actual := sound.marked cell channel live up
    obtain ⟨positive,negative⟩ := (covered s cell.live).2.2 ⟨m,channel⟩ live
    cases up
    · exact actual.trans (by exact_mod_cast negative)
    · exact actual.trans (by exact_mod_cast positive)

def addressChunks : List (ℕ×ℕ) := (List.range 133).map (fun i=>(256*i,256))

theorem addressChunks_cover {s : ℕ} (live : s ≤ terminalHigh) :
    ∃ c ∈ addressChunks,c.1 ≤ s ∧ s < c.1+c.2 := by
  have right : s < 34048 := by unfold terminalHigh at live; omega
  let i := s/256
  refine ⟨(256*i,256),List.mem_map.mpr ⟨i,List.mem_range.mpr (by unfold i; omega),rfl⟩,?_⟩
  unfold i
  omega

theorem TerminalWords.Sound.transfer_blocks {Q n A lower level : ℕ} {initial : Bool}
    {base P : Finset ℕ} {w : ℕ → ℝ} {expected stored : TerminalWords}
    (sound : expected.Sound Q n A lower level initial base P w)
    (words : ∀ i : Fin 133,checkLiveWindow expected stored initial level (256*i.val) 256=true) :
    stored.Sound Q n A lower level initial base P w := by
  apply sound.transfer_live_chunks addressChunks (fun _=>addressChunks_cover)
  intro c hc
  obtain ⟨i,inside,rfl⟩ := List.mem_map.mp hc
  exact words ⟨i,List.mem_range.mp inside⟩

#print axioms matches_of_check
#print axioms covers_of_live_check
#print axioms TerminalWords.Sound.transfer_chunks
#print axioms TerminalWords.Sound.transfer_live_chunks
#print axioms TerminalWords.Sound.transfer_blocks

end OppermannP2.HalfTerminalQuadratic
