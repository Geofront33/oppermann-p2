import OppermannP2.HalfTerminalQuadraticRebate800WideHead
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedHardScan
import OppermannP2.HalfTerminalQuadraticRebate800PackedHead

/-! A physical scan receipt can serve every row in the finite bridge. The
head and tail checks are properties of the recorded words, independent of
the height interval used to prove their physical validity. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800WideRows

open LegendreP2.FiniteSieve
open OrdinaryPackedRuns
open Rebate800Initial (HardAgrees ordinaryReplay)
open Rebate800RightEndpoints (BandColumn)
open Rebate800Routes (Run)
open Rebate800Schedule (headSlot level_mono State)
open Rebate800StageReads (AnchorSound Range checkHead checkTail checkRouting check
  head_points tail_bound headAt PackedHeadCaps checkPackedHead)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

set_option Elab.async false
set_option maxRecDepth 55000
set_option exponentiation.threshold 45000

def HeadPoints (slot : ℕ) (words : TerminalWords) : Prop :=
  ∀ k, 1600 ≤ k → k < 8193 → headSlot k = slot → (headColumn k).checkPoints words = true

def TailOffers (guard slot : ℕ) (words : TerminalWords) : Prop :=
  ∀ run ∈ Rebate800OrdinaryTwoRoutes.runs, run.bounds.stage = slot →
    ∀ j, run.bounds.lower ≤ j → j < run.bounds.upper →
    rawOffer words (10435+j+run.offset) (1+run.offset) ≤
      Rebate800FeeData.commonTailCap guard j (words.hard.pos (10435+j+run.offset))

def HardPos (slot : ℕ) (words : TerminalWords) : Prop :=
  ∀ s ≤ terminalHigh, words.hard.pos s = (ordinaryReplay slot).hard.pos s

structure StageObservations (guard slot : ℕ) (words : TerminalWords) : Prop where
  head : HeadPoints slot words
  tail : TailOffers guard slot words
  hard : HardPos slot words

/-- The receipt promises actual reads at every height with the same sieve geometry. -/
def WideCoveredStages (guard first last : ℕ) : Prop :=
  ∀ {n A lo hi : ℕ}, 2^60 ≤ n → lo ≤ 33536 → InFiniteScore lo hi n → hi ≤ 31296 →
    A = n^2 ∨ A = n*(n+1) → ∀ slot, first ≤ slot → slot < last →
      ∃ words, State n A lo slot words ∧ StageObservations guard slot words

theorem WideCoveredStages.append {guard a b c : ℕ}
    (first : WideCoveredStages guard a b) (last : WideCoveredStages guard b c) :
    WideCoveredStages guard a c := by
  intro n A lo hi large fits band scope side slot low high
  by_cases within : slot < b
  · exact first large fits band scope side slot low within
  · exact last large fits band scope side slot (Nat.le_of_not_gt within) high

def WideAnchor (slot : ℕ) (packed : PackedState) : Prop :=
  AnchorSound slot packed ∧ HardAgrees slot packed.hardWords

def WideCertifiedBlock (guard start stop : ℕ) (input output : PackedState) : Prop :=
  WideAnchor start input → WideCoveredStages guard (start+1) (stop+1) ∧ WideAnchor stop output

theorem WideCertifiedBlock.append {guard start middle stop : ℕ} {a b c : PackedState}
    (first : WideCertifiedBlock guard start middle a b) (last : WideCertifiedBlock guard middle stop b c) :
    WideCertifiedBlock guard start stop a c := by
  intro initial
  obtain ⟨earlier, edge⟩ := first initial
  obtain ⟨later, finish⟩ := last edge
  exact ⟨earlier.append later, finish⟩

def HeadSliceFor (start stop : ℕ) (columns : ℕ → BandColumn) : Prop :=
  ∀ k, 1600 ≤ k → k < 8193 → start < headSlot k → headSlot k ≤ stop → columns k = headColumn k

/-- Compare a whole archived tape slice with the standard column function.
Only the start and stop stages enter the address geometry. -/
theorem headSliceFor_of_check {start stop tapeStart : ℕ} {columns : List BandColumn}
    (same : checkHeadSlice tapeStart columns = true)
    (first : tapeStart ≤ firstHeadScore (start+1))
    (last : min 8193 (firstHeadScore stop+8) ≤ tapeStart+columns.length) :
    HeadSliceFor start stop (headAt tapeStart columns) := by
  intro k low high later before
  obtain ⟨begins, ends⟩ := head_window low high
  have floors : Monotone firstHeadScore := fun _ _ ordered => max_le_max le_rfl (level_mono ordered)
  exact headAt_eq_headColumn_of_slice same
    (first.trans ((floors (by omega : start+1 ≤ headSlot k)).trans begins))
    ((lt_min high (ends.trans_le (Nat.add_le_add_right (floors before) 8))).trans_le last)

private def ScanProof (start stop : ℕ) (input output : PackedState)
    (reads : ℕ → PackedState → Bool) : Prop :=
  ∀ {n A lo hi : ℕ}, 2^60 ≤ n → lo ≤ 33536 → InFiniteScore lo hi n → hi ≤ 31296 →
    A = n^2 ∨ A = n*(n+1) → State n A lo start input.read → HardAgrees start input.hardWords →
      (State n A lo stop output.read ∧ HardAgrees stop output.hardWords) ∧
        ∀ slot, start < slot → slot ≤ stop → ∃ p : PackedState,
          (State n A lo slot p.read ∧ HardAgrees slot p.hardWords) ∧ reads slot p = true

theorem observations_of_checks {guard start stop slot : ℕ} {p : PackedState}
    {columns : ℕ → BandColumn} {ranges : ℕ → List Range}
    (sameSlice : HeadSliceFor start stop columns) (low : start < slot) (high : slot ≤ stop)
    (routed : checkRouting ranges = true) (heads : checkHead columns slot p.read = true)
    (tails : checkTail guard ranges slot p.read = true) (hard : HardAgrees slot p.hardWords) :
    StageObservations guard slot p.read := by
  constructor
  · intro k first early atSlot
    rw [←sameSlice k first early (atSlot.symm ▸ low) (atSlot.symm ▸ high)]
    exact head_points first early (atSlot ▸ heads)
  · intro run used atSlot j lower upper
    exact tail_bound routed used lower upper (atSlot ▸ tails)
  · intro s live
    exact (hard s live).1.symm

private theorem wideBlock_of_scan {guard start stop : ℕ} {input output : PackedState}
    {reads : ℕ → PackedState → Bool} {columns : ℕ → BandColumn} {ranges : ℕ → List Range}
    (scan : ScanProof start stop input output reads)
    (scanHard : HardAgrees start input.hardWords → HardAgrees stop output.hardWords)
    (splitRead : ∀ slot, start < slot → slot ≤ stop → ∀ p, reads slot p = true →
      checkHead columns slot p.read = true ∧ checkTail guard ranges slot p.read = true)
    (sameSlice : HeadSliceFor start stop columns) (routed : checkRouting ranges = true) :
    WideCertifiedBlock guard start stop input output := by
  intro known
  constructor
  · intro n A lo hi large fits band scope side slot low high
    have lower : start < slot := by omega
    have upper : slot ≤ stop := by omega
    obtain ⟨p, ⟨physical, hard⟩, checked⟩ :=
      (scan large fits band scope side (known.1 large fits band scope side) known.2).2 slot lower upper
    obtain ⟨heads, tails⟩ := splitRead slot lower upper p checked
    exact ⟨p.read, physical, observations_of_checks sameSlice lower upper routed heads tails hard⟩
  · refine ⟨?_, scanHard known.2⟩
    intro n A lo hi large fits band scope side
    exact (scan large fits band scope side (known.1 large fits band scope side) known.2).1.1

private theorem splitChecks {guard slot : ℕ} {columns : ℕ → BandColumn}
    {ranges : ℕ → List Range} {p : PackedState}
    (ok : check guard columns ranges slot p.read = true) :
    checkHead columns slot p.read = true ∧ checkTail guard ranges slot p.read = true :=
  Bool.and_eq_true_iff.mp ok

theorem reuse_scan {guard start : ℕ} {plans : List Plan} {input output : PackedState}
    {columns : ℕ → BandColumn} {ranges : ℕ → List Range}
    (checked : scanReads (fun slot p => check guard columns ranges slot p.read) start input plans = some output)
    (sameSlice : HeadSliceFor start (start+plans.length) columns) (routed : checkRouting ranges = true) :
    WideCertifiedBlock guard start (start+plans.length) input output :=
  wideBlock_of_scan (scanReads_sound_and_hard checked) (scanReads_hard checked)
    (fun _ _ _ _ => splitChecks) sameSlice routed

theorem reuse_mixed_scan {guard start : ℕ} {plans : List Plan} {input output : PackedState}
    {columns : ℕ → BandColumn} {ranges : ℕ → List Range}
    (checked : scanReadsMixed (fun slot p => check guard columns ranges slot p.read) start input plans = some output)
    (sameSlice : HeadSliceFor start (start+plans.length) columns) (routed : checkRouting ranges = true) :
    WideCertifiedBlock guard start (start+plans.length) input output :=
  wideBlock_of_scan (scanReadsMixed_sound_and_hard checked) (scanReadsMixed_hard checked)
    (fun _ _ _ _ => splitChecks) sameSlice routed

theorem reuse_quadratic_scan {guard start : ℕ} {plans : List QuadraticPlan} {input output : PackedState}
    {columns : ℕ → BandColumn} {ranges : ℕ → List Range}
    (checked : scanReadsQuadratic (fun slot p => check guard columns ranges slot p.read) start input plans = some output)
    (sameSlice : HeadSliceFor start (start+plans.length) columns) (routed : checkRouting ranges = true) :
    WideCertifiedBlock guard start (start+plans.length) input output :=
  wideBlock_of_scan (scanReadsQuadratic_sound_and_hard checked) (scanReadsQuadratic_hard checked)
    (fun _ _ _ _ => splitChecks) sameSlice routed

theorem reuse_full_quadratic_scan {guard start : ℕ} {plans : List FullQuadraticPlan} {input output : PackedState}
    {columns : ℕ → BandColumn} {ranges : ℕ → List Range}
    (checked : scanReadsFullQuadratic (fun slot p => check guard columns ranges slot p.read) start input plans = some output)
    (sameSlice : HeadSliceFor start (start+plans.length) columns) (routed : checkRouting ranges = true) :
    WideCertifiedBlock guard start (start+plans.length) input output :=
  wideBlock_of_scan (scanReadsFullQuadratic_sound_and_hard checked) (scanReadsFullQuadratic_hard checked)
    (fun _ _ _ _ => splitChecks) sameSlice routed

theorem reuse_packed_head_scan {guard start : ℕ} {plans : List FullQuadraticPlan} {input output : PackedState}
    {columns : ℕ → BandColumn} {caps : ℕ → PackedHeadCaps} {ranges : ℕ → List Range}
    (checked : scanReadsFullQuadratic (checkPackedHead guard caps ranges) start input plans = some output)
    (cover : ∀ slot, start < slot → slot ≤ start+plans.length → (caps slot).coverStage columns slot = true)
    (sameSlice : HeadSliceFor start (start+plans.length) columns) (routed : checkRouting ranges = true) :
    WideCertifiedBlock guard start (start+plans.length) input output := by
  apply wideBlock_of_scan (scanReadsFullQuadratic_sound_and_hard checked) (scanReadsFullQuadratic_hard checked)
    _ sameSlice routed
  intro slot prev next p accepted
  obtain ⟨heads, tails⟩ := Bool.and_eq_true_iff.mp accepted
  exact ⟨PackedHeadCaps.checkHead (cover slot prev next) heads, tails⟩

#print axioms WideCertifiedBlock.append
#print axioms reuse_packed_head_scan

end OppermannP2.HalfTerminalQuadratic.Rebate800WideRows
