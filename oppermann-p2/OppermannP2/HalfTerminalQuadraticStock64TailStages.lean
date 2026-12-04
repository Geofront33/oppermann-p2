import OppermannP2.HalfTerminalQuadraticRebate800WideStages

/-! Project archived physical scans to the tail bounds used by the stock64 cover. -/
namespace OppermannP2.HalfTerminalQuadratic.Rebate800WideRows

open LegendreP2.FiniteSieve
open OrdinaryPackedRuns
open Rebate800Schedule (State)
open Rebate800RightEndpoints (BandColumn)
open Rebate800StageReads (Range checkTail checkRouting check checkPackedHead PackedHeadCaps tail_bound)
open private ScanProof from OppermannP2.HalfTerminalQuadraticRebate800WideStages

set_option Elab.async false

def TailCoveredStages (guard first last : ℕ) : Prop :=
  ∀ {n A lo hi : ℕ}, 2^60 ≤ n → lo ≤ 33536 → InFiniteScore lo hi n → hi ≤ 31296 →
    A = n^2 ∨ A = n*(n+1) → ∀ slot, first ≤ slot → slot < last →
      ∃ words, State n A lo slot words ∧ TailOffers guard slot words ∧ HardPos slot words

theorem WideCoveredStages.tail {guard first last : ℕ} (wide : WideCoveredStages guard first last) :
    TailCoveredStages guard first last := by
  intro n A lo hi large fits band scope side slot low high
  obtain ⟨words, physical, observed⟩ := wide large fits band scope side slot low high
  exact ⟨words, physical, observed.tail, observed.hard⟩

theorem TailCoveredStages.append {guard a b c : ℕ}
    (first : TailCoveredStages guard a b) (last : TailCoveredStages guard b c) :
    TailCoveredStages guard a c := by
  intro n A lo hi large fits band scope side slot low high
  by_cases within : slot < b
  · exact first large fits band scope side slot low within
  · exact last large fits band scope side slot (Nat.le_of_not_gt within) high

def TailCertifiedBlock (guard start stop : ℕ) (input output : PackedState) : Prop :=
  WideAnchor start input → TailCoveredStages guard (start+1) (stop+1) ∧ WideAnchor stop output

theorem TailCertifiedBlock.append {guard start middle stop : ℕ} {a b c : PackedState}
    (first : TailCertifiedBlock guard start middle a b) (last : TailCertifiedBlock guard middle stop b c) :
    TailCertifiedBlock guard start stop a c := by
  intro initial
  obtain ⟨earlier, edge⟩ := first initial
  obtain ⟨later, finish⟩ := last edge
  exact ⟨earlier.append later, finish⟩

private theorem tailBlock_of_scan {guard start stop : ℕ} {input output : PackedState}
    {reads : ℕ → PackedState → Bool} {ranges : ℕ → List Range}
    (scan : ScanProof start stop input output reads)
    (scanHard : Rebate800Initial.HardAgrees start input.hardWords →
      Rebate800Initial.HardAgrees stop output.hardWords)
    (tailRead : ∀ slot p, reads slot p = true → checkTail guard ranges slot p.read = true)
    (routed : checkRouting ranges = true) : TailCertifiedBlock guard start stop input output := by
  intro known
  constructor
  · intro n A lo hi large fits band scope side slot low high
    have lower : start < slot := by omega
    have upper : slot ≤ stop := by omega
    obtain ⟨p, ⟨physical, hard⟩, checked⟩ :=
      (scan large fits band scope side (known.1 large fits band scope side) known.2).2 slot lower upper
    refine ⟨p.read, physical, ?_, fun s live => (hard s live).1.symm⟩
    intro run used atSlot j first last
    exact tail_bound routed used first last (atSlot ▸ tailRead slot p checked)
  · refine ⟨?_, scanHard known.2⟩
    intro n A lo hi large fits band scope side
    exact (scan large fits band scope side (known.1 large fits band scope side) known.2).1.1

theorem reuse_tail_full_quadratic_scan {guard start : ℕ} {plans : List FullQuadraticPlan}
    {input output : PackedState} {columns : ℕ → BandColumn} {ranges : ℕ → List Range}
    (checked : scanReadsFullQuadratic (fun slot p => check guard columns ranges slot p.read)
      start input plans = some output)
    (routed : checkRouting ranges = true) : TailCertifiedBlock guard start (start+plans.length) input output :=
  tailBlock_of_scan (scanReadsFullQuadratic_sound_and_hard checked) (scanReadsFullQuadratic_hard checked)
    (fun _ _ ok => (Bool.and_eq_true_iff.mp ok).2) routed

theorem reuse_tail_packed_head_scan {guard start : ℕ} {plans : List FullQuadraticPlan}
    {input output : PackedState} {caps : ℕ → PackedHeadCaps} {ranges : ℕ → List Range}
    (checked : scanReadsFullQuadratic (checkPackedHead guard caps ranges) start input plans = some output)
    (routed : checkRouting ranges = true) : TailCertifiedBlock guard start (start+plans.length) input output :=
  tailBlock_of_scan (scanReadsFullQuadratic_sound_and_hard checked) (scanReadsFullQuadratic_hard checked)
    (fun _ _ ok => (Bool.and_eq_true_iff.mp ok).2) routed

#print axioms reuse_tail_full_quadratic_scan
#print axioms reuse_tail_packed_head_scan

end OppermannP2.HalfTerminalQuadratic.Rebate800WideRows
