import CoupledStoppedReplay
import CoupledStopInterval

namespace OppermannP2.CoupledSingleton.Route

open HalfTerminalQuadratic.Shared HalfTerminalFive
open HalfJoint

structure QuoteBand where
  first : ℕ
  past : ℕ
  stage : ℕ

def coversScores : List QuoteBand → ℕ → ℕ → Prop
  | [], first, past => first=past
  | b::rest, first, past => b.first=first ∧ coversScores rest b.past past

theorem band_of_score {bands : List QuoteBand} {first past k : ℕ}
    (cover : coversScores bands first past) (lower : first≤k) (upper : k<past) :
    ∃ q∈bands, q.first≤k ∧ k<q.past := by
  induction bands generalizing first with
  | nil =>
    change first=past at cover
    omega
  | cons b rest ih =>
    obtain ⟨starts, covered⟩ := cover
    by_cases here : k<b.past
    · exact ⟨b, List.mem_cons_self, starts.trans_le lower, here⟩
    · obtain ⟨q, belongs, lo, hi⟩ := ih covered (by omega)
      exact ⟨q, List.mem_cons_of_mem _ belongs, lo, hi⟩

structure PaidBand (b : Budget) (frames : ℕ→Frame) (last : ℕ) (fee : ℕ→ℕ) (q : QuoteBand) : Prop where
  saved : q.stage≤last
  lower : Restart.level 128 q.stage≤q.first
  room : 2*Restart.level 128 q.stage≤b.hi+400
  quote : ∀ k, q.first≤k → k<q.past →
    min (rawOffer b (frames 0) 0 k) (rawOffer b (frames q.stage) q.stage k) ≤ (((b.hi-400)*fee k:ℕ):ℤ)

theorem paid_of_geometric_bands {b : Budget} {frames : ℕ→Frame} {last : ℕ} {fee : ℕ→ℕ} {bands : List QuoteBand}
    (ready : RowGeometry b) (cover : coversScores bands 1792 (b.hi-400))
    (receipts : ∀ q∈bands, PaidBand b frames last fee q) : PaidAddresses b frames last fee := by
  intro k start stop
  obtain ⟨q, belongs, lo, hi⟩ := band_of_score cover start stop
  have receipt := receipts q belongs
  have lower := ready.1
  have ordered := ready.2.1
  rcases min_le_iff.mp (receipt.quote k lo hi) with seed | marked
  · refine ⟨0,Nat.zero_le _,by simp [Restart.level],?_ ,seed⟩
    simp only [Restart.level, ite_true]
    omega
  · have stageRoom := receipt.room
    exact ⟨q.stage, receipt.saved, receipt.lower.trans lo, by omega, marked⟩

theorem paid_of_score_bands {b : Budget} {frames : ℕ→Frame} {last : ℕ} {fee : ℕ→ℕ} {bands : List QuoteBand}
    (ready : Restart.ready b) (cover : coversScores bands 1792 (b.hi-400))
    (receipts : ∀ q∈bands, PaidBand b frames last fee q) : PaidAddresses b frames last fee :=
  paid_of_geometric_bands (ready_geometry ready) cover receipts

structure FundedBudget (frames : ℕ→Frame) (last : ℕ) (b : Budget) : Prop where
  geometry : RowGeometry b
  baseRead : (b.base:ℤ) ≤ -ordinarySeed.neg (33536-(b.lo-1))
  funded : ∃ fee debit reserve,
    PaidAddresses b frames last fee ∧ RowFunding b fee debit reserve

def coversRows : List Budget → ℕ → ℕ → Prop
  | [], first, past => first=past
  | b::rest, first, past => b.lo=first ∧ coversRows rest b.hi past

def checkRowCover : List Budget → ℕ → ℕ → Bool
  | [], first, past => first == past
  | b::rest, first, past => b.lo == first && checkRowCover rest b.hi past

theorem checkRowCover_sound {buds : List Budget} {first past : ℕ}
    (check : checkRowCover buds first past=true) : coversRows buds first past := by
  induction buds generalizing first with
  | nil => exact eq_of_beq check
  | cons b rest ih =>
    obtain ⟨starts, rest⟩ := Bool.and_eq_true_iff.mp check
    exact ⟨eq_of_beq starts, ih rest⟩

theorem budget_of_score {buds : List Budget} {first past n : ℕ}
    (cover : coversRows buds first past) (inside : InFiniteScore first past n)
    (live : buds≠[] ∨ 2^first<(n+1)^128) :
    ∃ b∈buds, InFiniteScore b.lo b.hi n := by
  induction buds generalizing first with
  | nil =>
    change first=past at cover
    exact live.elim (fun nonempty => (nonempty rfl).elim)
      (fun small => (not_lt_of_ge inside.2 (cover ▸ small)).elim)
  | cons b rest ih =>
    obtain ⟨starts, covered⟩ := cover
    by_cases here : (n+1)^128≤2^b.hi
    · exact ⟨b, List.mem_cons_self, starts ▸ inside.1, here⟩
    · have next : 2^b.hi<(n+1)^128 := lt_of_not_ge here
      obtain ⟨q, belongs, hit⟩ := ih covered ⟨next.le, inside.2⟩ (Or.inr next)
      exact ⟨q, List.mem_cons_of_mem _ belongs, hit⟩

theorem counts_of_funded_budgets {n first past last : ℕ} {frames : ℕ→Frame}
    {buds : List Budget} (inside : InFiniteScore first past n) (cover : coversRows buds first past)
    (nonempty : buds≠[]) (trace : VerifiedFrames frames last)
    (budgets : ∀ b∈buds, FundedBudget frames last b) : TentCountAt 3421467 n := by
  obtain ⟨b, member, within⟩ := budget_of_score cover inside (Or.inl nonempty)
  obtain ⟨geometry, baseRead, fee, debit, reserve, paid, fund⟩ := budgets b member
  exact geometric_row_count geometry baseRead within trace paid fund

theorem counts_of_stopped_rows {n last : ℕ} {frames : ℕ→Frame}
    (band : InFiniteScore 4992 31296 n) (replay : StoppedReplay ordinarySeed frames last)
    (rows : ∀ b∈SpacedSixBudgets.budgets, ∃ fee debit reserve,
      PaidAddresses b frames last fee ∧ RowFunding b fee debit reserve) : TentCountAt 3421467 n :=
  counts_of_verified_frames band (fun mass seed i live => replay.sound mass seed i live) rows

#print axioms paid_of_score_bands
#print axioms counts_of_stopped_rows
#print axioms counts_of_funded_budgets

end OppermannP2.CoupledSingleton.Route
