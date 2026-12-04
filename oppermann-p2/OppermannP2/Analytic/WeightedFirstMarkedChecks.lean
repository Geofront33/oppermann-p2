import OppermannP2.Analytic.WeightedFirstMarked

/-! Kernel checks for every marker column and the first-row mark total. -/
namespace OppermannP2.WeightedFirstMarked

open Finset LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open AdaptiveFirstLedger (halves MarkBound RefundBound)
open WeightedFirstMarkedData (Checked spatial total_eq)
open private enough_height from OppermannP2.Analytic.AdaptiveFirstLedger

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

private theorem part0 : ∀ t : Fin 8,
    Checked (47+t.val) ∧ DensityChecked (47+t.val) := by
  decide +kernel

private theorem part1 : ∀ t : Fin 8,
    Checked (55+t.val) ∧ DensityChecked (55+t.val) := by
  decide +kernel

private theorem part2 : ∀ t : Fin 8,
    Checked (63+t.val) ∧ DensityChecked (63+t.val) := by
  decide +kernel

private theorem part3 : ∀ t : Fin 8,
    Checked (71+t.val) ∧ DensityChecked (71+t.val) := by
  decide +kernel

private theorem part4 : ∀ t : Fin 8,
    Checked (79+t.val) ∧ DensityChecked (79+t.val) := by
  decide +kernel

private theorem part5 : ∀ t : Fin 8,
    Checked (87+t.val) ∧ DensityChecked (87+t.val) := by
  decide +kernel

private theorem part6 : ∀ t : Fin 8,
    Checked (95+t.val) ∧ DensityChecked (95+t.val) := by
  decide +kernel

private theorem part7 : ∀ t : Fin 8,
    Checked (103+t.val) ∧ DensityChecked (103+t.val) := by
  decide +kernel

private theorem part8 : ∀ t : Fin 8,
    Checked (111+t.val) ∧ DensityChecked (111+t.val) := by
  decide +kernel

private theorem part9 : ∀ t : Fin 8,
    Checked (119+t.val) ∧ DensityChecked (119+t.val) := by
  decide +kernel

private theorem part10 : ∀ t : Fin 8,
    Checked (127+t.val) ∧ DensityChecked (127+t.val) := by
  decide +kernel

private theorem part11 : ∀ t : Fin 8,
    Checked (135+t.val) ∧ DensityChecked (135+t.val) := by
  decide +kernel

private theorem part12 : ∀ t : Fin 8,
    Checked (143+t.val) ∧ DensityChecked (143+t.val) := by
  decide +kernel

private theorem part13 : ∀ t : Fin 8,
    Checked (151+t.val) ∧ DensityChecked (151+t.val) := by
  decide +kernel

private theorem part14 : ∀ t : Fin 8,
    Checked (159+t.val) ∧ DensityChecked (159+t.val) := by
  decide +kernel

private theorem part15 : ∀ t : Fin 8,
    Checked (167+t.val) ∧ DensityChecked (167+t.val) := by
  decide +kernel

private theorem part16 : ∀ t : Fin 8,
    Checked (175+t.val) ∧ DensityChecked (175+t.val) := by
  decide +kernel

private theorem part17 : ∀ t : Fin 8,
    Checked (183+t.val) ∧ DensityChecked (183+t.val) := by
  decide +kernel

private theorem part18 : ∀ t : Fin 8,
    Checked (191+t.val) ∧ DensityChecked (191+t.val) := by
  decide +kernel

private theorem part19 : ∀ t : Fin 8,
    Checked (199+t.val) ∧ DensityChecked (199+t.val) := by
  decide +kernel

private theorem part20 : ∀ t : Fin 8,
    Checked (207+t.val) ∧ DensityChecked (207+t.val) := by
  decide +kernel

private theorem part21 : ∀ t : Fin 8,
    Checked (215+t.val) ∧ DensityChecked (215+t.val) := by
  decide +kernel

private theorem part22 : ∀ t : Fin 8,
    Checked (223+t.val) ∧ DensityChecked (223+t.val) := by
  decide +kernel

private theorem part23 : ∀ t : Fin 8,
    Checked (231+t.val) ∧ DensityChecked (231+t.val) := by
  decide +kernel

private theorem chunks (q : Fin 24) : ∀ t : Fin 8,
    Checked (47+8*q.val+t.val) ∧ DensityChecked (47+8*q.val+t.val) := by
  fin_cases q
  · exact part0
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
  · exact part6
  · exact part7
  · exact part8
  · exact part9
  · exact part10
  · exact part11
  · exact part12
  · exact part13
  · exact part14
  · exact part15
  · exact part16
  · exact part17
  · exact part18
  · exact part19
  · exact part20
  · exact part21
  · exact part22
  · exact part23

theorem checked_at {i : ℕ} (hi : i ∈ Icc 47 238) : Checked i ∧ DensityChecked i := by
  obtain ⟨lo, up⟩ := mem_Icc.mp hi
  let q : Fin 24 := ⟨(i-47)/8,by omega⟩
  let t : Fin 8 := ⟨(i-47)%8,by omega⟩
  have eq : 47+8*q.val+t.val = i := by dsimp [q,t]; omega
  simpa only [eq] using chunks q t

private theorem enough48 {n : ℕ} (height : (2:ℕ)^1956 ≤ (n^2+2*n)^4) : 2^48 ≤ n := by
  by_contra! low
  have add : n+1 ≤ (2:ℕ)^48 := by omega
  have base : n^2+2*n ≤ ((2:ℕ)^48)^2 := by
    calc
      _ ≤ (n+1)^2 := by nlinarith
      _ ≤ _ := Nat.pow_le_pow_left add 2
  exact (not_le_of_gt (by decide +kernel : (((2:ℕ)^48)^2)^4 < 2^1956))
    (height.trans (Nat.pow_le_pow_left base 4))

/-- The marked debit for either half of a first-row integer, with all
numeric methods, densities, physical caps, and harmonic words checked. -/
theorem marks_bound (theta : Theta4) (root : ThetaRoot) {n A : ℕ}
    (hA : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^1956 ≤ (n^2+2*n)^4) :
    MarkBound n A 8684175671288 := by
  have area : (n+1)^2-1=n^2+2*n := by
    rw [show (n+1)^2=n^2+2*n+1 by ring, Nat.add_sub_cancel]
  have b := AdaptivePackedMarkedLedger.total_of_spatial theta root (enough48 height) (area.symm ▸ height)
    spatial (fun i hi _ => rect theta root (enough_height height) hA height hi (checked_at hi).1 (checked_at hi).2)
  rwa [total_eq] at b

theorem refund_threshold (w : ℕ) :
    (0:ℤ) < (AdaptiveFirstLedger.grossWord:ℤ) - (8684175671288:ℤ) -
      (AdaptiveFirstLedger.squareWord:ℤ) + (w:ℤ) ↔ 328379792157 ≤ w := by
  rw [AdaptiveFirstLedger.ledger_words.2.1, AdaptiveFirstLedger.ledger_words.2.2]
  omega

/-- Close the first D9 row once its two half-window refund bounds have
been established at the exact checked threshold. -/
theorem holdsAt_of_refund (theta : Theta4) (root : ThetaRoot) {n w : ℕ}
    (lo : 2^1956 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^1957)
    (refunds : ∀ A ∈ halves n, RefundBound n A w) (enough : 328379792157 ≤ w) :
    HoldsAt n := by
  apply AdaptiveFirstLedger.holdsAt_of_totals theta root lo hi _ refunds ((refund_threshold w).mpr enough)
  intro A hA
  exact marks_bound theta root
    (by simpa only [halves,mem_insert,mem_singleton] using hA) lo

end OppermannP2.WeightedFirstMarked
