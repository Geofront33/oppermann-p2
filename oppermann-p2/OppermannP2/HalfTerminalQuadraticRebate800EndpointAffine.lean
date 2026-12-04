import OppermannP2.HalfTerminalQuadraticAddressFee
import OppermannP2.HalfTerminalQuadraticRebate800RightEndpoints

/-! One physical right endpoint and one fee comparison suffice on a head row interval. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800RightEndpoints

open Rebate800Budget (rowLo rowHi trimAt row_bounds)
open Rebate800Schedule (count level recordedStage State headSlot headSlot_in headSlot_recorded_score)
open Rebate800FeeData (fees Head.panel guardedTailRead rowTailCaps_of_absolute)

set_option Elab.async false

private theorem rowLo_mono {i j : Fin 544} (order : i.val ≤ j.val) : rowLo i ≤ rowLo j := by
  unfold rowLo
  split_ifs <;> omega

private theorem trimAt_mono {i j : Fin 544} (order : i.val ≤ j.val) : trimAt i ≤ trimAt j := by
  unfold trimAt rowHi rowLo
  split_ifs <;> omega

private theorem panel_mono {i j : Fin 544} (order : i.val ≤ j.val) : Head.panel i ≤ Head.panel j := by
  let stops : Array ℕ := #[151,250,315,358,385,402,412,427,481,512,530,541,544]
  have filled (r : Fin 544) : ∃ x, x ∈ stops ∧ decide (r.val < x) = true := by
    exact ⟨544, Array.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩, decide_eq_true r.isLt⟩
  have asIndex (r : Fin 544) : Head.panel r = stops.findIdx (fun stop => r.val < stop) := by
    change (stops.findIdx? (fun stop => r.val < stop)).getD 13 = _
    rw [Array.findIdx?_eq_some_of_exists (filled r)]
    rfl
  rw [asIndex, asIndex]
  apply Array.findIdx_le_findIdx
  intro stop _ fits
  exact decide_eq_true (lt_of_le_of_lt order (of_decide_eq_true fits))

structure EndpointBand where
  first : Fin 544
  last : Fin 544
  point : Endpoint

def EndpointBand.price (band : EndpointBand) (k : ℕ) (guard : ℕ := 667) : ℕ := fees band.first k + guard

/-- Choose the row with the smaller affine allowance. -/
def EndpointBand.chosen (band : EndpointBand) (k : ℕ) (guard : ℕ := 667) : Fin 544 :=
  if band.point.hard ≤ (band.price k guard : ℤ) then band.first else band.last

def EndpointBand.Accepted (band : EndpointBand) (k : ℕ) (guard : ℕ := 667) : Prop :=
  Head.panel band.first = Head.panel band.last ∧
    feeAddress (rowLo band.first) k 0 ≤ band.point.address ∧
    delta band.last k band.point.address ≤ 512 ∧
    band.point.mark + ((band.point.address : ℤ) + 400 - 33537 - k) * band.point.hard ≤
      (trimAt (band.chosen k guard) : ℤ) * ((band.price k guard : ℤ) - band.point.hard)

instance (band : EndpointBand) (k guard : ℕ) : Decidable (band.Accepted k guard) := by
  unfold EndpointBand.Accepted
  infer_instance

def Endpoint.Dominates (point : Endpoint) (words : TerminalWords) : Prop :=
  words.hard.pos point.address ≤ point.hard ∧ words.marks 0 point.address true ≤ point.mark

theorem EndpointBand.read_of_upper {n A slot k : ℕ} {guard : ℕ} {i : Fin 544}
    {band : EndpointBand} {words : TerminalWords}
    (early : k < 8193) (lo : band.first.val ≤ i.val) (hi : i.val ≤ band.last.val)
    (slotFits : slot ≤ count) (levelFits : level (recordedStage slot) ≤ k)
    (physical : State n A (rowLo i) slot words) (dominated : band.point.Dominates words)
    (checked : band.Accepted k guard) :
    ∃ j offset state, j ≤ count ∧ level (recordedStage j) ≤ k ∧ offset ≤ 512 ∧
      State n A (rowLo i) j state ∧
      rawOffer state (feeAddress (rowLo i) k offset) (rowHi i-rowLo i+offset) ≤ (trimAt i*(fees i k+guard):ℕ) := by
  obtain ⟨group, starts, stops, receipt⟩ := checked
  have sortedLo := rowLo_mono lo
  have sortedHi := rowLo_mono hi
  have geometry : feeAddress (rowLo i) k 0 ≤ band.point.address := by
    unfold feeAddress at starts ⊢
    omega
  have displacement : delta i k band.point.address ≤ 512 := by
    unfold delta feeAddress at stops ⊢
    omega
  have panelLo := panel_mono lo
  have panelHi := panel_mono hi
  have panelSame : Head.panel i = Head.panel band.first := by omega
  have price_eq : band.price k guard = fees i k + guard := by
    simp only [EndpointBand.price, fees, ite_eq_left early, panelSame]
  let envelope : TerminalWords := ⟨⟨fun _ => band.point.hard, fun _ => 0⟩, fun _ _ _ => band.point.mark⟩
  have atChosen : AddressFee envelope 400 band.point.address k (band.price k guard) (trimAt (band.chosen k guard)) := by
    simpa only [AddressFee, envelope, Nat.cast_ofNat] using receipt
  have atRow : AddressFee envelope 400 band.point.address k (band.price k guard) (trimAt i) := by
    by_cases increasing : band.point.hard ≤ (band.price k guard : ℤ)
    · rw [EndpointBand.chosen, ite_eq_left increasing] at atChosen
      exact atChosen.of_left (trimAt_mono lo) (increasing)
    · rw [EndpointBand.chosen, ite_eq_right increasing] at atChosen
      exact atChosen.of_right (trimAt_mono hi) (le_of_not_ge increasing)
  have ⟨lower, ordered, upper, _⟩ := row_bounds i
  have loFits : rowLo i ≤ 33536 := ordered.trans (upper.trans (by decide))
  have trimFits : 400 ≤ rowHi i := (by decide : 400 ≤ 29504).trans (lower.trans ordered)
  apply read_at_endpoint slotFits levelFits physical geometry displacement
  rw [price_eq] at atRow
  apply le_trans _ ((addressFee_iff_rawOffer loFits ordered trimFits geometry).1 atRow)
  unfold rawOffer
  exact add_le_add dominated.2 (mul_le_mul_of_nonneg_left dominated.1 (Int.natCast_nonneg _))

theorem EndpointBand.read {n A slot k : ℕ} {guard : ℕ} {i : Fin 544}
    {band : EndpointBand} {words : TerminalWords}
    (early : k < 8193) (lo : band.first.val ≤ i.val) (hi : i.val ≤ band.last.val)
    (slotFits : slot ≤ count) (levelFits : level (recordedStage slot) ≤ k)
    (physical : State n A (rowLo i) slot words) (same : band.point.Agrees words)
    (checked : band.Accepted k guard) :
    ∃ j offset state, j ≤ count ∧ level (recordedStage j) ≤ k ∧ offset ≤ 512 ∧
      State n A (rowLo i) j state ∧
      rawOffer state (feeAddress (rowLo i) k offset) (rowHi i-rowLo i+offset) ≤ (trimAt i*(fees i k+guard):ℕ) :=
  EndpointBand.read_of_upper early lo hi slotFits levelFits physical ⟨same.1.le,same.2.le⟩ checked

/-- Each head request is included in an accepted row interval at its fixed stage. -/
def HeadBandsAt (guard : ℕ) (saved : ℕ → TerminalWords) : Prop :=
  ∀ (i : Fin 544) k, 1600 ≤ k → k < 8193 → k < trimAt i →
    ∃ band : EndpointBand, band.first.val ≤ i.val ∧ i.val ≤ band.last.val ∧ band.Accepted k guard ∧
      band.point.Agrees (saved (recordedStage (headSlot k)))

def HeadUpperBandsAt (guard : ℕ) (saved : ℕ → TerminalWords) : Prop :=
  ∀ (i : Fin 544) k, 1600 ≤ k → k < 8193 → k < trimAt i →
    ∃ band : EndpointBand, band.first.val ≤ i.val ∧ i.val ≤ band.last.val ∧ band.Accepted k guard ∧
      band.point.Dominates (saved (recordedStage (headSlot k)))

theorem HeadBandsAt.upper {guard : ℕ} {saved : ℕ → TerminalWords} (proved : HeadBandsAt guard saved) :
    HeadUpperBandsAt guard saved := by
  intro i k first last inside
  obtain ⟨band, lo, hi, accepted, agrees⟩ := proved i k first last inside
  exact ⟨band, lo, hi, accepted, ⟨agrees.1.le, agrees.2.le⟩⟩

abbrev HeadBands := HeadBandsAt 667

theorem guardedReads_of_bands {saved : ℕ → TerminalWords}
    (states : Rebate800FeeData.ValidStates saved) (head : HeadBands saved)
    (tail : Rebate800FeeData.AbsoluteTailCaps saved) (n : ℕ) : Rebate800FeeData.GuardedReads n := by
  intro i inRow A side k first inside
  by_cases early : k < 8193
  · obtain ⟨band, lo, hi, checked, same⟩ := head i k first early inside
    exact EndpointBand.read (band:=band) early lo hi (headSlot_in k) (headSlot_recorded_score k)
      (states n i inRow A side (headSlot k) (headSlot_in k)) same checked
  · exact guardedTailRead states (rowTailCaps_of_absolute tail) inRow side (not_lt.mp early) inside

#print axioms EndpointBand.read
#print axioms EndpointBand.read_of_upper
#print axioms guardedReads_of_bands

end OppermannP2.HalfTerminalQuadratic.Rebate800RightEndpoints
