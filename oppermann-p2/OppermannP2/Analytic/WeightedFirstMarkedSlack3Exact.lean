import OppermannP2.Analytic.WeightedFirstMarkedSlack3ExactData

/-! A second full-deficit support profile on a narrow prefix, used at
slack three only where it lowers the selected first-row debit. -/
namespace OppermannP2.WeightedFirstMarkedSlack3Exact

open Finset Real LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open AdaptiveFirstLedger (halves MarkBound RefundBound)
open AdaptivePackedWidePlan (orders)
open AdaptivePackedMarkedHarmonics (archive)
open AdaptiveSecondRectangle (modulusBin)
open HalfTable (quarterPrefix halfTableVolume)
open HalfTable.Packed (read)
open WeightedFirstMarkedData (Cell column)
open BrunBudget (value)
open private WeightedFirstMarked.bracket WeightedFirstMarked.bin_min from OppermannP2.Analytic.WeightedFirstMarked
open private enough_height from OppermannP2.Analytic.AdaptiveFirstLedger
open private WeightedFirstMarked.enough48 from OppermannP2.Analytic.WeightedFirstMarkedChecks

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 500000

private theorem computed_from_patch {i : ℕ} {p : Replacement} (hp : patch i = some p)
    (bit : p.bit < (column i).modulusEnd) (baseline : rawBaseline i = p.baseline)
    (price : ∀ r ∈ range (column i).modulusEnd,
      (cell i r).method.word i r (cell i r).density = (cell i r).proposed) :
    computed i = updatedWord i p := by
  let bits := range (column i).modulusEnd
  let f (r : ℕ) := normalized (WeightedFirstMarkedData.cell i r)
  let g (r : ℕ) := normalized (cell i r)
  have member : p.bit ∈ bits := mem_range.mpr bit
  have atBit : g p.bit = normalized p.cell := congrArg normalized (cell_here hp)
  have elsewhere : ∑ r ∈ bits.erase p.bit, g r = ∑ r ∈ bits.erase p.bit, f r := by
    apply sum_congr rfl
    intro r hr
    exact congrArg normalized (cell_elsewhere hp (mem_erase.mp hr).1)
  have old : (∑ r ∈ bits.erase p.bit, f r)+f p.bit = p.baseline :=
    (sum_erase_add bits f member).trans baseline
  have update : ∑ r ∈ bits, g r =
      p.baseline - f p.bit + normalized p.cell := by
    rw [←sum_erase_add bits g member, elsewhere,atBit]
    omega
  unfold computed AdaptiveMarkedSpatial.spatialWord
  apply congrArg (BrunBudget.productWord (WeightedMarkedBin.capWord i))
  refine (sum_congr (s₁ := bits) (s₂ := bits) rfl ?_).trans update
  intro r hr
  exact congrArg (BrunBudget.productWord AdaptiveMarkedSpatial.normWord) (price r hr)

/-- The new weighted rectangle, with one narrower support profile at one
modulus bit of each patched column. -/
theorem rect (theta : Theta4) (root : ThetaRoot) {n A i : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^1956 ≤ (n^2+2*n)^4)
    (hi : i ∈ Icc 47 238) :
    |halfTentRectangle n A (WeightedMarkedBin.marks i)
      (AdaptiveWindow.moduli (AdaptiveReplay.rows orders 190 true (archive i).level))
      AdaptiveFirstMark.weight AdaptiveWindow.sign| ≤ AdaptiveWords.profileValue (spatial i) * halfTableVolume n 190 := by
  obtain ⟨old, densities⟩ := WeightedFirstMarked.checked_at hi
  cases hp : patch i with
  | none =>
    rw [spatial_none hp]
    exact WeightedFirstMarked.rect theta root hn hA height hi old densities
  | some p =>
    obtain ⟨loc, jSmall, comb, meth, price, baseline, sum⟩ := checked_some hi hp
    have loc' : p.bit = (column i).modulusEnd-3 := by omega
    have pSize : p.bit < (column i).modulusEnd := by omega
    have lev : (column i).level ≤ 4*(column i).modulusEnd := by have h := old.2.1; omega
    have raw := AdaptivePackedDeficitSlack3.density root true jSmall (by omega : 3 ≤ (column i).modulusEnd) lev
    rw [←loc'] at raw
    have cells (r : ℕ) (hr : r < (column i).modulusEnd) :
        ((modulusBin (AdaptiveReplay.rows orders 190) (column i).level r).card:ℝ) ≤
          value (cell i r).density*((2^r:ℕ):ℝ) ∧ (cell i r).method.Valid i r := by
      have before := WeightedFirstMarked.count root hi hr old densities
      by_cases eq : r = p.bit
      · subst r
        have counted := WeightedFirstMarked.bin_min before raw
        rw [←comb] at counted
        rw [cell_here hp]
        exact ⟨counted,meth⟩
      · rw [cell_elsewhere hp eq]
        constructor
        · exact before
        · have valid := (old.2.2.2.2.2 ⟨r,hr⟩).1
          exact valid
    have bound := WeightedMarkedBin.spatial theta hn hi lev old.2.2.1 (WeightedFirstMarked.bracket root)
      (fun r => (cell i r).method.word i r (cell i r).density)
      (fun r hr => WeightedMarkedCell.sound (i:=i) (j:=(column i).level) (r:=r)
        (rho:=(cell i r).density) (rows:=AdaptiveReplay.rows orders 190)
        theta hn hA height hi (WeightedFirstMarked.bracket root)
        (cells r hr).1 (cell i r).method (cells r hr).2)
    change |_| ≤ AdaptiveWords.profileValue (computed i) * halfTableVolume n 190 at bound
    have prices (r : ℕ) (hr : r ∈ range (column i).modulusEnd) :
        (cell i r).method.word i r (cell i r).density = (cell i r).proposed := by
      by_cases eq : r = p.bit
      · subst r
        rw [cell_here hp]
        exact price
      · rw [cell_elsewhere hp eq]
        exact (old.2.2.2.2.2 ⟨r,mem_range.mp hr⟩).2
    rw [computed_from_patch hp pSize baseline prices,sum,old.1] at bound
    rw [spatial_some hp]
    exact bound

/-- Exact tightened marked debit for either half of the first D9 cell. -/
theorem marks_bound (theta : Theta4) (root : ThetaRoot) {n A : ℕ}
    (hA : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^1956 ≤ (n^2+2*n)^4) :
    MarkBound n A 8683453614935 := by
  have area : (n+1)^2-1=n^2+2*n := by
    rw [show (n+1)^2=n^2+2*n+1 by ring, Nat.add_sub_cancel]
  have b := AdaptivePackedMarkedLedger.total_of_spatial theta root (WeightedFirstMarked.enough48 height)
    (area.symm ▸ height) spatial (fun i hi _ => rect theta root (enough_height height) hA height hi)
  rwa [total_eq] at b

theorem refund_threshold (w : ℕ) :
    (0:ℤ) < (AdaptiveFirstLedger.grossWord:ℤ) - (8683453614935:ℤ) -
      (AdaptiveFirstLedger.squareWord:ℤ) + (w:ℤ) ↔ 327657735804 ≤ w := by
  rw [AdaptiveFirstLedger.ledger_words.2.1,AdaptiveFirstLedger.ledger_words.2.2]
  omega

theorem holdsAt_of_refund (theta : Theta4) (root : ThetaRoot) {n w : ℕ}
    (lo : 2^1956 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^1957)
    (refunds : ∀ A ∈ halves n, RefundBound n A w) (enough : 327657735804 ≤ w) :
    HoldsAt n := by
  apply AdaptiveFirstLedger.holdsAt_of_totals theta root lo hi _ refunds ((refund_threshold w).mpr enough)
  intro A hA
  exact marks_bound theta root (by simpa only [halves,mem_insert,mem_singleton] using hA) lo


end
end OppermannP2.WeightedFirstMarkedSlack3Exact
