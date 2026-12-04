import OppermannP2.Analytic.AdaptiveSecondD9MarkedHarmonic
import OppermannP2.Analytic.WeightedFirstMarkedSlack3Exact

/-! Actual D5–D7 cells with the score-956 linear weight and the original
support counts, including the certified slack-three replacement. -/

namespace OppermannP2.AdaptiveSecondD9MarkedCells

open Finset Real BrunBudget WeightedMarkedRectangle
open WeightedMarkedCell (Method)
open AdaptiveSecondD9MarkedHarmonic (marks weight same_marks)
open AdaptiveSecondRectangle (modulusBin modulus_box)
open HalfTable (quarterPrefix halfTableVolume)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open WeightedFirstMarkedData (column)
open WeightedFirstMarkedSlack3Exact (cell patch cell_here cell_elsewhere checked_some)
open AdaptivePackedWidePlan (orders)
open private WeightedFirstMarked.bracket WeightedFirstMarked.bin_min from OppermannP2.Analytic.WeightedFirstMarked

noncomputable section

set_option exponentiation.threshold 10000

def capWord (i : ℕ) : ℕ := fractionWord (956-max 190 (4*i)) 956
def markerCap (i : ℕ) : ℝ := ((956-max 190 (4*i):ℕ):ℝ)/956
def markerWeight (i p : ℕ) : ℝ := weight p/markerCap i

private theorem markerCap_pos {i : ℕ} (hi : i ∈ Ico 47 218) : 0 < markerCap i := by
  unfold markerCap
  have upper := (mem_Ico.mp hi).2
  exact div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num)

private theorem markerCap_le (i : ℕ) : markerCap i ≤ value (capWord i) :=
  fractionWord_sound (956-max 190 (4*i)) 956 (by decide)

private theorem markerWeight_abs_le {i p : ℕ} (hi : i ∈ Ico 47 218) (hp : p ∈ marks i) :
    |markerWeight i p| ≤ 1 := by
  obtain ⟨lower,upper⟩ := mem_Ico.mp hi
  have lo : 16 < FineD9.markedBitLo 190 i := by unfold FineD9.markedBitLo; omega
  have order : FineD9.markedBitLo 190 i ≤ FineD9.markedBitHi 956 i := by
    unfold FineD9.markedBitLo FineD9.markedBitHi
    omega
  have top : (FineD9.markedBitHi 956 i:ℝ) ≤ 3824 :=
    Nat.cast_le.mpr (min_le_left _ _)
  have theUpper := FineD9.block_score lo order hp
  have nonnegative : 0≤weight p := by unfold weight; linarith only [theUpper,top]
  have lowP := ((FinePrimeMass.mem_block lo order).mp hp).2.1
  have logp := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _) lowP
  change logb 2 (FinePrimeMass.boundary (FineD9.markedBitLo 190 i)) ≤ logb 2 (p:ℝ) at logp
  rw [FinePrimeMass.boundary,logb_rpow (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)] at logp
  have loEq : FineD9.markedBitLo 190 i = 4 * max 190 (4*i) := by unfold FineD9.markedBitLo; omega
  rw [loEq,Nat.cast_mul,Nat.cast_ofNat] at logp
  have lowerScore : ((max 190 (4*i):ℕ):ℝ) ≤ SievePointwise.score p := by
    unfold SievePointwise.score
    linarith only [logp]
  have cut : max 190 (4*i) ≤ 956 := by omega
  unfold markerWeight
  rw [abs_div,abs_of_nonneg nonnegative,abs_of_pos (markerCap_pos hi)]
  apply (div_le_one (markerCap_pos hi)).mpr
  unfold markerCap weight
  rw [Nat.cast_sub cut,Nat.cast_ofNat]
  linarith only [lowerScore]

def Valid (i r : ℕ) : Method → Prop
  | .early => 43+2*(r+i)+2 ≤ 489
  | .direct lin quad => PowerWord (WeightedMarkedD5.exponentNumerator 1957 i r) 8 lin ∧
      PowerWord (WeightedMarkedD5.exponentNumerator 1957 i r) 4 quad
  | .completeModulus powers => ValidPowers r i r 1957 powers
  | .completePrime powers => ValidPowers i r i 1957 powers
  | .truncateModulus j powers => j ≤ r ∧ ValidPowers r i j 1957 powers
  | .truncatePrime j lag powers => 1 ≤ j ∧ j ≤ i ∧ ValidPowers i r j 1957 powers ∧ PowerWord (-(j:ℤ)) 8 lag

instance (i r : ℕ) (m : Method) : Decidable (Valid i r m) := by
  cases m <;> unfold Valid <;> infer_instance

theorem sound (theta : Theta4) {n A i j r rho : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^1957 ≤ (n^2+2*n)^4)
    (hi : i ∈ Ico 47 218)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows)
    (count : ((modulusBin rows j r).card:ℝ) ≤ value rho*((2^r:ℕ):ℝ))
    (m : Method) (checked : Valid i r m) :
    |halfTentRectangle n A (modulusBin rows j r) (marks i)
      AdaptiveWindow.sign (markerWeight i)| / sqrt ((n:ℝ)^2+2*n) ≤ value (m.word i r rho) := by
  let P := marks i
  let D := modulusBin rows j r
  let w := markerWeight i
  let c := AdaptiveWindow.sign
  obtain ⟨lower,upper⟩ := mem_Ico.mp hi
  have old : i ∈ Icc 47 238 := mem_Icc.mpr ⟨lower,by omega⟩
  have pb : P ⊆ Ico (2^i) (2*2^i) := by
    unfold P
    rw [same_marks hi]
    exact WeightedMarkedBin.mark_box old
  have db := modulus_box brackets (j:=j) (r:=r)
  have pr : ∀ p ∈ P, p.Prime := by
    unfold P
    rw [same_marks hi]
    exact fun _ => WeightedMarkedBin.mark_prime old
  have sq : ∀ d ∈ D, Squarefree d := fun _ hd => WeightedMarkedBin.modulus_squarefree brackets hd
  have wu : ∀ p ∈ P, |w p| ≤ 1 := fun _ hp => markerWeight_abs_le hi hp
  have cu : ∀ d ∈ D, |c d| ≤ 1 := fun d _ => (AdaptiveWindow.abs_sign d).le
  cases m with
  | early =>
    have valid : 43+2*(r+i)+2 ≤ 489 := checked
    have height' : (2:ℕ)^(4*489) ≤ (n^2+2*n)^4 :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 4*489 ≤ 1957)).trans height
    exact BrunLedger.early_modulus_cell hn valid height' D P c w db pb cu wu
  | direct lin quad =>
    exact WeightedMarkedD5.word_sound theta hn height lower P D w c pb db pr wu cu count checked.1 checked.2
  | completeModulus powers =>
    exact d6_modulus theta hn hA height lower P D w c pb db pr sq wu cu count checked
  | completePrime powers =>
    exact d6_prime theta hn hA height lower P D w c pb db pr sq wu cu count checked
  | truncateModulus length powers =>
    exact d7_modulus theta hn hA height lower checked.1 P D w c pb db pr sq wu cu count checked.2
  | truncatePrime length lag powers =>
    have cap : length ≤ 4096 := checked.2.1.trans (by omega)
    exact d7_prime theta hn hA height lower checked.1 checked.2.1 cap
      P D w c pb db pr sq wu cu count checked.2.2.1 checked.2.2.2

open private AdaptiveSecondRectangle.modulus_facts from OppermannP2.Analytic.AdaptiveSecondRectangle

/-- The new marker weight still permits the same per-bit summation and
half-volume normalization. -/
theorem spatial (theta : Theta4) {n A i j q : ℕ} (hn : 1999 ≤ n)
    (hi : i ∈ Ico 47 218) (level : j ≤ 4*q) (hq : 2 ≤ q)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows) (cost : ℕ → ℕ)
    (bounds : ∀ r < q,
      |halfTentRectangle n A (modulusBin rows j r) (marks i) AdaptiveWindow.sign (markerWeight i)| /
        sqrt ((n:ℝ)^2+2*n) ≤ value (cost r)) :
    |halfTentRectangle n A (marks i) (AdaptiveWindow.moduli (rows true j)) weight AdaptiveWindow.sign|
      ≤ AdaptiveWords.profileValue (AdaptiveMarkedSpatial.spatialWord (capWord i) q cost) * halfTableVolume n 190 := by
  apply AdaptiveMarkedSpatial.spatial_of_cells theta hn _ _ _ _ (markerCap_pos hi) (markerCap_le i)
  · intro d hd
    have h := AdaptiveSecondRectangle.modulus_facts brackets level hq hd
    exact (Nat.log2_lt h.1.ne_zero).mpr h.2
  · exact bounds

theorem inherited_count (root : ThetaRoot) {i r : ℕ} (hi : i ∈ Icc 47 238)
    (hr : r < (column i).modulusEnd) :
    ((modulusBin (AdaptiveReplay.rows orders 190) (column i).level r).card:ℝ) ≤
      value (cell i r).density*((2^r:ℕ):ℝ) := by
  obtain ⟨old, densities⟩ := WeightedFirstMarked.checked_at hi
  have before := WeightedFirstMarked.count root hi hr old densities
  cases hp : patch i with
  | none =>
    unfold WeightedFirstMarkedSlack3Exact.cell
    rw [hp]
    exact before
  | some p =>
    obtain ⟨loc, jSmall, comb, _, _, _, _⟩ := checked_some hi hp
    have lev : (column i).level ≤ 4*(column i).modulusEnd := by have h := old.2.1; omega
    by_cases eq : r = p.bit
    · subst r
      have raw := AdaptivePackedDeficitSlack3.density root true jSmall (by omega : 3 ≤ (column i).modulusEnd) lev
      rw [show (column i).modulusEnd-3 = p.bit by omega] at raw
      have counted := WeightedFirstMarked.bin_min before raw
      rw [←comb] at counted
      rwa [cell_here hp]
    · rwa [cell_elsewhere hp eq]

end
end OppermannP2.AdaptiveSecondD9MarkedCells
