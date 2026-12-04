import OppermannP2.Analytic.AdaptiveD9BandColumnModel
import OppermannP2.Analytic.AdaptiveD9ExactPower

/-! Rounded marker prices at later heights fit the cap certified by the
initial words. This avoids rechecking the four powers in each cell. -/

namespace OppermannP2.BrunBudget

open Finset Real
open WeightedMarkedCell (Method)
open VariableD9MarkerBanks (cell)
open WeightedFirstMarkedData (Column)
open AdaptiveD9RepricedCells (Valid withPower methodPowers)
open AdaptiveD9VariableMarked (normWord)
open private upperRoot_spec from OppermannP2.Analytic.BrunBudget

set_option Elab.async false
set_option maxHeartbeats 0

private theorem root_le {x B : ℕ} (square : x ≤ B^2) : upperRoot x ≤ B := by
  have bound := Nat.le_of_lt_succ
    (Nat.sqrt_lt'.mpr (square.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide))))
  unfold upperRoot at ⊢
  dsimp only
  split_ifs with under
  · have less : x.sqrt < B := by
      by_contra! reverse
      exact (not_lt_of_ge (square.trans (Nat.pow_le_pow_left reverse 2))) under
    exact Nat.succ_le_iff.mpr less
  · exact bound

private theorem rootMono {x y : ℕ} (h : x ≤ y) : upperRoot x ≤ upperRoot y :=
  root_le (h.trans (upperRoot_spec y))

private theorem ceilDivMono {x y : ℕ} (h : x ≤ y) (d : ℕ) : ceilDiv x d ≤ ceilDiv y d :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h _) _)

private theorem productWord_mono {a b A B : ℕ} (first : a ≤ A) (second : b ≤ B) :
    productWord a b ≤ productWord A B := ceilDivMono (Nat.mul_le_mul first second) unit

private theorem fixedProductMono (c : ℕ) {x y : ℕ} (h : x ≤ y) :
    productWord c x ≤ productWord c y := productWord_mono le_rfl h

private theorem fixedScaleMono (c d : ℕ) {x y : ℕ} (h : x ≤ y) :
    scaleWord x c d ≤ scaleWord y c d := ceilDivMono (Nat.mul_le_mul_right c h) d

private theorem rootNormMono {d p n D P N : ℕ} (hd : d ≤ D) (hp : p ≤ P) (hn : n ≤ N) :
    upperRoot (d^2+p^2+n^2) ≤ upperRoot (D^2+P^2+N^2) :=
  rootMono (Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_left hd 2)
    (Nat.pow_le_pow_left hp 2)) (Nat.pow_le_pow_left hn 2))

private theorem rectangleWord_le {w W : Powers} (hd : w.diagonal ≤ W.diagonal)
    (hp : w.positive ≤ W.positive) (hn : w.negative ≤ W.negative)
    (hl : w.lengthRatio ≤ W.lengthRatio) (α β : ℕ) :
    rectangleWord w α β ≤ rectangleWord W α β := by
  unfold rectangleWord
  apply productWord_mono (rootMono (Nat.mul_le_mul_right _ (Nat.add_le_add_left hl _)))
  exact rootNormMono (fixedScaleMono _ _ hd)
    (fixedScaleMono _ _ (fixedProductMono _ hp)) (fixedScaleMono _ _ (fixedProductMono _ hn))

private theorem d6Word_le {w W : Powers} (hd : w.diagonal ≤ W.diagonal)
    (hp : w.positive ≤ W.positive) (hn : w.negative ≤ W.negative) (density m b : ℕ) :
    WeightedD6Budget.word w density m b ≤ WeightedD6Budget.word W density m b := by
  unfold WeightedD6Budget.word
  exact fixedScaleMono _ _ (fixedProductMono _ (Nat.add_le_add
    (Nat.add_le_add (fixedScaleMono _ _ hd) (fixedProductMono _ (fixedScaleMono _ _ hp)))
    (fixedProductMono _ (fixedScaleMono _ _ hn))))

private theorem d7Word_le {w W : Powers} (hd : w.diagonal ≤ W.diagonal)
    (hp : w.positive ≤ W.positive) (hn : w.negative ≤ W.negative)
    (hl : w.lengthRatio ≤ W.lengthRatio) (α β ρ σ : ℕ) :
    WeightedBrunBudget.word w α β ρ σ ≤ WeightedBrunBudget.word W α β ρ σ := by
  unfold WeightedBrunBudget.word markedRectangleWord
  exact fixedScaleMono _ _ (fixedProductMono _ (rectangleWord_le hd hp hn hl _ _))

private theorem powerWord_mono {m : ℤ} {d a b : ℕ} (hd : 0 < d) (h : a ≤ b)
    (valid : PowerWord m d a) : PowerWord m d b := by
  apply PowerWord.of_value hd ((powerWord_sound hd valid).trans ?_)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem powerWord_le_of_least {e m : ℤ} {a b : ℕ} (smaller : e ≤ m)
    (least : ¬ PowerWord e 32 (a-1)) (upper : PowerWord m 32 b) : a ≤ b := by
  by_contra! contradiction
  have monotone : binaryPower ((e:ℝ)/32) ≤ binaryPower ((m:ℝ)/32) := by
    unfold binaryPower
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_div_of_nonneg_right (by exact_mod_cast smaller) (by norm_num))
  have bValid : PowerWord e 32 b := PowerWord.of_value (by decide)
    (monotone.trans (powerWord_sound (by decide) upper))
  exact least (powerWord_mono (by decide) (show b ≤ a-1 by omega) bValid)

private theorem powerInput_le {power : ℤ→ℕ} (least : ∀ m, ¬ PowerWord m 32 (power m-1))
    {e m : ℤ} {k d w : ℕ} (hk : 0 < k) (norm : d*k=32) (height : e ≤ m)
    (valid : PowerWord m d w) : power (e*k) ≤ w := by
  apply powerWord_le_of_least (mul_le_mul_of_nonneg_right height (by positivity : (0:ℤ)≤k)) (least _)
  rw [←norm]
  exact (PowerWord.rebase hk).mpr valid

private theorem methodPowers_le {power : ℤ→ℕ} (least : ∀ m, ¬ PowerWord m 32 (power m-1))
    {a₀ a p t j : ℕ} (height : a₀ ≤ a) {w : Powers} (valid : ValidPowers p t j a₀ w) :
    let v := methodPowers power p t j a
    v.diagonal ≤ w.diagonal ∧ v.positive ≤ w.positive ∧
      v.negative ≤ w.negative ∧ v.lengthRatio ≤ w.lengthRatio := by
  obtain ⟨d,pw,n,l⟩ := valid
  unfold methodPowers
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · exact powerInput_le least (d:=8) (k:=4) (by decide) (by decide)
      (by unfold diagonalNumerator; omega) d
  · exact powerWord_le_of_least (by unfold positiveNumerator; omega) (least _) pw
  · exact powerWord_le_of_least (by unfold negativeNumerator; omega) (least _) n
  · exact powerInput_le least (d:=1) (k:=32) (by decide) (by decide) le_rfl l

theorem withPower_word_le {power : ℤ→ℕ} (least : ∀ m, ¬ PowerWord m 32 (power m-1))
    {a₀ a i r : ℕ} (height : a₀ ≤ a) {method : Method} (valid : Valid a₀ i r method) (ρ : ℕ) :
    (withPower power a i r method).word i r ρ ≤ method.word i r ρ := by
  cases method with
  | early => exact le_rfl
  | direct lin quad =>
    have hm : WeightedMarkedD5.exponentNumerator a i r ≤ WeightedMarkedD5.exponentNumerator a₀ i r := by
      unfold WeightedMarkedD5.exponentNumerator
      omega
    have d := powerInput_le least (d:=8) (k:=4) (by decide) (by decide) hm valid.1
    have q := powerInput_le least (d:=4) (k:=8) (by decide) (by decide) hm valid.2
    unfold withPower Method.word WeightedMarkedD5.word
    exact fixedProductMono _ (min_le_min d (fixedScaleMono _ _ q))
  | completeModulus w =>
    obtain ⟨d,p,n,_⟩ := methodPowers_le least height valid
    exact d6Word_le d p n _ _ _
  | completePrime w =>
    obtain ⟨d,p,n,_⟩ := methodPowers_le least height valid
    exact d6Word_le d p n _ _ _
  | truncateModulus j w =>
    obtain ⟨d,p,n,l⟩ := methodPowers_le least height valid.2
    exact d7Word_le d p n l _ _ _ _
  | truncatePrime j lag w =>
    obtain ⟨d,p,n,l⟩ := methodPowers_le least height valid.2.2.1
    exact d7Word_le d p n l _ _ _ _

def anchorSpatial (Z : ℕ) (col : Column) : ℕ :=
  ∑ r∈range col.modulusEnd, productWord (normWord Z) (cell col r).proposed

theorem spatialSum_le_anchor_of_cells {Z a₀ a i : ℕ} {col : Column}
    (checked : ∀ r : Fin col.modulusEnd, Valid a₀ i r (cell col r).method ∧
      (cell col r).method.word i r (cell col r).density=(cell col r).proposed)
    {power : ℤ→ℕ} (least : ∀ m, ¬ PowerWord m 32 (power m-1)) (height : a₀ ≤ a) :
    spatialSum power Z a i col ≤ anchorSpatial Z col := by
  apply sum_le_sum
  intro r hr
  obtain ⟨valid,word⟩ := checked ⟨r,mem_range.mp hr⟩
  dsimp only [Fin.val_mk] at valid word
  rw [←word]
  exact fixedProductMono _ (withPower_word_le least height valid _)

theorem spatialSum_le_anchor {Z a₀ a i : ℕ} (bank : AdaptiveD9CompactMarkerBank.AtCutoff.Bank Z)
    {col : Column} (check : AdaptiveD9CompactMarkerBank.AtCutoff.Checked bank a₀ i col)
    {power : ℤ→ℕ} (least : ∀ m, ¬ PowerWord m 32 (power m-1)) (height : a₀ ≤ a) :
    spatialSum power Z a i col ≤ anchorSpatial Z col :=
  spatialSum_le_anchor_of_cells (fun r => (check.2.2.2 r).2) least height

theorem packedPowerWord_least {tape bits count : ℕ} {lo : ℤ}
    (checked : ∀ i : Fin count, PackedPowerCondition tape bits lo i.val) (m : ℤ) :
    ¬ PowerWord m 32 (packedPowerWord tape bits count lo m-1) := by
  let i := (m-lo).toNat
  let w := packedPowerAt tape bits i
  change ¬ PowerWord m 32 ((if lo ≤ m ∧ i < count then
    if w = 0 then exactPower32 m else w else exactPower32 m)-1)
  split_ifs with fit zero
  · exact (exactPower32_tight m).2.2
  · have address : lo+(i:ℤ)=m := by unfold i; omega
    have proof : w=0 ∨ (PowerWord (lo+i) 32 w ∧ ¬ PowerWord (lo+i) 32 (w-1)) := checked ⟨i,fit.2⟩
    rw [address] at proof
    exact (proof.resolve_left zero).2
  · exact (exactPower32_tight m).2.2

#print axioms withPower_word_le
#print axioms spatialSum_le_anchor
#print axioms packedPowerWord_least

end OppermannP2.BrunBudget
