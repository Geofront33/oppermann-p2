import OppermannP2.Analytic.AdaptiveD9RepricedHarmonic
import OppermannP2.Analytic.AdaptivePackedDeficitSlack3

/-! D5–D7 prices and wide-table support at a chosen Rosser level. -/

namespace OppermannP2.AdaptiveD9RepricedCells

open Finset Real BrunBudget WeightedMarkedRectangle
open WeightedMarkedCell (Method)
open AdaptiveD9RepricedHarmonic (marks weight same_marks_at)
open AdaptiveSecondRectangle (modulusBin modulus_box)
open HalfTable (quarterPrefix halfTableVolume)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open HalfTable.Packed (read)
open private WeightedFirstMarked.bin_unit WeightedFirstMarked.bin_basic from OppermannP2.Analytic.WeightedFirstMarked
open AdaptivePackedWidePlan (orders)
open private WeightedFirstMarked.bracket WeightedFirstMarked.bin_min from OppermannP2.Analytic.WeightedFirstMarked

noncomputable section

set_option exponentiation.threshold 10000

def capWord (Y i : ℕ) : ℕ := fractionWord (Y-max 190 (4*i)) Y
def markerCap (Y i : ℕ) : ℝ := ((Y-max 190 (4*i):ℕ):ℝ)/Y
def markerWeight (Y i p : ℕ) : ℝ := weight Y p/markerCap Y i

private theorem markerCap_pos_at {Y i : ℕ} (hy : 872 ≤ Y) (hi : i ∈ Ico 47 218) : 0 < markerCap Y i := by
  unfold markerCap
  have upper := (mem_Ico.mp hi).2
  exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))

private theorem markerCap_le_at {Y : ℕ} (hy : 872 ≤ Y) (i : ℕ) : markerCap Y i ≤ value (capWord Y i) :=
  fractionWord_sound (Y-max 190 (4*i)) Y (by omega)

private theorem markerWeight_abs_le {Y i p : ℕ} (hy : 872 ≤ Y) (hi : i ∈ Ico 47 218) (hp : p ∈ marks Y i) :
    |markerWeight Y i p| ≤ 1 := by
  obtain ⟨lower,upper⟩ := mem_Ico.mp hi
  have lo : 16 < FineD9.markedBitLo 190 i := by unfold FineD9.markedBitLo; omega
  have order : FineD9.markedBitLo 190 i ≤ FineD9.markedBitHi Y i := by
    unfold FineD9.markedBitLo FineD9.markedBitHi
    omega
  have top : (FineD9.markedBitHi Y i:ℝ) ≤ 4*(Y:ℝ) := by
    exact_mod_cast (min_le_left (4*Y) (16*(i+1)))
  have theUpper := FineD9.block_score lo order hp
  have yp : 0 < (Y:ℝ) := Nat.cast_pos.mpr (by omega)
  have nonnegative : 0≤weight Y p := by
    unfold weight
    exact sub_nonneg.mpr ((div_le_one yp).mpr (by linarith only [theUpper,top]))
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
  have cut : max 190 (4*i) ≤ Y := by omega
  unfold markerWeight
  rw [abs_div,abs_of_nonneg nonnegative,abs_of_pos (markerCap_pos_at hy hi)]
  apply (div_le_one (markerCap_pos_at hy hi)).mpr
  unfold markerCap weight
  rw [Nat.cast_sub cut]
  calc
    _ = ((Y:ℝ)-SievePointwise.score p)/(Y:ℝ) := by rw [sub_div,div_self yp.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (sub_le_sub_left lowerScore _) yp.le

private theorem markerCap_pos {Y i : ℕ} (hy : 955 ≤ Y) (hi : i ∈ Ico 47 218) :
    0 < markerCap Y i := markerCap_pos_at (by omega) hi

private theorem markerCap_le {Y : ℕ} (hy : 955 ≤ Y) (i : ℕ) : markerCap Y i ≤ value (capWord Y i) :=
  markerCap_le_at (by omega) i

def Valid (a i r : ℕ) : Method → Prop
  | .early => 43+2*(r+i)+2 ≤ 489
  | .direct lin quad => PowerWord (WeightedMarkedD5.exponentNumerator a i r) 8 lin ∧
      PowerWord (WeightedMarkedD5.exponentNumerator a i r) 4 quad
  | .completeModulus powers => ValidPowers r i r a powers
  | .completePrime powers => ValidPowers i r i a powers
  | .truncateModulus j powers => j ≤ r ∧ ValidPowers r i j a powers
  | .truncatePrime j lag powers => 1 ≤ j ∧ j ≤ i ∧ ValidPowers i r j a powers ∧ PowerWord (-(j:ℤ)) 8 lag

instance (a i r : ℕ) (m : Method) : Decidable (Valid a i r m) := by
  cases m <;> unfold Valid <;> infer_instance

theorem sound_at (theta : Theta4) {n A a Y i j r rho : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (hy : 872 ≤ Y) (hi : i ∈ Ico 47 218)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows)
    (count : ((modulusBin rows j r).card:ℝ) ≤ value rho*((2^r:ℕ):ℝ))
    (m : Method) (checked : Valid a i r m)
    (early : m = .early → 43+2*(r+i)+2 ≤ a/4) :
    |halfTentRectangle n A (modulusBin rows j r) (marks Y i)
      AdaptiveWindow.sign (markerWeight Y i)| / sqrt ((n:ℝ)^2+2*n) ≤ value (m.word i r rho) := by
  let P := marks Y i
  let D := modulusBin rows j r
  let w := markerWeight Y i
  let c := AdaptiveWindow.sign
  obtain ⟨lower,upper⟩ := mem_Ico.mp hi
  have old : i ∈ Icc 47 238 := mem_Icc.mpr ⟨lower,by omega⟩
  have pb : P ⊆ Ico (2^i) (2*2^i) := by
    unfold P
    rw [same_marks_at hy hi]
    exact WeightedMarkedBin.mark_box old
  have db := modulus_box brackets (j:=j) (r:=r)
  have pr : ∀ p ∈ P, p.Prime := by
    unfold P
    rw [same_marks_at hy hi]
    exact fun _ => WeightedMarkedBin.mark_prime old
  have sq : ∀ d ∈ D, Squarefree d := fun _ hd => WeightedMarkedBin.modulus_squarefree brackets hd
  have wu : ∀ p ∈ P, |w p| ≤ 1 := fun _ hp => markerWeight_abs_le hy hi hp
  have cu : ∀ d ∈ D, |c d| ≤ 1 := fun d _ => (AdaptiveWindow.abs_sign d).le
  cases m with
  | early =>
    have height' : (2:ℕ)^(4*(a/4)) ≤ (n^2+2*n)^4 :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4*(a/4) ≤ a)).trans height
    exact BrunLedger.early_modulus_cell hn (early rfl) height' D P c w db pb cu wu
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

theorem sound (theta : Theta4) {n A a Y i j r rho : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (amin : 1956 ≤ a) (hy : 955 ≤ Y) (hi : i ∈ Ico 47 218)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows)
    (count : ((modulusBin rows j r).card:ℝ) ≤ value rho*((2^r:ℕ):ℝ))
    (m : Method) (checked : Valid a i r m) :
    |halfTentRectangle n A (modulusBin rows j r) (marks Y i)
      AdaptiveWindow.sign (markerWeight Y i)| / sqrt ((n:ℝ)^2+2*n) ≤ value (m.word i r rho) := by
  apply sound_at theta hn hA height (by omega) hi brackets count m checked
  intro early
  subst m
  change 43+2*(r+i)+2 ≤ 489 at checked
  omega

open private AdaptiveSecondRectangle.modulus_facts from OppermannP2.Analytic.AdaptiveSecondRectangle

/-- The new marker weight still permits the same per-bit summation and
half-volume normalization. -/
theorem spatial (theta : Theta4) {n A Y i j q : ℕ} (hn : 1999 ≤ n)
    (hy : 955 ≤ Y) (hi : i ∈ Ico 47 218) (level : j ≤ 4*q) (hq : 2 ≤ q)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows) (cost : ℕ → ℕ)
    (bounds : ∀ r < q,
      |halfTentRectangle n A (modulusBin rows j r) (marks Y i) AdaptiveWindow.sign (markerWeight Y i)| /
        sqrt ((n:ℝ)^2+2*n) ≤ value (cost r)) :
    |halfTentRectangle n A (marks Y i) (AdaptiveWindow.moduli (rows true j)) (weight Y) AdaptiveWindow.sign|
      ≤ AdaptiveWords.profileValue (AdaptiveMarkedSpatial.spatialWord (capWord Y i) q cost) * halfTableVolume n 190 := by
  apply AdaptiveMarkedSpatial.spatial_of_cells theta hn _ _ _ _ (markerCap_pos hy hi) (markerCap_le hy i)
  · intro d hd
    have h := AdaptiveSecondRectangle.modulus_facts brackets level hq hd
    exact (Nat.log2_lt h.1.ne_zero).mpr h.2
  · exact bounds

/-- Apply the strongest available support profile (ordinary, slack two,
or slack three) at the chosen lane level. -/
noncomputable def densityWord (j B r : ℕ) : ℕ :=
  let slack := B-r
  let base := WeightedFirstMarked.basicWord r
  if slack ≤ 15 then
    let ordinary := min base (read (AdaptivePackedWideProfile.table slack) true j)
    if slack = 2 then min ordinary (read AdaptivePackedWideDeficit.row190 true j <<< 8)
    else if slack = 3 ∧ j < 509 then min ordinary (read AdaptivePackedDeficitSlack3.row190 true j <<< 12)
    else ordinary
  else base

theorem density (root : ThetaRoot) {j B r : ℕ} (fit : j < 833)
    (q : 2 ≤ B) (level : j ≤ 4*B) (hr : r < B) :
    ((modulusBin (AdaptiveReplay.rows orders 190) j r).card:ℝ) ≤
      value (densityWord j B r)*((2^r:ℕ):ℝ) := by
  let k := B-r
  have base := WeightedFirstMarked.bin_basic root j r
  by_cases close : k ≤ 15
  · have hk : k ∈ Icc 1 15 := mem_Icc.mpr ⟨by dsimp [k]; omega,close⟩
    have ordinary := AdaptiveLaneDensity.of_profile
      (fun _ (hp : _ ∈ quarterPrefix 190) => (HalfTable.mem_quarterPrefix.mp hp).1)
      (WeightedFirstMarked.bracket root) true (B:=B) (Nat.sub_le _ _) level _
      (AdaptivePackedWideProfile.support root hk true fit)
    have swap : B-k = r := by dsimp [k]; omega
    rw [swap] at ordinary
    have baseOrd := WeightedFirstMarked.bin_min base ordinary
    unfold densityWord
    rw [ite_eq_left close]
    by_cases two : k = 2
    · have strong := AdaptivePackedWideDeficit.density root true fit q level
      have e : B-2=r := by dsimp [k] at two; omega
      rw [e] at strong
      rw [ite_eq_left two]
      exact WeightedFirstMarked.bin_min baseOrd strong
    · rw [ite_eq_right two]
      by_cases three : k = 3 ∧ j < 509
      · have big : 3 ≤ B := by have h := three.1; dsimp [k] at h; omega
        have strong := AdaptivePackedDeficitSlack3.density root true three.2 big level
        have e : B-3=r := by have h := three.1; dsimp [k] at h; omega
        rw [e] at strong
        rw [ite_eq_left three]
        exact WeightedFirstMarked.bin_min baseOrd strong
      · rw [ite_eq_right three]
        exact baseOrd
  · unfold densityWord
    rw [ite_eq_right close]
    exact base

end
end OppermannP2.AdaptiveD9RepricedCells
