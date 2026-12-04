import OppermannP2.Analytic.AdaptiveD9BandSeparatedColumn

namespace OppermannP2.BrunBudget

open Finset
open WeightedFirstMarkedData (Column)
open WeightedMarkedCell (Method)
open VariableD9MarkerBanks (cell)
open AdaptiveD9VariableMarked (normWord)
open AdaptiveD9RepricedCells (Valid withPower)
open AdaptiveD9CompactMarkerBank.Extended (separatedWord)
open AdaptiveD9VariableMarkGeometry (wordWithLagModes)
open WeightedMarkedRectangle (primeWord modulusWord d7PrimeWord squarefreePositiveWord squarefreeNegativeWord
  selbergPositiveWord selbergNegativeWord)
open private wordWithTighterLag from OppermannP2.Analytic.D9MarkedLagWords
open private methodPowers_le d7Word_le fixedScaleMono fixedProductMono
  from OppermannP2.Analytic.AdaptiveD9BandPriceMonotone
open private prime_density_cap modulus_density_cap outer_cap d7_length_cap d7_slack_cap
  from OppermannP2.Analytic.AdaptiveD9BandMarkerSlack

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem separatedWord_le {power : ℤ→ℕ} (least : ∀ m, ¬ PowerWord m 32 (power m-1))
    {a₀ a i r : ℕ} (height : a₀ ≤ a) {shape : Method} (valid : Valid a₀ i r shape) (density : ℕ) :
    separatedWord i r density (withPower power a i r shape) ≤ separatedWord i r density shape := by
  cases shape with
  | early => exact le_rfl
  | direct l q =>
    simpa only [withPower, separatedWord,wordWithLagModes,ite_true,wordWithTighterLag] using
      withPower_word_le least height valid density
  | completeModulus w =>
    simpa only [withPower,separatedWord,wordWithLagModes,ite_true,wordWithTighterLag] using
      withPower_word_le least height valid density
  | completePrime w =>
    simpa only [withPower,separatedWord,wordWithLagModes,ite_true,wordWithTighterLag] using
      withPower_word_le least height valid density
  | truncateModulus j w =>
    obtain ⟨d,p,n,l⟩ := methodPowers_le least height valid.2
    simp only [withPower,separatedWord,wordWithLagModes,ite_true,wordWithTighterLag,
      WeightedBrunBudget.modeWord,WeightedBrunBudget.word_shifted,Bool.true_or]
    exact fixedScaleMono 973 1000 (d7Word_le d p n l (squarefreePositiveWord j)
      (squarefreeNegativeWord j) (modulusWord r density) (d7PrimeWord true i))
  | truncatePrime j lag w =>
    obtain ⟨d,p,n,l⟩ := methodPowers_le least height valid.2.2.1
    simp only [withPower,separatedWord,wordWithLagModes,ite_true,wordWithTighterLag,
      WeightedBrunBudget.modeWord,WeightedBrunBudget.word_shifted,Bool.true_or]
    exact fixedScaleMono 973 1000 (d7Word_le d p n l (selbergPositiveWord j)
      (selbergNegativeWord j) (d7PrimeWord true i) (modulusWord r density))

theorem spatialSeparated_le_anchor {Z a₀ a i : ℕ} {col : Column}
    (checked : ∀ r : Fin col.modulusEnd, Valid a₀ i r (cell col r).method ∧
      separatedWord i r (cell col r).density (cell col r).method=(cell col r).proposed)
    {power : ℤ→ℕ} (least : ∀ m, ¬ PowerWord m 32 (power m-1)) (height : a₀ ≤ a) :
    spatialSeparatedSum power Z a i col ≤ anchorSpatial Z col := by
  apply sum_le_sum
  intro r hr
  obtain ⟨valid,word⟩ := checked ⟨r,mem_range.mp hr⟩
  dsimp only [Fin.val_mk] at valid word
  rw [←word]
  exact fixedProductMono _ (separatedWord_le least height valid _)

private theorem d7_prime_cap {i : ℕ} (bound : 48 ≤ i) : d7PrimeWord true i ≤ unit/32 := by
  unfold d7PrimeWord
  simp only [ite_true]
  unfold fractionWord
  apply (ceilDiv_le_iff_le_mul (show 0<690000*i by omega)).mpr
  calc
    _ ≤ (unit/32)*(690000*48) := by decide
    _ ≤ (unit/32)*(690000*i) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bound)
    _ = _ := Nat.mul_comm .. 

open private factorWord factorWord_sound from OppermannP2.Analytic.WeightedBrunSelbergRectangle
open private positiveFactorSquarefree negativeFactorSquarefree positiveFactorSquarefree_nonnegative
  negativeFactorSquarefree_nonnegative from OppermannP2.Analytic.WeightedBrunSquarefreeRectangle
open private positive_nonnegative negative_nonnegative from OppermannP2.Analytic.WeightedBrunSelbergRectangle

private theorem factorWord_mono {a b : ℚ} (positive : 0≤a) (bound : a≤b) :
    factorWord a≤factorWord b := by
  unfold factorWord fractionWord
  apply (ceilDiv_le_iff_le_mul a.den_pos).mpr
  have measure : (a:ℝ)≤value (factorWord b) :=
    (Rat.cast_le.mpr bound).trans (factorWord_sound (positive.trans bound))
  have numerator : (a.num.toNat:ℝ)=(a.num:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr positive)
  rw [Rat.cast_def,←numerator] at measure
  unfold value at measure
  have enlarged := (div_le_div_iff₀ (by positivity : (0:ℝ) < a.den) (by positivity : (0:ℝ) < unit)).mp measure
  rw [mul_comm (factorWord b:ℝ)] at enlarged
  change a.num.toNat*unit ≤ a.den*factorWord b
  exact_mod_cast enlarged

private theorem lag_caps (j : ℕ) (upper : j≤4096) :
    squarefreePositiveWord j ≤ ordinaryPositiveWord ∧ squarefreeNegativeWord j ≤ ordinaryNegativeWord ∧
    selbergPositiveWord j ≤ ordinaryPositiveWord ∧ selbergNegativeWord j ≤ ordinaryNegativeWord := by
  have plus : factorWord (4/15)=ordinaryPositiveWord := by decide +kernel
  have minus : factorWord (4/3)=ordinaryNegativeWord := by decide +kernel
  rw [←plus,←minus]
  refine ⟨factorWord_mono (positiveFactorSquarefree_nonnegative j) (min_le_left ..),
    factorWord_mono (negativeFactorSquarefree_nonnegative j) (min_le_left ..), ?_, ?_⟩
  · by_cases zero : j=0
    · subst j
      decide +kernel
    · have inequality := (BrunLag.comparison_at (by omega : 1≤j) upper).2.2.1
      exact factorWord_mono (positive_nonnegative j) (inequality.trans (min_le_left ..))
  · by_cases zero : j=0
    · subst j
      decide +kernel
    · have inequality := (BrunLag.comparison_at (by omega : 1≤j) upper).2.2.2
      exact factorWord_mono (negative_nonnegative j) (inequality.trans (min_le_left ..))

theorem separatedCellSlack_cap {power : ℤ→ℕ} (least : ∀ m, ¬ PowerWord m 32 (power m-1))
    {a i r density : ℕ} (lo : 48 ≤ i) (hi : i ≤ 4096) (range : r ≤ 4096)
    (cap : density≤unit) {shape : Method} (valid : Valid a i r shape) :
    separatedCellSlack power i r density shape ≤ 20 := by
  have qp := d7_prime_cap lo
  have dp := modulus_density_cap r cap
  have outer := outer_cap dp qp
  have outer' : upperRoot (productWord (d7PrimeWord true i) (modulusWord r density)*unit) ≤ 3*(unit/16) := by
    rw [show productWord (d7PrimeWord true i) (modulusWord r density)=productWord (modulusWord r density) (d7PrimeWord true i) by
      unfold productWord; rw [Nat.mul_comm]]
    exact outer
  cases shape with
  | early => exact (markedCellSlack_tight least lo cap valid).trans (by norm_num)
  | direct l q => exact (markedCellSlack_tight least lo cap valid).trans (by norm_num)
  | completeModulus words => exact (markedCellSlack_tight least lo cap valid).trans (by norm_num)
  | completePrime words => exact (markedCellSlack_tight least lo cap valid).trans (by norm_num)
  | truncateModulus j words =>
    have caps := lag_caps j (valid.1.trans range)
    have room := d7_slack_cap (d7_length_cap least valid.1) caps.1 caps.2.1 outer
    unfold separatedCellSlack
    linarith only [room]
  | truncatePrime j lag words =>
    have caps := lag_caps j (valid.2.1.trans hi)
    have room := d7_slack_cap (d7_length_cap least valid.2.1) caps.2.2.1 caps.2.2.2 outer'
    unfold separatedCellSlack
    linarith only [room]

theorem columnSeparatedSlack_bound {power : ℤ→ℕ} (least : ∀ m, ¬ PowerWord m 32 (power m-1))
    {Z a i error : ℕ} (lo : 48 ≤ i) (hi : i ≤ 4096) (col : Column) (size : col.modulusEnd ≤ 4096)
    (density : ∀ r ∈ range col.modulusEnd, (cell col r).density≤unit)
    (shape : ∀ r ∈ range col.modulusEnd, Valid a i r (cell col r).method)
    {N E Y : ℝ} (np : 0≤N) (norm : (normWord Z:ℝ)/unit≤N)
    (err : ((unit+error:ℕ):ℝ)/unit≤E) (within : ((max Z (4*i):ℕ):ℝ)≤Y) :
    columnSeparatedSlack power Z i error col Y ≤ Y*((N*20)*((col.modulusEnd-col.early:ℕ):ℝ)+col.modulusEnd+E+3) := by
  let U : ℝ := ((max Z (4*i):ℕ):ℝ)
  let W : ℝ := (N*20)*((col.modulusEnd-col.early:ℕ):ℝ)+col.modulusEnd
  have a : 0≤W := by unfold W; positivity
  have up : 0≤U := by unfold U; positivity
  have yp : 0≤Y := up.trans within
  let rows := range col.modulusEnd
  have at_cell (r : ℕ) (hr : r∈rows) :
      ((normWord Z:ℝ)/unit)*separatedCellSlack power i r (cell col r).density (cell col r).method ≤
        if col.early≤r then N*20 else 0 := by
    by_cases stored : col.early≤r
    · rw [ite_eq_left stored]
      have cap := separatedCellSlack_cap least lo hi ((mem_range.mp hr).le.trans size)
        (density r hr) (shape r hr)
      exact (mul_le_mul_of_nonneg_left cap (by positivity)).trans
        (mul_le_mul_of_nonneg_right norm (by norm_num))
    · have default : (cell col r).method=.early := by
        unfold cell
        rw [ite_eq_left (by omega : r<col.early)]
      simp only [ite_eq_right stored,default,separatedCellSlack,markedCellSlack,mul_zero,le_refl]
  have remaining : rows.filter (fun r => col.early≤r)=Ico col.early col.modulusEnd := by
    ext r
    simp only [rows,mem_filter,mem_range,mem_Ico,and_comm]
  have spa : spatialSeparatedSlack power Z i col ≤ W := by
    unfold spatialSeparatedSlack W
    rw [sum_add_distrib]
    have costs : (∑ r ∈ rows, if col.early ≤ r then N*20 else 0) =
        (N*20)*((col.modulusEnd-col.early:ℕ):ℝ) := by
      rw [←sum_filter,remaining,sum_const,nsmul_eq_mul,Nat.card_Ico,mul_comm]
    change (∑ r ∈ rows, _) + (∑ _r ∈ rows, (1:ℝ)) ≤ _
    rw [sum_const,nsmul_eq_mul,mul_one,show rows.card=col.modulusEnd by simp [rows]]
    exact add_le_add ((sum_le_sum at_cell).trans_eq costs) le_rfl
  have wp := (mul_le_mul_of_nonneg_left spa (sub_nonneg.mpr within)).trans
    (mul_le_mul_of_nonneg_right (sub_le_self Y up) a)
  have ep := mul_le_mul_of_nonneg_left (add_le_add_left err 3) yp
  unfold columnSeparatedSlack
  dsimp only [U,W] at wp
  linarith only [wp,ep]

#print axioms separatedWord_le
#print axioms spatialSeparated_le_anchor
#print axioms columnSeparatedSlack_bound

end OppermannP2.BrunBudget
