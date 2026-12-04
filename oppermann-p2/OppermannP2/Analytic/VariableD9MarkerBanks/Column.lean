import OppermannP2.Analytic.VariableD9MarkerBanks.Basic
import OppermannP2.Analytic.AdaptiveD9VariableMarked

/-! A marker column combines the appropriate cutoff's signed errors, its
ordinary and deficit support, and full or clipped D5–D7 rectangles. -/

namespace OppermannP2.VariableD9MarkerBanks

open Finset LegendreP2 BrunBudget
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open AdaptiveD9SharpMass (StrongTheta)
open AdaptiveD9VariableMarked (MarkerBound harmonicWord spatialWord)
open AdaptiveD9VariableOrders.Marker (width orders)
open HalfTable.Packed (read)
open AdaptiveSecondRectangle (modulusBin)
open AdaptiveD9RepricedCells (Valid)
open WeightedFirstMarked (basicWord)
open WeightedFirstMarkedData (Column Cell)
open private bin_min from OppermannP2.Analytic.WeightedFirstMarked

noncomputable section

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

structure Banks where
  error : Lane width errorCoefficients errorKind errorSeed
  ordinary : ∀ k : Fin 15, Lane width ordinaryCoefficients profileKind (ordinarySeed (k.val+1))
  fullTwo : Lane width strongCoefficients profileKind (strongSeed width 2)
  fullThree : Lane 509 strongCoefficients profileKind (strongSeed 509 3)

private theorem bin_unit (root : ThetaRoot) {Z : ℕ} (zlo : 190 ≤ Z) (zhi : Z ≤ 215) (j r : ℕ) :
    ((modulusBin (AdaptiveReplay.rows orders Z) j r).card:ℝ) ≤ value unit*((2^r:ℕ):ℝ) := by
  let br := brackets root zlo zhi
  have box := AdaptivePairDensity.box (fun _ hd => (AdaptivePairAxis.smooth_moduli br true j hd).1) r
  have count := card_le_card box
  rw [Nat.card_Ico,show 2*(2:ℕ)^r-2^r=2^r by omega] at count
  rw [show value unit = 1 by norm_num [value,unit],one_mul]
  exact_mod_cast count

private theorem bin_basic (root : ThetaRoot) {Z : ℕ} (zlo : 190 ≤ Z) (zhi : Z ≤ 215) (j r : ℕ) :
    ((modulusBin (AdaptiveReplay.rows orders Z) j r).card:ℝ) ≤ value (basicWord r)*((2^r:ℕ):ℝ) := by
  unfold basicWord
  split_ifs with hr
  · have bounded := AdaptivePairD6Support.squarefree_count (j:=j) (brackets root zlo zhi) true hr
    have rounded : (0.623:ℝ) ≤ value (fractionWord 623 1000) := by
      simpa only [Nat.cast_ofNat,show (0.623:ℝ)=623/1000 by norm_num] using fractionWord_sound 623 1000 (by decide)
    exact bounded.trans (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_right rounded (by positivity : (0:ℝ) ≤ 2^r))
  · exact bin_unit root zlo zhi j r

def densityWord (bank : Banks) (Z j B r : ℕ) : ℕ :=
  let k := B-r
  if h : 1 ≤ k ∧ k ≤ 15 then
    let row := bank.ordinary ⟨k-1, by omega⟩
    let ordinary := min (basicWord r) (read (row.words Z) true j)
    if k=2 then min ordinary (read (bank.fullTwo.words Z) true j <<< 8)
    else if k=3 ∧ j<509 then min ordinary (read (bank.fullThree.words Z) true j <<< 12)
    else ordinary
  else basicWord r

theorem density (root : ThetaRoot) (bank : Banks) {Z j B r : ℕ} (zlo : 190 ≤ Z) (zhi : Z ≤ 215)
    (fit : j < width) (level : j ≤ 4*B) (hr : r < B) :
    ((modulusBin (AdaptiveReplay.rows orders Z) j r).card:ℝ) ≤ value (densityWord bank Z j B r)*((2^r:ℕ):ℝ) := by
  let k := B-r
  let br := brackets root zlo zhi
  have base := bin_basic root zlo zhi j r
  have ks : B-k=r := by unfold k; omega
  by_cases live : 1 ≤ k ∧ k ≤ 15
  · let t : Fin 15 := ⟨k-1, by omega⟩
    let row := bank.ordinary t
    have idx : t.val+1=k := by dsimp [t]; omega
    have kk : t.val+1 ≤ B := by rw [idx]; exact Nat.sub_le ..
    have support := ordinary_support root row zlo zhi (Nat.succ_pos _) (Nat.succ_le_of_lt t.isLt) fit true
    let price (w r : ℕ) := ((modulusBin (AdaptiveReplay.rows orders Z) j r).card:ℝ) ≤
      value w*((2^r:ℕ):ℝ)
    have o0 : price (read (row.words Z) true j) (B-(t.val+1)) :=
      AdaptiveLaneDensity.of_profile (fun _ h => (HalfTable.mem_quarterPrefix.mp h).1)
        br true kk level _ support
    have tailIndex := (congrArg (B-·) idx).trans ks
    have o := Eq.mp (congrArg (price (read (row.words Z) true j)) tailIndex) o0
    have basic := bin_min base o
    unfold densityWord
    rw [dite_eq_left live]
    by_cases two : k=2
    · rw [ite_eq_left two]
      have h := AdaptivePairDensity.deficit br true true (show 2 ≤ B by omega) level _
        (strong2_support root bank.fullTwo zlo zhi fit true)
      have e : B-2 = r := by omega
      rw [e] at h
      exact bin_min basic h
    · rw [ite_eq_right two]
      by_cases three : k=3 ∧ j<509
      · rw [ite_eq_left three]
        have h := AdaptivePairDensity.deficit br true true (show 3 ≤ B by omega) level _
          (strong3_support root bank.fullThree zlo zhi three.2 true)
        have e : B-3 = r := by omega
        rw [e] at h
        exact bin_min basic h
      · rw [ite_eq_right three]
        exact basic
  · unfold densityWord
    rw [dite_eq_right live]
    exact base

def cell (col : Column) (r : ℕ) : Cell :=
  if r < col.early then ⟨unit,.early,1⟩ else col.cells[r-col.early]?.getD ⟨unit,.early,1⟩

def proposedDensity (bank : Banks) (Z : ℕ) (col : Column) (r : ℕ) : ℕ :=
  if r < col.early then unit else densityWord bank Z col.level col.modulusEnd r

def Checked (bank : Banks) (a Z i : ℕ) (col : Column) : Prop :=
  col.level < width ∧ col.level ≤ 4*col.modulusEnd ∧ 2 ≤ col.modulusEnd ∧
    ∀ r : Fin col.modulusEnd,
      (cell col r).density = proposedDensity bank Z col r ∧ Valid a i r (cell col r).method ∧
      (cell col r).method.word i r (cell col r).density = (cell col r).proposed

instance (bank : Banks) (a Z i : ℕ) (col : Column) : Decidable (Checked bank a Z i col) := by
  unfold Checked
  infer_instance

def word (bank : Banks) (Z Y i : ℕ) (col : Column) : ℕ :=
  harmonicWord Z Y i (read (bank.error.words Z) true col.level ⌈/⌉ 32) +
    spatialWord Z Y i col.modulusEnd (fun r => (cell col r).proposed)

set_option exponentiation.threshold 10000 in
theorem marker (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta) (bank : Banks)
    {n A a Z Y i : ℕ} (hn : 40001 ≤ n) (hA : A=n^2 ∨ A=n*(n+1)) (height : 2^a ≤ (n^2+2*n)^4)
    (amin : 1956 ≤ a) (zlo : 190 ≤ Z) (zhi : Z ≤ 215) (zy : Z < Y)
    (hi : i ∈ Icc (Z/4) ((Y-1)/4)) (iCap : i ≤ 4096) (col : Column)
    (verified : Checked bank a Z i col) : MarkerBound Z Y n A i (word bank Z Y i col) := by
  obtain ⟨fit,level,modulusSize,cells⟩ := verified
  have br := brackets root zlo zhi
  have estimate := AdaptiveD9VariableMarked.spatial theta hn zlo zy hi level modulusSize br
    (fun r => (cell col r).proposed) (fun r hr => by
      obtain ⟨dens,legal,rounded⟩ := cells ⟨r,hr⟩
      dsimp only at dens legal rounded
      rw [←rounded]
      apply AdaptiveD9VariableMarkGeometry.cell_sound theta (by omega) hA height amin zlo zy hi iCap br _ _ legal
      rw [dens]
      unfold proposedDensity
      split_ifs
      · exact bin_unit root zlo zhi col.level r
      · exact density root bank zlo zhi fit level hr)
  have relative := harmonic root bank.error zlo zhi fit true
  simp only [AdaptiveBracket.direction,ite_true,one_mul] at relative
  exact AdaptiveD9VariableMarked.cofactor root strong zlo zy hi br relative estimate

#print axioms marker

end
end OppermannP2.VariableD9MarkerBanks
