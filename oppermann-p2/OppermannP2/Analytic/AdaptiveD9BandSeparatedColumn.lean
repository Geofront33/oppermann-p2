import OppermannP2.Analytic.AdaptiveD9ExtendedFastMarkerAnchor
import OppermannP2.Analytic.AdaptiveD9BandSeparatedModel
import OppermannP2.Analytic.AdaptiveD9CompactMarkerExtendedBank
import OppermannP2.Analytic.AdaptiveD9VariableMarkLag
import OppermannP2.Analytic.AdaptiveD9ExtendedFastMarker
import OppermannP2.Analytic.AdaptiveD9BandColumnSlack

namespace OppermannP2.AdaptiveD9CompactMarkerBank.Extended

open Finset BrunBudget
open WeightedFirstMarkedData (Column)
open VariableD9MarkerBanks (cell)
open AdaptiveD9RepricedCells (Valid withPower withPower_sound)
open AdaptiveD9VariableMarked (MarkerBound spatialWord)
open AdaptiveD9VariableMarkGeometry (wordWithLagModes)
open private br from OppermannP2.Analytic.AdaptiveD9CompactMarkerExtendedBank
open private FastValid fastValid_sound from OppermannP2.Analytic.AdaptiveD9ExtendedFastMarker

set_option Elab.async false
set_option maxHeartbeats 0

def separatedWord (i r rho : ℕ) (shape : WeightedMarkedCell.Method) : ℕ :=
  wordWithLagModes true true true i r rho shape

def SeparatedChecked {Z : ℕ} (bank : Bank Z) (a i : ℕ) (col : Column) : Prop :=
  col.level<1001 ∧ col.level≤4*col.modulusEnd ∧ 2≤col.modulusEnd ∧
  ∀ r : Fin col.modulusEnd,
    (cell col r).density=densityWord bank col r ∧ Valid a i r (cell col r).method ∧
      separatedWord i r (cell col r).density (cell col r).method=(cell col r).proposed

def FastSeparatedChecked {Z : ℕ} (bank : Bank Z) (a i : ℕ) (col : Column) : Prop :=
  col.level<1001 ∧ col.level≤4*col.modulusEnd ∧ 2≤col.modulusEnd ∧
  ∀ r : Fin col.modulusEnd,
    (cell col r).density=densityWord bank col r ∧ FastValid a i r (cell col r).method ∧
      separatedWord i r (cell col r).density (cell col r).method=(cell col r).proposed

instance {Z : ℕ} (bank : Bank Z) (a i : ℕ) (col : Column) : Decidable (FastSeparatedChecked bank a i col) := by
  unfold FastSeparatedChecked
  infer_instance

theorem FastSeparatedChecked.sound {Z : ℕ} {bank : Bank Z} {a i : ℕ} {col : Column}
    (checked : FastSeparatedChecked bank a i col) : SeparatedChecked bank a i col := by
  obtain ⟨fit,level,size,cells⟩ := checked
  exact ⟨fit,level,size,fun r => ⟨(cells r).1,fastValid_sound (cells r).2.1,(cells r).2.2⟩⟩

def bandMarkWordSeparated {Z : ℕ} (bank : Bank Z) (power : ℤ → ℕ)
    (a Y i : ℕ) (col : Column) : ℕ :=
  AdaptiveD9IntegratedMarker.harmonic Z Y i (relativeWord bank col.level)+
    spatialWord Z Y i col.modulusEnd
      (fun r => separatedWord i r (cell col r).density (withPower power a i r (cell col r).method))

theorem band_marker_separated {Z : ℕ} (bank : Bank Z) {power : ℤ → ℕ}
    (powers : ∀ m, PowerWord m 32 (power m)) {n A a₀ a Y i : ℕ}
    (hn : 40001 ≤ n) (hA : A=n^2 ∨ A=n*(n+1)) (height : 2^a ≤ (n^2+2*n)^4)
    (amin : 1956 ≤ a) (zy : Z < Y) (hi : i ∈ Icc (Z/4) ((Y-1)/4)) (iCap : i ≤ 4096)
    (col : Column) (verified : SeparatedChecked bank a₀ i col) :
    MarkerBound Z Y n A i (bandMarkWordSeparated bank power a Y i col) := by
  obtain ⟨fit,level,size,cells⟩ := verified
  have zlo : 190 ≤ Z := (by decide : 190 ≤ 215).trans bank.cutoff.1
  let read := fun r => separatedWord i r (cell col r).density (withPower power a i r (cell col r).method)
  have spatial := AdaptiveD9VariableMarked.spatial CompactThetaCount.theta4 hn zlo zy hi level size (br bank) read
    (fun r hr => by
      obtain ⟨dens,legal,_⟩ := cells ⟨r,hr⟩
      dsimp only [Fin.val_mk] at dens legal
      unfold read separatedWord
      apply AdaptiveD9VariableMarkGeometry.cell_sound_with_lag_modes true true true CompactThetaCount.theta4
        (by omega) hA height amin zlo zy hi iCap (br bank) _ _ (withPower_sound powers legal)
      rw [dens]
      exact density bank col fit level r)
  exact AdaptiveD9IntegratedMarker.cofactor zlo zy hi (br bank) (relative bank fit) spatial

#print axioms FastSeparatedChecked.sound
#print axioms band_marker_separated

end OppermannP2.AdaptiveD9CompactMarkerBank.Extended

/-! Assemble the cell envelopes into a cleared column with the separated D7 lag words. -/

namespace OppermannP2.BrunBudget

open Finset Real
open WeightedFirstMarkedData (Column)
open VariableD9MarkerBanks (cell)
open AdaptiveD9RepricedCells (withPower)
open AdaptiveD9VariableMarked (normWord)
open AdaptiveD9VariableMarkGeometry (wordWithLagModes)
open private sum_convex from OppermannP2.Analytic.AdaptiveD9BandColumnModel

set_option Elab.async false

noncomputable section

def spatialSeparatedSum (power : ℤ→ℕ) (Z a i : ℕ) (col : Column) : ℕ :=
  ∑ r∈range col.modulusEnd,
    productWord (normWord Z) (wordWithLagModes true true true i r (cell col r).density (withPower power a i r (cell col r).method))

def spatialSeparatedModel (power : ℤ→ℕ) (Z anchor i : ℕ) (col : Column) (t : ℝ) : ℝ :=
  ((normWord Z:ℝ)/unit)*∑ r∈range col.modulusEnd,
    separatedCellModel power anchor i r (cell col r).density t (cell col r).method

def spatialSeparatedSlack (power : ℤ→ℕ) (Z i : ℕ) (col : Column) : ℝ :=
  ∑ r∈range col.modulusEnd, (((normWord Z:ℝ)/unit)*
    separatedCellSlack power i r (cell col r).density (cell col r).method+1)

theorem spatialSeparated_envelope (power : ℤ→ℕ)
    (tight : ∀ m, WordEnvelope (power m) ((unit:ℝ)*binaryPower ((m:ℝ)/32)) 1)
    (Z anchor i h : ℕ) (col : Column)
    (direct : ∀ r∈range col.modulusEnd, ∀ l q, (cell col r).method=.direct l q →
      (cell col r).density=0 ∨ WeightedMarkedD5.exponentNumerator (anchor+h) i r ≤ -8) :
    let model := spatialSeparatedModel power Z anchor i col h
    let rounded := spatialSeparatedSum power Z (anchor+h) i col
    model ≤ (rounded:ℝ) ∧ (rounded:ℝ) ≤ model+spatialSeparatedSlack power Z i col := by
  have term (r : ℕ) (hr : r∈range col.modulusEnd) :
      let m := separatedCellModel power anchor i r (cell col r).density h (cell col r).method
      let s := separatedCellSlack power i r (cell col r).density (cell col r).method
      let w := wordWithLagModes true true true i r (cell col r).density (withPower power (anchor+h) i r (cell col r).method)
      ((normWord Z:ℝ)/unit)*m ≤ (productWord (normWord Z) w:ℝ) ∧
        (productWord (normWord Z) w:ℝ) ≤ ((normWord Z:ℝ)/unit)*m+(((normWord Z:ℝ)/unit)*s+1) := by
    dsimp only
    let w := wordWithLagModes true true true i r (cell col r).density (withPower power (anchor+h) i r (cell col r).method)
    obtain ⟨lo,hi⟩ := separatedCell_between power tight anchor h i r (cell col r).density
      (cell col r).method (direct r hr)
    have round := ceilDiv_envelope (normWord Z*w) unit (by decide)
    have non : 0 ≤ (normWord Z:ℝ)/unit := by positivity
    have lo' := mul_le_mul_of_nonneg_left lo non
    have hi' := mul_le_mul_of_nonneg_left hi non
    have rlo := round.below
    have rhi := round.above
    simp only [Nat.cast_mul,div_mul_eq_mul_div] at lo' hi' rlo rhi
    change _ ≤ (ceilDiv (normWord Z*w) unit:ℝ) ∧ (ceilDiv (normWord Z*w) unit:ℝ) ≤ _
    constructor <;> linarith only [lo',hi',rlo,rhi]
  simp only [spatialSeparatedSum,spatialSeparatedModel,spatialSeparatedSlack,Nat.cast_sum,mul_sum,←sum_add_distrib]
  exact ⟨sum_le_sum (fun r hr => (term r hr).1),sum_le_sum (fun r hr => (term r hr).2)⟩

def columnSeparatedModel (power : ℤ→ℕ) (Z anchor i error : ℕ) (col : Column) (Y t : ℝ) : ℝ :=
  harmonicModel Z i error Y+(Y-((max Z (4*i):ℕ):ℝ))*spatialSeparatedModel power Z anchor i col t

def columnSeparatedSlack (power : ℤ→ℕ) (Z i error : ℕ) (col : Column) (Y : ℝ) : ℝ :=
  (Y-((max Z (4*i):ℕ):ℝ))*spatialSeparatedSlack power Z i col+Y*(((unit+error:ℕ):ℝ)/unit+3)

theorem columnSeparated_envelope (power : ℤ→ℕ)
    (tight : ∀ m, WordEnvelope (power m) ((unit:ℝ)*binaryPower ((m:ℝ)/32)) 1)
    {Z : ℕ} (bank : AdaptiveD9CompactMarkerBank.Extended.Bank Z)
    (anchor h Y i : ℕ) (col : Column) (yp : 0 < Y) (cut : Z ≤ Y) (inside : 4*(i+1) ≤ Y)
    (space : spatialSeparatedSum power Z (anchor+h) i col ≤ unit)
    (direct : ∀ r∈range col.modulusEnd, ∀ l q, (cell col r).method=.direct l q →
      (cell col r).density=0 ∨ WeightedMarkedD5.exponentNumerator (anchor+h) i r ≤ -8) :
    let e := AdaptiveD9CompactMarkerBank.Extended.relativeWord bank col.level
    let model := columnSeparatedModel power Z anchor i e col Y h
    let word := AdaptiveD9CompactMarkerBank.Extended.bandMarkWordSeparated bank power (anchor+h) Y i col
    model ≤ (Y:ℝ)*word ∧ (Y:ℝ)*word ≤ model + columnSeparatedSlack power Z i e col Y := by
  let e := AdaptiveD9CompactMarkerBank.Extended.relativeWord bank col.level
  let w := spatialSeparatedSum power Z (anchor+h) i col
  let U := max Z (4*i)
  have lower : U ≤ Y := by unfold U; omega
  obtain ⟨modelLo,modelHi⟩ := spatialSeparated_envelope power tight Z anchor i h col direct
  have refl : WordEnvelope w (w:ℝ) 0 := ⟨Nat.cast_nonneg _,le_rfl,by simp⟩
  have cap := refl.clear_cap (Y:=Y) (u:=U) yp
  have capLo := cap.below
  have capHi := cap.above
  have unitPos : (0:ℝ)<unit := by positivity
  have size : (w:ℝ)/unit ≤ 1 := (div_le_one unitPos).mpr (by exact_mod_cast space)
  have scaled := mul_le_mul_of_nonneg_left size (Nat.cast_nonneg (α:=ℝ) Y)
  have modelScaledLo := mul_le_mul_of_nonneg_left modelLo (Nat.cast_nonneg (α:=ℝ) (Y-U))
  have modelScaledHi := mul_le_mul_of_nonneg_left modelHi (Nat.cast_nonneg (α:=ℝ) (Y-U))
  have harmonic := harmonic_envelope (Z:=Z) (Y:=Y) (i:=i) (e:=e) yp inside
  have harmonicLo := harmonic.below
  have harmonicHi := harmonic.above
  simp only [Nat.cast_mul,Nat.cast_sub lower,mul_zero,zero_add,mul_add,mul_one] at capLo capHi modelScaledLo modelScaledHi harmonicLo harmonicHi scaled
  dsimp only
  unfold columnSeparatedModel columnSeparatedSlack
  change _ ≤ (Y:ℝ)*(AdaptiveD9IntegratedMarker.harmonic Z Y i e+productWord (fractionWord (Y-U) Y) w:ℕ) ∧
    (Y:ℝ)*(AdaptiveD9IntegratedMarker.harmonic Z Y i e+productWord (fractionWord (Y-U) Y) w:ℕ) ≤ _
  dsimp only [e,w,U] at capLo capHi modelScaledLo modelScaledHi harmonicLo harmonicHi scaled ⊢
  simp only [Nat.cast_add,mul_add] at capLo capHi modelScaledLo modelScaledHi harmonicLo harmonicHi scaled ⊢
  exact ⟨by linarith only [capLo,modelScaledLo,harmonicLo],
    by linarith only [capHi,modelScaledHi,harmonicHi,scaled]⟩

theorem columnSeparated_convex (power : ℤ→ℕ) (Z anchor i error : ℕ) (col : Column) {A B : ℝ}
    (bp : 0 ≤ B) (distance : ((max Z (4*i):ℕ):ℝ) ≤ A)
    (room : 2*B ≤ (3*log 2/32)*(A-((max Z (4*i):ℕ):ℝ))) :
    ConvexOn ℝ (Set.Ici 0) (fun t => columnSeparatedModel power Z anchor i error col (A+B*t) t) := by
  let U : ℝ := ((max Z (4*i):ℕ):ℝ)
  let marked := fun r t => (A-U+B*t)*separatedCellModel power anchor i r (cell col r).density t (cell col r).method
  have parts : ConvexOn ℝ (Set.Ici 0) (fun t => ∑ r∈range col.modulusEnd, marked r t) :=
    sum_convex _ _ (fun r _ => separatedCell_weighted_convex power anchor i r (cell col r).density
      (cell col r).method (sub_nonneg.mpr distance) bp room)
  have norm : 0 ≤ (normWord Z:ℝ)/unit := by positivity
  have harmonic := convex_harmonic_affine Z i error A B
  apply (harmonic.add (parts.smul norm)).congr
  intro t _
  simp only [Pi.add_apply,smul_eq_mul,columnSeparatedModel,spatialSeparatedModel,marked,←mul_sum]
  rw [show A+B*t-U=A-U+B*t by ring]
  ring

#print axioms spatialSeparated_envelope
#print axioms columnSeparated_envelope
#print axioms columnSeparated_convex

end
end OppermannP2.BrunBudget


namespace OppermannP2.AdaptiveD9CompactMarkerBank.Extended

open Finset BrunBudget
open WeightedFirstMarkedData (Column)
open VariableD9MarkerBanks (cell)
open private withPower_at_anchor from OppermannP2.Analytic.AdaptiveD9ExtendedFastMarkerAnchor

theorem FastSeparatedChecked.spatialSum_eq {Z a i : ℕ} {bank : Bank Z} {col : Column}
    (checked : FastSeparatedChecked bank a i col) : spatialSeparatedSum residuePower32 Z a i col=anchorSpatial Z col := by
  obtain ⟨_,_,_,cells⟩ := checked
  unfold spatialSeparatedSum anchorSpatial
  apply sum_congr rfl
  intro r within
  have data := cells ⟨r,mem_range.mp within⟩
  dsimp only [Fin.val_mk] at data
  rw [withPower_at_anchor data.2.1]
  exact congrArg (productWord (AdaptiveD9VariableMarked.normWord Z)) data.2.2

#print axioms FastSeparatedChecked.spatialSum_eq

end OppermannP2.AdaptiveD9CompactMarkerBank.Extended
