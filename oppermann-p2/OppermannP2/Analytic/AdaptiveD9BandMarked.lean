import OppermannP2.Analytic.AdaptiveD9CompactMarkerCutoff
import OppermannP2.Analytic.AdaptiveD9VariableMarkLag
import OppermannP2.Analytic.BrunPowerRegistry

/-! Reuse the marker density and rectangle shape across a height band. -/

namespace OppermannP2.AdaptiveD9RepricedCells

open BrunBudget
open WeightedMarkedCell (Method)

set_option Elab.async false

def methodPowers (power : ℤ → ℕ) (p t j a : ℕ) : Powers :=
  ⟨power (diagonalNumerator p t j a*4), power (positiveNumerator p t j a),
    power (negativeNumerator p t j a), power (((j:ℤ)-p)*32)⟩

def withPower (power : ℤ → ℕ) (a i r : ℕ) : Method → Method
  | .early => .early
  | .direct _ _ =>
      let m := WeightedMarkedD5.exponentNumerator a i r
      .direct (power (m*4)) (power (m*8))
  | .completeModulus _ => .completeModulus (methodPowers power r i r a)
  | .completePrime _ => .completePrime (methodPowers power i r i a)
  | .truncateModulus j _ => .truncateModulus j (methodPowers power r i j a)
  | .truncatePrime j lag _ => .truncatePrime j lag (methodPowers power i r j a)

private theorem power_rebase {power : ℤ → ℕ} (sound : ∀ m, PowerWord m 32 (power m))
    {d k : ℕ} (positive : 0 < k) (denominator : d*k=32) (m : ℤ) : PowerWord m d (power (m*k)) :=
  (PowerWord.rebase positive).mp (by rw [denominator]; exact sound _)

private theorem methodPowers_sound {power : ℤ → ℕ} (sound : ∀ m, PowerWord m 32 (power m)) (p t j a : ℕ) :
    ValidPowers p t j a (methodPowers power p t j a) := by
  have diagonal := power_rebase sound (d:=8) (k:=4) (by decide) (by decide) (diagonalNumerator p t j a)
  have length := power_rebase sound (d:=1) (k:=32) (by decide) (by decide) ((j:ℤ)-p)
  exact ⟨diagonal,sound _,sound _,length⟩

theorem withPower_sound {power : ℤ → ℕ} (sound : ∀ m, PowerWord m 32 (power m))
    {a₀ a i r : ℕ} {template : Method} (shape : Valid a₀ i r template) :
    Valid a i r (withPower power a i r template) := by
  cases template with
  | early => exact shape
  | direct lin quad =>
    let m := WeightedMarkedD5.exponentNumerator a i r
    have first := power_rebase sound (d:=8) (k:=4) (by decide) (by decide) m
    have second := power_rebase sound (d:=4) (k:=8) (by decide) (by decide) m
    exact ⟨first,second⟩
  | completeModulus powers => exact methodPowers_sound sound r i r a
  | completePrime powers => exact methodPowers_sound sound i r i a
  | truncateModulus j powers => exact ⟨shape.1, methodPowers_sound sound r i j a⟩
  | truncatePrime j lag powers => exact ⟨shape.1, shape.2.1, methodPowers_sound sound i r j a, shape.2.2.2⟩

def registryMethod (entries : Array PowerEntry) (lookup : ℤ → ℕ) (a i r : ℕ) : Method → Method :=
  withPower (registryWord entries lookup) a i r

theorem registryMethod_sound {entries : Array PowerEntry} (checked : checkPowerRegistry entries=true)
    (lookup : ℤ → ℕ) {a₀ a i r : ℕ} {template : Method} (shape : Valid a₀ i r template) :
    Valid a i r (registryMethod entries lookup a i r template) :=
  withPower_sound (registryWord_sound checked lookup) shape

/-- The common band charge, given the relative harmonic word of its sieve state. -/
def bandWordWithRelative (power : ℤ → ℕ) (Z error a Y i : ℕ)
    (col : WeightedFirstMarkedData.Column) : ℕ :=
  AdaptiveD9IntegratedMarker.harmonic Z Y i error +
    AdaptiveD9VariableMarked.spatialWord Z Y i col.modulusEnd (fun r =>
      (withPower power a i r (VariableD9MarkerBanks.cell col r).method).word i r
        (VariableD9MarkerBanks.cell col r).density)

#print axioms registryMethod_sound

end OppermannP2.AdaptiveD9RepricedCells

namespace OppermannP2.AdaptiveD9CompactMarkerBank.AtCutoff

open Finset BrunBudget
open AdaptiveD9RepricedCells (Valid withPower withPower_sound)
open AdaptiveD9VariableMarked (MarkerBound spatialWord)
open AdaptiveD9VariableMarkGeometry (wordWithLagModes)
open VariableD9MarkerBanks (cell)
open WeightedFirstMarkedData (Column)
open private br density from OppermannP2.Analytic.AdaptiveD9CompactMarkerCutoff

noncomputable section

set_option Elab.async false

def GeometryChecked {Z : ℕ} (bank : Bank Z) (a i : ℕ) (col : Column) : Prop :=
  col.level < 1001 ∧ col.level ≤ 4*col.modulusEnd ∧ 2 ≤ col.modulusEnd ∧
  ∀ r : Fin col.modulusEnd,
    (cell col r).density = densityWord bank col r ∧ Valid a i r (cell col r).method

instance {Z : ℕ} (bank : Bank Z) (a i : ℕ) (col : Column) : Decidable (GeometryChecked bank a i col) := by
  unfold GeometryChecked
  infer_instance

theorem geometry_of_checked {Z : ℕ} {bank : Bank Z} {a i : ℕ} {col : Column}
    (checked : Checked bank a i col) : GeometryChecked bank a i col := by
  obtain ⟨fit,level,size,cells⟩ := checked
  exact ⟨fit,level,size,fun r => ⟨(cells r).1,(cells r).2.1⟩⟩

def bandMarkWordWithModes {Z : ℕ} (tighten tightNorm separate : Bool) (bank : Bank Z) (power : ℤ → ℕ)
    (a Y i : ℕ) (col : Column) : ℕ :=
  AdaptiveD9IntegratedMarker.harmonic Z Y i (relativeWord bank col.level) +
    spatialWord Z Y i col.modulusEnd
      (fun r => wordWithLagModes tighten tightNorm separate i r (cell col r).density (withPower power a i r (cell col r).method))

def bandMarkWordWithLagNorm {Z : ℕ} (tighten tightNorm : Bool) (bank : Bank Z) (power : ℤ → ℕ)
    (a Y i : ℕ) (col : Column) : ℕ :=
  bandMarkWordWithModes tighten tightNorm false bank power a Y i col

def bandMarkWordWithLag {Z : ℕ} (tighten : Bool) (bank : Bank Z) (power : ℤ → ℕ)
    (a Y i : ℕ) (col : Column) : ℕ :=
  bandMarkWordWithLagNorm tighten false bank power a Y i col

def bandMarkWordWith {Z : ℕ} (bank : Bank Z) (power : ℤ → ℕ)
    (a Y i : ℕ) (col : Column) : ℕ :=
  AdaptiveD9RepricedCells.bandWordWithRelative power Z (relativeWord bank col.level) a Y i col

theorem bandMarkWordWithLag_original {Z : ℕ} (bank : Bank Z) (power : ℤ → ℕ) (a Y i : ℕ) (col : Column) :
    bandMarkWordWithLag false bank power a Y i col=bandMarkWordWith bank power a Y i col := rfl

def bandMarkWord {Z : ℕ} (bank : Bank Z) (entries : Array PowerEntry) (lookup : ℤ → ℕ)
    (a Y i : ℕ) (col : Column) : ℕ :=
  bandMarkWordWith bank (registryWord entries lookup) a Y i col

theorem band_marker_with_modes {Z : ℕ} (tighten tightNorm separate : Bool) (bank : Bank Z) {power : ℤ → ℕ}
    (powers : ∀ m, PowerWord m 32 (power m)) {n A a₀ a Y i : ℕ}
    (hn : 40001 ≤ n) (hA : A=n^2 ∨ A=n*(n+1)) (height : 2^a ≤ (n^2+2*n)^4)
    (amin : 1956 ≤ a) (zy : Z < Y) (hi : i ∈ Icc (Z/4) ((Y-1)/4)) (iCap : i ≤ 4096)
    (col : Column) (verified : GeometryChecked bank a₀ i col) :
    MarkerBound Z Y n A i (bandMarkWordWithModes tighten tightNorm separate bank power a Y i col) := by
  obtain ⟨fit, level, modulusSize, cells⟩ := verified
  let word := fun r => wordWithLagModes tighten tightNorm separate i r (cell col r).density (withPower power a i r (cell col r).method)
  have spatial := AdaptiveD9VariableMarked.spatial CompactThetaCount.theta4 hn bank.cutoff.1
    zy hi level modulusSize (br bank) word
    (fun r hr => by
      obtain ⟨dens,legal⟩ := cells ⟨r,hr⟩
      dsimp only [Fin.val_mk] at dens legal
      unfold word
      apply AdaptiveD9VariableMarkGeometry.cell_sound_with_lag_modes tighten tightNorm separate CompactThetaCount.theta4 (by omega) hA height
        amin bank.cutoff.1 zy hi iCap (br bank) _ _ (withPower_sound powers legal)
      rw [dens]
      exact density bank col fit level r)
  exact AdaptiveD9IntegratedMarker.cofactor bank.cutoff.1 zy hi (br bank) (relative bank fit) spatial

theorem band_marker_with_lag_norm {Z : ℕ} (tighten tightNorm : Bool) (bank : Bank Z) {power : ℤ → ℕ}
    (powers : ∀ m, PowerWord m 32 (power m)) {n A a₀ a Y i : ℕ}
    (hn : 40001 ≤ n) (hA : A=n^2 ∨ A=n*(n+1)) (height : 2^a ≤ (n^2+2*n)^4)
    (amin : 1956 ≤ a) (zy : Z < Y) (hi : i ∈ Icc (Z/4) ((Y-1)/4)) (iCap : i ≤ 4096)
    (col : Column) (verified : GeometryChecked bank a₀ i col) :
    MarkerBound Z Y n A i (bandMarkWordWithLagNorm tighten tightNorm bank power a Y i col) :=
  band_marker_with_modes tighten tightNorm false bank powers hn hA height amin zy hi iCap col verified

theorem band_marker_with_lag {Z : ℕ} (tighten : Bool) (bank : Bank Z) {power : ℤ → ℕ}
    (powers : ∀ m, PowerWord m 32 (power m)) {n A a₀ a Y i : ℕ}
    (hn : 40001 ≤ n) (hA : A=n^2 ∨ A=n*(n+1)) (height : 2^a ≤ (n^2+2*n)^4)
    (amin : 1956 ≤ a) (zy : Z < Y) (hi : i ∈ Icc (Z/4) ((Y-1)/4)) (iCap : i ≤ 4096)
    (col : Column) (verified : GeometryChecked bank a₀ i col) :
    MarkerBound Z Y n A i (bandMarkWordWithLag tighten bank power a Y i col) :=
  band_marker_with_lag_norm tighten false bank powers hn hA height amin zy hi iCap col verified

theorem band_marker_with {Z : ℕ} (bank : Bank Z) {power : ℤ → ℕ}
    (powers : ∀ m, PowerWord m 32 (power m)) {n A a₀ a Y i : ℕ}
    (hn : 40001 ≤ n) (hA : A=n^2 ∨ A=n*(n+1)) (height : 2^a ≤ (n^2+2*n)^4)
    (amin : 1956 ≤ a) (zy : Z < Y) (hi : i ∈ Icc (Z/4) ((Y-1)/4)) (iCap : i ≤ 4096)
    (col : Column) (verified : Checked bank a₀ i col) :
    MarkerBound Z Y n A i (bandMarkWordWith bank power a Y i col) := by
  simpa only [bandMarkWordWithLag_original] using
    band_marker_with_lag false bank powers hn hA height amin zy hi iCap col (geometry_of_checked verified)

theorem band_marker {Z : ℕ} (bank : Bank Z) {entries : Array PowerEntry}
    (powers : checkPowerRegistry entries=true) (lookup : ℤ → ℕ) {n A a₀ a Y i : ℕ}
    (hn : 40001 ≤ n) (hA : A=n^2 ∨ A=n*(n+1)) (height : 2^a ≤ (n^2+2*n)^4)
    (amin : 1956 ≤ a) (zy : Z < Y) (hi : i ∈ Icc (Z/4) ((Y-1)/4)) (iCap : i ≤ 4096)
    (col : Column) (verified : Checked bank a₀ i col) :
    MarkerBound Z Y n A i (bandMarkWord bank entries lookup a Y i col) :=
  band_marker_with bank (registryWord_sound powers lookup) hn hA height amin zy hi iCap col verified

#print axioms band_marker
#print axioms band_marker_with
#print axioms band_marker_with_lag
#print axioms band_marker_with_lag_norm
#print axioms band_marker_with_modes

end
end OppermannP2.AdaptiveD9CompactMarkerBank.AtCutoff
