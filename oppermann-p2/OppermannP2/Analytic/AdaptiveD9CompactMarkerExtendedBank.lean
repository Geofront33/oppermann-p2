import OppermannP2.Analytic.AdaptiveD9MarkerExtendedOrders
import OppermannP2.Analytic.AdaptiveD9CompactRows.MarkersAt215
import OppermannP2.Analytic.AdaptiveD9BandMarked

/-! Continue the common checked marker lanes beyond cutoff 215. -/

namespace OppermannP2.AdaptiveD9CompactMarkerBank.Extended

open Finset LegendreP2 BrunBudget
open BlockSieve (V V_pos)
open HalfTable (quarterPrefix)
open HalfTable.Packed (Rows read)
open AdaptiveD9VariableOrders
open MarkerExtended (mask orders masksCorrect advance_prefix)
open AdaptiveD9CompactReplay (coefficient errorKind error error_readout error_sound ordinary_support)
open AdaptivePackedAdvance (advance advance_join)
open AdaptiveSecondRectangle (modulusBin)
open AdaptiveD9VariableMarked (MarkerBound spatialWord)
open AdaptiveD9RepricedCells (Valid bandWordWithRelative withPower withPower_sound)
open WeightedFirstMarked (basicWord)
open WeightedFirstMarkedData (Column)
open VariableD9MarkerBanks (errorSeed ordinarySeed profileKind cell)
open private VariableD9MarkerBanks.ordinarySeed_sound from OppermannP2.Analytic.VariableD9MarkerBanks.Basic
open private arbitrary_count basic_count from OppermannP2.Analytic.AdaptiveD9CompactMarkerBank
open private bin_min from OppermannP2.Analytic.WeightedFirstMarked

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

noncomputable section

structure Bank (Z : ℕ) where
  cutoff : 215 ≤ Z ∧ Z ≤ MarkerExtended.last
  errorRow : Rows
  errorChecked : advance 1001 (mask 1001) coefficient errorKind 0 Z errorSeed = some errorRow
  profiles : Fin 15 → Rows
  profileChecked : ∀ k : Fin 15,
    advance 1001 (mask 1001) coefficient profileKind 0 Z (ordinarySeed (k.val+1)) = some (profiles k)

abbrev base := AdaptiveD9CompactRows.MarkersAt215.markerBank

def initial : Bank 215 where
  cutoff := by decide
  errorRow := base.errorRow
  errorChecked :=
    (advance_prefix (start:=0) (count:=215) le_rfl coefficient errorKind errorSeed).trans base.errorChecked
  profiles := base.profiles
  profileChecked k :=
    (advance_prefix (start:=0) (count:=215) le_rfl coefficient profileKind (ordinarySeed (k.val+1))).trans
      (base.profileChecked k)

/-- Attach a checked segment to any previously certified cutoff. -/
def resume {start Z : ℕ} (initial : Bank start) (lower : start ≤ Z) (upper : Z ≤ MarkerExtended.last)
    (errorRow : Rows) (profiles : Fin 15 → Rows)
    (errorStep : advance 1001 (mask 1001) coefficient errorKind start (Z-start) initial.errorRow = some errorRow)
    (profileStep : ∀ k : Fin 15,
      advance 1001 (mask 1001) coefficient profileKind start (Z-start) (initial.profiles k) = some (profiles k)) :
    Bank Z where
  cutoff := ⟨initial.cutoff.1.trans lower,upper⟩
  errorRow := errorRow
  errorChecked := by
    simpa only [Nat.add_sub_of_le lower] using
      advance_join 1001 (mask 1001) coefficient errorKind 0 start (Z-start)
        errorSeed initial.errorRow errorRow initial.errorChecked (by simpa only [Nat.zero_add] using errorStep)
  profiles := profiles
  profileChecked k := by
    simpa only [Nat.add_sub_of_le lower] using
      advance_join 1001 (mask 1001) coefficient profileKind 0 start (Z-start)
        (ordinarySeed (k.val+1)) (initial.profiles k) (profiles k) (initial.profileChecked k)
        (by simpa only [Nat.zero_add] using profileStep k)

def ofTail {Z : ℕ} (lower : 215 ≤ Z) (upper : Z ≤ MarkerExtended.last)
    (errorRow : Rows) (profiles : Fin 15 → Rows)
    (errorStep : advance 1001 (mask 1001) coefficient errorKind 215 (Z-215) base.errorRow = some errorRow)
    (profileStep : ∀ k : Fin 15,
      advance 1001 (mask 1001) coefficient profileKind 215 (Z-215) (base.profiles k) = some (profiles k)) : Bank Z :=
  resume initial lower upper errorRow profiles errorStep profileStep

private theorem br {Z : ℕ} (bank : Bank Z) :
    AdaptiveSupport.Brackets (quarterPrefix Z) (AdaptiveReplay.rows orders Z) := by
  have full := AdaptiveD9IntegratedBrackets.verified_brackets orders
    (bank.cutoff.2.trans (by decide : MarkerExtended.last ≤ 280))
  rwa [AdaptiveReplay.prefix_eq_primesBelow (by have := bank.cutoff.1; omega : 4 < Z)] at full

def relativeWord {Z : ℕ} (bank : Bank Z) (j : ℕ) : ℕ := read bank.errorRow true j ⌈/⌉ 32

theorem relative {Z : ℕ} (bank : Bank Z) {j : ℕ} (fit : j < 1001) :
    AdaptiveSupport.harmonic (AdaptiveReplay.rows orders Z true j)-V (quarterPrefix Z) ≤
      V (quarterPrefix Z)*AdaptiveWords.profileValue (relativeWord bank j) := by
  have upper := bank.cutoff.2
  have init : ∀ b i, i < 1001 → read errorSeed b i = error orders 0 b i := by
    intro b i _
    cases b <;> simp [errorSeed,AdaptivePackedFirstError.seed,HalfTable.Packed.read,HalfTable.Packed.lane,
      error,LegendreP2.FiniteSieve.SimdWords.digit]
  have eq := error_readout bank.errorChecked init
    (fun v lo hi b c _ inside => masksCorrect lo (show v ≤ MarkerExtended.last by omega) inside b c) true j fit
  simp only [Nat.zero_add] at eq
  have analytic := error_sound orders (upper.trans (by decide : MarkerExtended.last ≤ AdaptiveD9CompactReplay.limit)) true j
  rw [AdaptiveReplay.prefix_eq_primesBelow (by have := bank.cutoff.1; omega : 4 < Z), ←eq] at analytic
  simp only [AdaptiveBracket.direction,ite_true,one_mul] at analytic
  exact analytic.trans (mul_le_mul_of_nonneg_left (AdaptiveWords.error_to_profile _)
    (V_pos (fun _ h => (HalfTable.mem_quarterPrefix.mp h).1)).le)

private theorem profile_bound {Z : ℕ} (bank : Bank Z) (k : Fin 15) {j : ℕ} (fit : j < 1001) :
    AdaptiveSupport.profileWeight (fun p => (p:ℝ)⁻¹) (DeficitSupport.slackPrice 0 (k.val+1)) j
      (AdaptiveReplay.rows orders Z true j) ≤ AdaptiveWords.profileValue (read (bank.profiles k) true j) := by
  have upper := bank.cutoff.2
  have eq := AdaptivePackedAdvance.profile_sound (seed:=AdaptiveProfileSeeds.ordinary (k.val+1))
    (bank.profileChecked k)
    (fun b _ inside => VariableD9MarkerBanks.ordinarySeed_sound (Nat.succ_pos _) (by omega) inside b)
    (fun v lo hi b c _ inside => masksCorrect lo (show v ≤ MarkerExtended.last by omega) inside b c) true j fit
  simp only [Nat.zero_add] at eq
  rw [eq]
  exact ordinary_support orders (k.val+1) (upper.trans (by decide : MarkerExtended.last ≤ AdaptiveD9CompactReplay.limit)) true j

def densityWord {Z : ℕ} (bank : Bank Z) (col : Column) (r : ℕ) : ℕ :=
  let k := col.modulusEnd-r
  if r < col.early then unit
  else if h : 1 ≤ k ∧ k ≤ 15 then min (basicWord r) (read (bank.profiles ⟨k-1,by omega⟩) true col.level)
  else basicWord r

theorem density {Z : ℕ} (bank : Bank Z) (col : Column) (fit : col.level < 1001)
    (level : col.level ≤ 4*col.modulusEnd) (r : ℕ) :
    ((modulusBin (AdaptiveReplay.rows orders Z) col.level r).card:ℝ) ≤
      value (densityWord bank col r)*((2^r:ℕ):ℝ) := by
  unfold densityWord
  by_cases first : r < col.early
  · rw [ite_eq_left first]
    exact arbitrary_count (br bank) r
  rw [ite_eq_right first]
  have base := basic_count (j:=col.level) (br bank) r
  let k := col.modulusEnd-r
  by_cases inside : 1 ≤ k ∧ k ≤ 15
  · rw [dite_eq_left inside]
    let t : Fin 15 := ⟨k-1,by omega⟩
    have total : t.val+1=k := by dsimp [t]; omega
    have fitT : t.val+1≤col.modulusEnd := by rw [total]; exact Nat.sub_le ..
    have index : col.modulusEnd-(t.val+1)=r := by rw [total]; dsimp [k] at *; omega
    have support := AdaptiveLaneDensity.of_profile
      (fun _ h => (HalfTable.mem_quarterPrefix.mp h).1) (br bank) true fitT level _ (profile_bound bank t fit)
    rw [index] at support
    exact bin_min base support
  · rwa [dite_eq_right inside]

def Checked {Z : ℕ} (bank : Bank Z) (a i : ℕ) (col : Column) : Prop :=
  col.level < 1001 ∧ col.level ≤ 4*col.modulusEnd ∧ 2 ≤ col.modulusEnd ∧
  ∀ r : Fin col.modulusEnd,
    (cell col r).density = densityWord bank col r ∧ Valid a i r (cell col r).method ∧
      (cell col r).method.word i r (cell col r).density = (cell col r).proposed

instance {Z : ℕ} (bank : Bank Z) (a i : ℕ) (col : Column) : Decidable (Checked bank a i col) := by
  unfold Checked
  infer_instance

def bandMarkWordWith {Z : ℕ} (bank : Bank Z) (power : ℤ→ℕ) (a Y i : ℕ) (col : Column) : ℕ :=
  bandWordWithRelative power Z (relativeWord bank col.level) a Y i col

theorem band_marker_with {Z : ℕ} (bank : Bank Z) {power : ℤ→ℕ}
    (powers : ∀ m, PowerWord m 32 (power m)) {n A a₀ a Y i : ℕ}
    (hn : 40001 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (height : 2^a ≤ (n^2+2*n)^4) (amin : 1956 ≤ a) (zy : Z < Y)
    (hi : i ∈ Icc (Z/4) ((Y-1)/4)) (iCap : i ≤ 4096) (col : Column)
    (verified : Checked bank a₀ i col) : MarkerBound Z Y n A i (bandMarkWordWith bank power a Y i col) := by
  obtain ⟨fit,level,modulusSize,cells⟩ := verified
  have zlo : 190 ≤ Z := (by decide : 190 ≤ 215).trans bank.cutoff.1
  let word := fun r => (withPower power a i r (cell col r).method).word i r (cell col r).density
  have spatial := AdaptiveD9VariableMarked.spatial CompactThetaCount.theta4 hn zlo
    zy hi level modulusSize (br bank) word (fun r hr => by
      obtain ⟨dens,legal,_⟩ := cells ⟨r,hr⟩
      dsimp only [Fin.val_mk] at dens legal
      unfold word
      apply AdaptiveD9VariableMarkGeometry.cell_sound CompactThetaCount.theta4 (by omega) hA height
        amin zlo zy hi iCap (br bank) _ _ (withPower_sound powers legal)
      rw [dens]
      exact density bank col fit level r)
  exact AdaptiveD9IntegratedMarker.cofactor zlo zy hi (br bank) (relative bank fit) spatial

#print axioms ofTail
#print axioms resume
#print axioms band_marker_with

end

end OppermannP2.AdaptiveD9CompactMarkerBank.Extended
