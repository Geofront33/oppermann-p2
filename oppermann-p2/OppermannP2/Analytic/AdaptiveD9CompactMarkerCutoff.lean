import OppermannP2.Analytic.AdaptiveD9CompactMarkerBank

/-! The compact adaptive marker estimates for any supported sieve cutoff. -/

namespace OppermannP2.AdaptiveD9CompactMarkerBank.AtCutoff

open Finset LegendreP2 BrunBudget
open BlockSieve (V V_pos)
open HalfTable (quarterPrefix)
open HalfTable.Packed (Rows read)
open AdaptiveD9VariableOrders.Marker (mask orders masksCorrect)
open AdaptiveD9CompactReplay (coefficient errorKind error error_readout error_sound ordinary_support)
open AdaptivePackedAdvance (advance advance_join)
open AdaptiveSecondRectangle (modulusBin)
open AdaptiveD9VariableMarked (MarkerBound spatialWord)
open AdaptiveD9RepricedCells (Valid)
open WeightedFirstMarked (basicWord)
open WeightedFirstMarkedData (Column)
open VariableD9MarkerBanks (errorSeed ordinarySeed profileKind cell)
open private VariableD9MarkerBanks.ordinarySeed_sound from OppermannP2.Analytic.VariableD9MarkerBanks.Basic
open private arbitrary_count basic_count from OppermannP2.Analytic.AdaptiveD9CompactMarkerBank
open private bin_min from OppermannP2.Analytic.WeightedFirstMarked

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

noncomputable section

structure Bank (Z : ℕ) where
  cutoff : 190 ≤ Z ∧ Z ≤ 215
  errorRow : Rows
  errorChecked : advance 1001 (mask 1001) coefficient errorKind 0 Z errorSeed = some errorRow
  profiles : Fin 15 → Rows
  profileChecked : ∀ k : Fin 15,
    advance 1001 (mask 1001) coefficient profileKind 0 Z (ordinarySeed (k.val+1)) = some (profiles k)

private theorem br {Z : ℕ} (bank : Bank Z) :
    AdaptiveSupport.Brackets (quarterPrefix Z) (AdaptiveReplay.rows orders Z) := by
  have full := AdaptiveD9IntegratedBrackets.verified_brackets orders
    (bank.cutoff.2.trans (by decide : 215 ≤ 280))
  rwa [AdaptiveReplay.prefix_eq_primesBelow (by have := bank.cutoff.1; omega : 4 < Z)] at full

def ofExtension {Z : ℕ} (base : AdaptiveD9CompactMarkerBank.Bank) (lo : 193 ≤ Z) (hi : Z ≤ 215)
    (errorRow : Rows) (profiles : Fin 15 → Rows)
    (errorStep : advance 1001 (mask 1001) coefficient errorKind 193 (Z-193) base.errorRow = some errorRow)
    (profileStep : ∀ k : Fin 15,
      advance 1001 (mask 1001) coefficient profileKind 193 (Z-193) (base.profiles k) = some (profiles k)) : Bank Z where
  cutoff := ⟨(by decide : 190 ≤ 193).trans lo, hi⟩
  errorRow := errorRow
  errorChecked := by
    simpa only [Nat.add_sub_of_le lo] using advance_join 1001 (mask 1001) coefficient errorKind 0 193
      (Z-193) errorSeed base.errorRow errorRow base.errorChecked errorStep
  profiles := profiles
  profileChecked k := by
    simpa only [Nat.add_sub_of_le lo] using advance_join 1001 (mask 1001) coefficient profileKind 0 193
      (Z-193) (ordinarySeed (k.val+1)) (base.profiles k) (profiles k) (base.profileChecked k) (profileStep k)

def relativeWord {Z : ℕ} (bank : Bank Z) (j : ℕ) : ℕ := read bank.errorRow true j ⌈/⌉ 32

theorem relative {Z : ℕ} (bank : Bank Z) {j : ℕ} (fit : j < 1001) :
    AdaptiveSupport.harmonic (AdaptiveReplay.rows orders Z true j)-V (quarterPrefix Z) ≤
      V (quarterPrefix Z)*AdaptiveWords.profileValue (relativeWord bank j) := by
  obtain ⟨zlo,zhi⟩ := bank.cutoff
  have init : ∀ b i, i < 1001 → read errorSeed b i = error orders 0 b i := by
    intro b i _
    cases b <;> simp [errorSeed,AdaptivePackedFirstError.seed,HalfTable.Packed.read,HalfTable.Packed.lane,
      error,LegendreP2.FiniteSieve.SimdWords.digit]
  have eq := error_readout bank.errorChecked init
    (fun v lo hi b c _ inside => masksCorrect lo (show v ≤ 215 by omega) inside b c)
    true j fit
  simp only [Nat.zero_add] at eq
  have analytic := error_sound orders (zhi.trans (by decide : 215 ≤ AdaptiveD9CompactReplay.limit)) true j
  rw [AdaptiveReplay.prefix_eq_primesBelow (by omega : 4 < Z), ←eq] at analytic
  simp only [AdaptiveBracket.direction,ite_true,one_mul] at analytic
  exact analytic.trans (mul_le_mul_of_nonneg_left (AdaptiveWords.error_to_profile _)
    (V_pos (fun _ h => (HalfTable.mem_quarterPrefix.mp h).1)).le)

private theorem profile_bound {Z : ℕ} (bank : Bank Z) (k : Fin 15) {j : ℕ} (fit : j < 1001) :
    AdaptiveSupport.profileWeight (fun p => (p:ℝ)⁻¹) (DeficitSupport.slackPrice 0 (k.val+1)) j
      (AdaptiveReplay.rows orders Z true j) ≤ AdaptiveWords.profileValue (read (bank.profiles k) true j) := by
  have zhi := bank.cutoff.2
  have eq := AdaptivePackedAdvance.profile_sound (seed:=AdaptiveProfileSeeds.ordinary (k.val+1))
    (bank.profileChecked k)
    (fun b _ inside => VariableD9MarkerBanks.ordinarySeed_sound (Nat.succ_pos _) (by omega) inside b)
    (fun v lo hi b c _ inside => masksCorrect lo (show v ≤ 215 by omega) inside b c) true j fit
  simp only [Nat.zero_add] at eq
  rw [eq]
  exact ordinary_support orders (k.val+1) (zhi.trans (by decide : 215 ≤ AdaptiveD9CompactReplay.limit)) true j

def densityWord {Z : ℕ} (bank : Bank Z) (col : Column) (r : ℕ) : ℕ :=
  let k := col.modulusEnd-r
  if r < col.early then unit
  else if h : 1 ≤ k ∧ k ≤ 15 then min (basicWord r) (read (bank.profiles ⟨k-1,by omega⟩) true col.level)
  else basicWord r

private theorem density {Z : ℕ} (bank : Bank Z) (col : Column) (fit : col.level < 1001)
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

def word {Z : ℕ} (bank : Bank Z) (Y i : ℕ) (col : Column) : ℕ :=
  AdaptiveD9IntegratedMarker.harmonic Z Y i (relativeWord bank col.level) +
    spatialWord Z Y i col.modulusEnd (fun r => (cell col r).proposed)

theorem marker {Z : ℕ} (bank : Bank Z) {n A a Y i : ℕ} (hn : 40001 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (height : 2^a ≤ (n^2+2*n)^4) (amin : 1956 ≤ a) (zy : Z < Y)
    (hi : i ∈ Icc (Z/4) ((Y-1)/4)) (iCap : i ≤ 4096) (col : Column)
    (verified : Checked bank a i col) : MarkerBound Z Y n A i (word bank Y i col) := by
  obtain ⟨fit,level,modulusSize,cells⟩ := verified
  have spatial := AdaptiveD9VariableMarked.spatial CompactThetaCount.theta4 hn bank.cutoff.1
    zy hi level modulusSize (br bank) (fun r => (cell col r).proposed) (fun r hr => by
      obtain ⟨dens,legal,rounded⟩ := cells ⟨r,hr⟩
      dsimp only [Fin.val_mk] at dens legal rounded
      rw [←rounded]
      apply AdaptiveD9VariableMarkGeometry.cell_sound CompactThetaCount.theta4 (by omega) hA height
        amin bank.cutoff.1 zy hi iCap (br bank) _ _ legal
      rw [dens]
      exact density bank col fit level r)
  exact AdaptiveD9IntegratedMarker.cofactor bank.cutoff.1 zy hi (br bank) (relative bank fit) spatial

#print axioms relative
#print axioms marker

end
end OppermannP2.AdaptiveD9CompactMarkerBank.AtCutoff
