import OppermannP2.Analytic.AdaptiveD9CompactReplay
import OppermannP2.Analytic.AdaptiveD9IntegratedMarker
import OppermannP2.Analytic.VariableD9MarkerBanks.Column

/-! Reuse corrected order geometry for the compact reciprocal prices at
cutoff 193, including ordinary terminal support and the signed error. -/

namespace OppermannP2.AdaptiveD9CompactMarkerBank

open Finset LegendreP2 BrunBudget
open BlockSieve (V V_pos)
open HalfTable (quarterPrefix)
open HalfTable.Packed (Rows read)
open AdaptiveD9VariableOrders.Marker (mask orders masksCorrect)
open AdaptiveD9CompactReplay (coefficient errorKind error error_readout error_sound ordinary_support)
open AdaptivePackedAdvance (advance)
open AdaptiveSecondRectangle (modulusBin)
open AdaptiveD9VariableMarked (MarkerBound spatialWord)
open AdaptiveD9RepricedCells (Valid)
open WeightedFirstMarked (basicWord)
open WeightedFirstMarkedData (Column)
open VariableD9MarkerBanks (errorSeed ordinarySeed profileKind cell)
open private VariableD9MarkerBanks.ordinarySeed_sound from OppermannP2.Analytic.VariableD9MarkerBanks.Basic
open private bin_min from OppermannP2.Analytic.WeightedFirstMarked

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

noncomputable section

structure Bank where
  errorRow : Rows
  errorChecked : advance 1001 (mask 1001) coefficient errorKind 0 193 errorSeed = some errorRow
  profiles : Fin 15 → Rows
  profileChecked : ∀ k : Fin 15,
    advance 1001 (mask 1001) coefficient profileKind 0 193 (ordinarySeed (k.val+1)) = some (profiles k)

private theorem br : AdaptiveSupport.Brackets (quarterPrefix 193) (AdaptiveReplay.rows orders 193) := by
  have full := AdaptiveD9IntegratedBrackets.verified_brackets orders (by decide : 193 ≤ 280)
  rwa [AdaptiveReplay.prefix_eq_primesBelow (by decide : 4 < 193)] at full

def relativeWord (bank : Bank) (j : ℕ) : ℕ := read bank.errorRow true j ⌈/⌉ 32

theorem relative (bank : Bank) {j : ℕ} (fit : j < 1001) :
    AdaptiveSupport.harmonic (AdaptiveReplay.rows orders 193 true j)-V (quarterPrefix 193) ≤
      V (quarterPrefix 193)*AdaptiveWords.profileValue (relativeWord bank j) := by
  have init : ∀ b i, i < 1001 → read errorSeed b i = error orders 0 b i := by
    intro b i _
    cases b <;> simp [errorSeed,AdaptivePackedFirstError.seed,HalfTable.Packed.read,HalfTable.Packed.lane,
      error,LegendreP2.FiniteSieve.SimdWords.digit]
  have eq := error_readout bank.errorChecked init
    (fun v lo hi b c _ inside => masksCorrect lo (show v ≤ 215 by omega) inside b c)
    true j fit
  have analytic := error_sound orders (by decide : 193 ≤ AdaptiveD9CompactReplay.limit) true j
  rw [AdaptiveReplay.prefix_eq_primesBelow (by decide : 4 < 193), ←eq] at analytic
  simp only [AdaptiveBracket.direction,ite_true,one_mul] at analytic
  exact analytic.trans (mul_le_mul_of_nonneg_left (AdaptiveWords.error_to_profile _)
    (V_pos (fun _ h => (HalfTable.mem_quarterPrefix.mp h).1)).le)

private theorem profile_bound (bank : Bank) (k : Fin 15) {j : ℕ} (fit : j < 1001) :
    AdaptiveSupport.profileWeight (fun p => (p:ℝ)⁻¹) (DeficitSupport.slackPrice 0 (k.val+1)) j
      (AdaptiveReplay.rows orders 193 true j) ≤ AdaptiveWords.profileValue (read (bank.profiles k) true j) := by
  have eq := AdaptivePackedAdvance.profile_sound (seed:=AdaptiveProfileSeeds.ordinary (k.val+1))
    (bank.profileChecked k)
    (fun b _ inside => VariableD9MarkerBanks.ordinarySeed_sound (Nat.succ_pos _) (by omega) inside b)
    (fun v lo hi b c _ inside => masksCorrect lo (show v ≤ 215 by omega) inside b c) true j fit
  rw [eq]
  exact ordinary_support orders (k.val+1) (by decide : 193 ≤ AdaptiveD9CompactReplay.limit) true j

private theorem arbitrary_count {z j : ℕ} {rows : Bool → ℕ → Finset (Finset ℕ)}
    (bracket : AdaptiveSupport.Brackets (quarterPrefix z) rows) (r : ℕ) :
    ((modulusBin rows j r).card:ℝ) ≤ value unit*((2^r:ℕ):ℝ) := by
  have inside := AdaptivePairDensity.box (fun _ hd => (AdaptivePairAxis.smooth_moduli bracket true j hd).1) r
  have card := card_le_card inside
  rw [Nat.card_Ico,show 2*(2:ℕ)^r-2^r=2^r by omega] at card
  rw [show value unit = 1 by norm_num [value,unit],one_mul]
  exact_mod_cast card

private theorem basic_count {z j : ℕ} {rows : Bool → ℕ → Finset (Finset ℕ)}
    (bracket : AdaptiveSupport.Brackets (quarterPrefix z) rows) (r : ℕ) :
    ((modulusBin rows j r).card:ℝ) ≤ value (basicWord r)*((2^r:ℕ):ℝ) := by
  unfold basicWord
  split_ifs with big
  · have rare := AdaptivePairD6Support.squarefree_count (j:=j) bracket true big
    have bound : (0.623:ℝ) ≤ value (fractionWord 623 1000) := by
      simpa only [Nat.cast_ofNat,show (0.623:ℝ)=623/1000 by norm_num] using fractionWord_sound 623 1000 (by decide)
    exact rare.trans (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_right bound (by positivity : (0:ℝ) ≤ 2^r))
  · exact arbitrary_count bracket r

def densityWord (bank : Bank) (col : Column) (r : ℕ) : ℕ :=
  let k := col.modulusEnd-r
  if r < col.early then unit
  else if h : 1 ≤ k ∧ k ≤ 15 then min (basicWord r) (read (bank.profiles ⟨k-1,by omega⟩) true col.level)
  else basicWord r

private theorem density (bank : Bank) (col : Column) (fit : col.level < 1001)
    (level : col.level ≤ 4*col.modulusEnd) (r : ℕ) :
    ((modulusBin (AdaptiveReplay.rows orders 193) col.level r).card:ℝ) ≤
      value (densityWord bank col r)*((2^r:ℕ):ℝ) := by
  unfold densityWord
  by_cases first : r < col.early
  · rw [ite_eq_left first]
    exact arbitrary_count br r
  rw [ite_eq_right first]
  have base := basic_count (j:=col.level) br r
  let k := col.modulusEnd-r
  by_cases inside : 1 ≤ k ∧ k ≤ 15
  · rw [dite_eq_left inside]
    let t : Fin 15 := ⟨k-1,by omega⟩
    have total : t.val+1=k := by dsimp [t]; omega
    have fitT : t.val+1≤col.modulusEnd := by rw [total]; exact Nat.sub_le ..
    have index : col.modulusEnd-(t.val+1)=r := by rw [total]; dsimp [k] at *; omega
    have support := AdaptiveLaneDensity.of_profile
      (fun _ h => (HalfTable.mem_quarterPrefix.mp h).1) br true fitT level _ (profile_bound bank t fit)
    rw [index] at support
    exact bin_min base support
  · rwa [dite_eq_right inside]

def Checked (bank : Bank) (a i : ℕ) (col : Column) : Prop :=
  col.level < 1001 ∧ col.level ≤ 4*col.modulusEnd ∧ 2 ≤ col.modulusEnd ∧
  ∀ r : Fin col.modulusEnd,
    (cell col r).density = densityWord bank col r ∧ Valid a i r (cell col r).method ∧
      (cell col r).method.word i r (cell col r).density = (cell col r).proposed

instance (bank : Bank) (a i : ℕ) (col : Column) : Decidable (Checked bank a i col) := by
  unfold Checked
  infer_instance

def word (bank : Bank) (Y i : ℕ) (col : Column) : ℕ :=
  AdaptiveD9IntegratedMarker.harmonic 193 Y i (relativeWord bank col.level) +
    spatialWord 193 Y i col.modulusEnd (fun r => (cell col r).proposed)

theorem marker (bank : Bank) {n A a Y i : ℕ} (hn : 40001 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (height : 2^a ≤ (n^2+2*n)^4) (amin : 1956 ≤ a) (zy : 193 < Y)
    (hi : i ∈ Icc (193/4) ((Y-1)/4)) (iCap : i ≤ 4096) (col : Column)
    (verified : Checked bank a i col) : MarkerBound 193 Y n A i (word bank Y i col) := by
  obtain ⟨fit,level,modulusSize,cells⟩ := verified
  have spatial := AdaptiveD9VariableMarked.spatial CompactThetaCount.theta4 hn (by decide : 190 ≤ 193)
    zy hi level modulusSize br (fun r => (cell col r).proposed) (fun r hr => by
      obtain ⟨dens,legal,rounded⟩ := cells ⟨r,hr⟩
      dsimp only [Fin.val_mk] at dens legal rounded
      rw [←rounded]
      apply AdaptiveD9VariableMarkGeometry.cell_sound CompactThetaCount.theta4 (by omega) hA height
        amin (by decide : 190 ≤ 193) zy hi iCap br _ _ legal
      rw [dens]
      exact density bank col fit level r)
  exact AdaptiveD9IntegratedMarker.cofactor (by decide : 190 ≤ 193) zy hi br (relative bank fit) spatial

#print axioms relative
#print axioms marker

end
end OppermannP2.AdaptiveD9CompactMarkerBank
