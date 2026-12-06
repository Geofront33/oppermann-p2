import OppermannP2.Analytic.AdaptiveD9CompactPairBank

/-! Shared signed lower errors and ordinary density words. No height,
pair decision, or box receipt is part of these input bounds. -/

namespace OppermannP2.D8StockInputs

open Finset LegendreP2 BrunBudget
open AdaptiveD9CompactPairBanks (Banks errorRow ordinaryRow)
open AdaptiveD9VariableOrders.Pair (orders)
open AdaptivePairHarmonic (cut)
open AdaptiveReplay (rows)
open AdaptiveLaneDensity (bin)
open HalfTable (quarterPrefix)
open HalfTable.Packed (read)

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 500000

def errorWord (bank : Banks) (b : Bool) (p j : ℕ) : ℕ := read (errorRow bank b p) false j ⌈/⌉ 32

def ordinaryWord (bank : Banks) (b : Bool) (p j k : ℕ) : ℕ :=
  read (ordinaryRow bank b p ⟨(k-1)%15, Nat.mod_lt _ (by decide)⟩) false j

def laneWord (bank : Banks) (b : Bool) (p j k : ℕ) : ℕ :=
  min (fractionWord 623 1000) (ordinaryWord bank b p j k)

theorem relative (bank : Banks) (b : Bool) {p j : ℕ} (lo : 48 ≤ p) (hi : p ≤ 66) (fit : j < 625) :
    AdaptiveBracket.direction false * (AdaptiveSupport.harmonic (rows (orders b) (cut p) false j) -
      BlockSieve.V (quarterPrefix (cut p))) ≤
    BlockSieve.V (quarterPrefix (cut p))*value (errorWord bank b p j) := by
  simpa only [errorWord,errorRow,value,unit,AdaptiveWords.profileValue,Nat.cast_pow,Nat.cast_ofNat] using
    AdaptiveD9CompactPairBanks.lower_harmonic (bank.error b) lo hi fit

theorem count (bank : Banks) (b : Bool) {p j k : ℕ} (lo : 48 ≤ p) (hi : p ≤ 66) (fit : j < 625)
    (big : 48 ≤ j/4) (multiple : j%8=0) (klo : 1 ≤ k) (khi : k ≤ 15) :
    ((bin (rows (orders b) (cut p) false j) (j/4-k)).card:ℝ) ≤
      value (laneWord bank b p j k)*(2:ℝ)^(j/4-k:ℕ) := by
  let idx : Fin 15 := ⟨(k-1)%15, Nat.mod_lt _ (by decide)⟩
  have idxVal : idx.val+1=k := by dsimp [idx]; omega
  have B := AdaptiveD9CompactPairBanks.brackets b lo hi
  have ordinary := AdaptiveD9CompactPairBanks.ordinary_support (bank.ordinary b idx) lo hi
    (Nat.succ_pos _) (Nat.succ_le_of_lt idx.isLt) fit
  have exactPlan : AdaptiveSupport.profileWeight (fun q => (q:ℝ)⁻¹) (DeficitSupport.slackPrice 0 k) j
      (rows (orders b) (cut p) false j) ≤ AdaptiveWords.profileValue (ordinaryWord bank b p j k) := by
    simpa only [idxVal,ordinaryWord,ordinaryRow,idx] using ordinary
  have countOrd := AdaptiveLaneDensity.of_profile
    (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1) B false (by omega : k ≤ j/4)
    (by omega : j ≤ 4*(j/4)) _ exactPlan
  have countCapped := AdaptivePairD6Support.squarefree_count (j:=j) B false (r:=j/4-k) (by omega)
  have cap : (0.623:ℝ) ≤ value (fractionWord 623 1000) := by
    simpa only [Nat.cast_ofNat,show (0.623:ℝ)=623/1000 by norm_num] using fractionWord_sound 623 1000 (by decide)
  have readMin : value (laneWord bank b p j k) = min (value (fractionWord 623 1000))
      (value (ordinaryWord bank b p j k)) := by
    unfold laneWord value
    rw [Nat.cast_min, min_div_div_right (by positivity)]
  rw [readMin,min_mul_of_nonneg _ _ (by positivity)]
  apply le_min
  · exact countCapped.trans (mul_le_mul_of_nonneg_right cap (by positivity))
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using countOrd

#print axioms relative
#print axioms count

end
end OppermannP2.D8StockInputs
