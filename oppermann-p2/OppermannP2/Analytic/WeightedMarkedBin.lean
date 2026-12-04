import OppermannP2.Analytic.WeightedMarkedRectangle
import OppermannP2.Analytic.AdaptiveSecondRectangle
import OppermannP2.Analytic.AdaptiveMarkedSpatial

/-! Prime and modulus geometry for the actual first-row D9 cells. -/

namespace OppermannP2.WeightedMarkedBin

open Finset Real
open FineD9 (markedBitLo markedBitHi)
open AdaptiveFirstMark (weight)
open AdaptiveSecondRectangle (modulusBin modulus_box)
open HalfTable (quarterPrefix halfTableVolume)
open LegendreP2.DyadicPrimeMass (Theta4)
open private AdaptiveSecondRectangle.modulus_facts from OppermannP2.Analytic.AdaptiveSecondRectangle

noncomputable section

def marks (i : ℕ) : Finset ℕ := FinePrimeMass.block (markedBitLo 190 i) (markedBitHi 955 i)

def capWord (i : ℕ) : ℕ := BrunBudget.fractionWord (955-max 190 (4*i)) 955

def markerCap (i : ℕ) : ℝ := ((955-max 190 (4*i):ℕ):ℝ)/955

def markerWeight (i p : ℕ) : ℝ := weight p/markerCap i

private theorem block_order {i : ℕ} (hi : i ∈ Icc 47 238) : markedBitLo 190 i < markedBitHi 955 i := by
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  unfold markedBitLo markedBitHi
  omega

private theorem fixed_boundary (j : ℕ) : FinePrimeMass.boundary (16*j) = ((2^j:ℕ):ℝ) := by
  unfold FinePrimeMass.boundary
  push_cast
  rw [show (16 * (j:ℝ)) / 16 = j by ring, rpow_natCast]

theorem mark_box {i : ℕ} (hi : i ∈ Icc 47 238) :
    marks i ⊆ Ico (2^i) (2*2^i) := by
  intro p hp
  have small : 16 < markedBitLo 190 i := by unfold markedBitLo; omega
  obtain ⟨_,lo,up⟩ := (FinePrimeMass.mem_block small (block_order hi).le).mp hp
  have first : FinePrimeMass.boundary (16*i) ≤ FinePrimeMass.boundary (markedBitLo 190 i) :=
    FineD9.boundary_mono (by simp [markedBitLo])
  have last : FinePrimeMass.boundary (markedBitHi 955 i) ≤ FinePrimeMass.boundary (16*(i+1)) :=
    FineD9.boundary_mono (by simp [markedBitHi])
  rw [fixed_boundary] at first last
  have changeP : (2:ℕ)^(i+1) = 2*2^i := by rw [pow_succ,mul_comm]
  rw [changeP] at last
  exact mem_Ico.mpr ⟨Nat.cast_le.mp (first.trans lo),Nat.cast_lt.mp (up.trans_le last)⟩

theorem mark_prime {i p : ℕ} (hi : i ∈ Icc 47 238) (hp : p ∈ marks i) : p.Prime :=
  ((FinePrimeMass.mem_block (by unfold markedBitLo; omega) (block_order hi).le).mp hp).1

theorem markerCap_pos {i : ℕ} (hi : i ∈ Icc 47 238) : 0 < markerCap i := by
  unfold markerCap
  have upper := (mem_Icc.mp hi).2
  exact div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num)

theorem markerCap_le (i : ℕ) : markerCap i ≤ BrunBudget.value (capWord i) :=
  BrunBudget.fractionWord_sound (955-max 190 (4*i)) 955 (by decide)

theorem markerWeight_abs_le {i p : ℕ} (hi : i ∈ Icc 47 238) (hp : p ∈ marks i) :
    |markerWeight i p| ≤ 1 := by
  have top : markedBitHi 955 i ≤ 3820 := by unfold markedBitHi; omega
  have theUpper := FineD9.block_score (by unfold markedBitLo; omega) (block_order hi).le hp
  have hTop : (markedBitHi 955 i:ℝ) ≤ 3820 := by exact_mod_cast top
  have nonnegative : 0≤weight p := by unfold weight; linarith only [theUpper,hTop]
  have lowP := ((FinePrimeMass.mem_block (by unfold markedBitLo; omega) (block_order hi).le).mp hp).2.1
  have logp := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _) lowP
  change logb 2 (FinePrimeMass.boundary (markedBitLo 190 i)) ≤ logb 2 (p:ℝ) at logp
  rw [FinePrimeMass.boundary,logb_rpow (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)] at logp
  have loEq : markedBitLo 190 i = 4 * max 190 (4*i) := by unfold markedBitLo; omega
  rw [loEq,Nat.cast_mul,Nat.cast_ofNat] at logp
  have lowerScore : ((max 190 (4*i):ℕ):ℝ) ≤ SievePointwise.score p := by
    unfold SievePointwise.score
    linarith only [logp]
  have cut : max 190 (4*i) ≤ 955 := by have := (mem_Icc.mp hi).2; omega
  unfold markerWeight
  rw [abs_div,abs_of_nonneg nonnegative,abs_of_pos (markerCap_pos hi)]
  apply (div_le_one (markerCap_pos hi)).mpr
  unfold markerCap weight
  rw [Nat.cast_sub cut,Nat.cast_ofNat]
  linarith only [lowerScore]

theorem modulus_squarefree {rows : Bool → ℕ → Finset (Finset ℕ)} {j r d : ℕ}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows) (hd : d ∈ modulusBin rows j r) :
    Squarefree d :=
  (AdaptiveSecondRectangle.modulus_facts brackets (show j ≤ 4*(j+2) by omega) (by omega)
    (mem_filter.mp hd).1).1

/-- With any certified absolute D5/D6/D7 price at each modulus bit,
this is the actual marked prime rectangle on one translated half. -/
theorem spatial (theta : Theta4) {n A i j q : ℕ} (hn : 1999 ≤ n)
    (hi : i ∈ Icc 47 238) (level : j ≤ 4*q) (hq : 2 ≤ q)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows) (cell : ℕ → ℕ)
    (bounds : ∀ r < q,
      |halfTentRectangle n A (modulusBin rows j r) (marks i) AdaptiveWindow.sign (markerWeight i)| /
        sqrt ((n:ℝ)^2+2*n) ≤ BrunBudget.value (cell r)) :
    |halfTentRectangle n A (marks i) (AdaptiveWindow.moduli (rows true j)) weight AdaptiveWindow.sign| ≤
      AdaptiveWords.profileValue (AdaptiveMarkedSpatial.spatialWord (capWord i) q cell) *
        halfTableVolume n 190 := by
  apply AdaptiveMarkedSpatial.spatial_of_cells theta hn _ _ _ _ (markerCap_pos hi) (markerCap_le i)
  · intro d hd
    have h := AdaptiveSecondRectangle.modulus_facts brackets level hq hd
    exact (Nat.log2_lt h.1.ne_zero).mpr h.2
  · exact bounds

end
end OppermannP2.WeightedMarkedBin
