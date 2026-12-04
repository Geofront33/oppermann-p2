import OppermannP2.Analytic.AdaptiveD9SharpSpatial
import OppermannP2.Analytic.AdaptivePairD6Support

/-! Marked D5–D7 rectangles at an arbitrary sieve cutoff and at the clipped
last marked prime bit. -/

namespace OppermannP2.AdaptiveD9VariableMarkGeometry

open Finset Real LegendreP2 BrunBudget WeightedMarkedCell WeightedMarkedRectangle
open LegendreP2.DyadicPrimeMass (Theta4)
open FineD9 (markedBitLo markedBitHi)
open HalfTable (quarterPrefix)
open AdaptiveSecondRectangle (modulusBin)
open AdaptiveD9RepricedCells (Valid)
open AdaptiveD9RepricedHarmonic (weight)
open private clipped_prime_facts from OppermannP2.Analytic.AdaptivePairD6AggregatePrice

noncomputable section

abbrev marks (Z Y i : ℕ) := FinePrimeMass.block (markedBitLo Z i) (markedBitHi Y i)

def capWord (Z Y i : ℕ) : ℕ := fractionWord (Y-max Z (4*i)) Y

def cap (Z Y i : ℕ) : ℝ := ((Y-max Z (4*i):ℕ):ℝ)/Y

def markWeight (Z Y i p : ℕ) : ℝ := weight Y p/cap Z Y i

theorem bit_bounds {Z Y i : ℕ} (z : 190 ≤ Z) (zy : Z < Y) (hi : i ∈ Icc (Z/4) ((Y-1)/4)) :
    47 ≤ i ∧ 752 ≤ markedBitLo Z i ∧ markedBitLo Z i < markedBitHi Y i ∧
      markedBitHi Y i ≤ markedBitLo Z i+16 ∧ markedBitHi Y i ≤ 4*Y := by
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  unfold markedBitLo markedBitHi
  omega

theorem cap_pos {Z Y i : ℕ} (zy : Z < Y) (hi : i ∈ Icc (Z/4) ((Y-1)/4)) : 0 < cap Z Y i := by
  have up := (mem_Icc.mp hi).2
  unfold cap
  exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))

theorem cap_le {Z Y i : ℕ} (zy : Z < Y) : cap Z Y i ≤ value (capWord Z Y i) :=
  fractionWord_sound (Y-max Z (4*i)) Y (by omega)

private theorem markWeight_le {Z Y i p : ℕ} (z : 190 ≤ Z) (zy : Z < Y)
    (hi : i ∈ Icc (Z/4) ((Y-1)/4)) (hp : p ∈ marks Z Y i) : |markWeight Z Y i p| ≤ 1 := by
  obtain ⟨_,lo,order,_,upper⟩ := bit_bounds z zy hi
  have small : 16 < markedBitLo Z i := by omega
  have sp := FineD9.block_score small order.le hp
  have last : (markedBitHi Y i:ℝ) ≤ 4*(Y:ℝ) := by exact_mod_cast upper
  have ypos : 0 < (Y:ℝ) := Nat.cast_pos.mpr (by omega)
  have nonneg : 0 ≤ weight Y p := by
    unfold weight
    exact sub_nonneg.mpr ((div_le_one ypos).mpr (by linarith only [sp,last]))
  have lp := ((FinePrimeMass.mem_block small order.le).mp hp).2.1
  have low := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _) lp
  change logb 2 (FinePrimeMass.boundary (markedBitLo Z i)) ≤ logb 2 (p:ℝ) at low
  rw [FinePrimeMass.boundary,logb_rpow (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)] at low
  rw [show markedBitLo Z i = 4*max Z (4*i) by unfold markedBitLo; omega,
    Nat.cast_mul,Nat.cast_ofNat] at low
  have lowScore : ((max Z (4*i):ℕ):ℝ) ≤ SievePointwise.score p := by
    unfold SievePointwise.score
    linarith only [low]
  have cut : max Z (4*i) ≤ Y := by have top := (mem_Icc.mp hi).2; omega
  unfold markWeight
  rw [abs_div,abs_of_nonneg nonneg,abs_of_pos (cap_pos zy hi)]
  apply (div_le_one (cap_pos zy hi)).mpr
  unfold cap weight
  rw [Nat.cast_sub cut]
  calc
    _ = ((Y:ℝ)-SievePointwise.score p)/(Y:ℝ) := by rw [sub_div,div_self ypos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (sub_le_sub_left lowScore _) ypos.le

theorem cell_sound (theta : Theta4) {n A a Z Y i j r rho : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : 2^a ≤ (n^2+2*n)^4) (amin : 1956 ≤ a)
    (zlo : 190 ≤ Z) (zy : Z < Y) (hi : i ∈ Icc (Z/4) ((Y-1)/4)) (iCap : i ≤ 4096)
    {rows : Bool → ℕ → Finset (Finset ℕ)} (brackets : AdaptiveSupport.Brackets (quarterPrefix Z) rows)
    (count : ((modulusBin rows j r).card:ℝ) ≤ value rho*((2^r:ℕ):ℝ))
    (m : Method) (legal : Valid a i r m) :
    |halfTentRectangle n A (modulusBin rows j r) (marks Z Y i)
      AdaptiveWindow.sign (markWeight Z Y i)| / sqrt ((n:ℝ)^2+2*n) ≤ value (m.word i r rho) := by
  obtain ⟨imin,lo,order,_,_⟩ := bit_bounds zlo zy hi
  obtain ⟨box,prime⟩ := clipped_prime_facts (k:=i) (by omega : 16 < markedBitLo Z i) order.le
    (le_max_right ..) (min_le_right ..)
  have positive (d : ℕ) (hd : d ∈ AdaptiveWindow.moduli (rows true j)) : 0 < d :=
    (AdaptivePairAxis.smooth_moduli brackets true j hd).1
  have db := AdaptivePairDensity.box positive r
  have sq : ∀ d ∈ modulusBin rows j r, Squarefree d := fun d hd =>
    AdaptivePairDensity.squarefree brackets true (mem_filter.mp hd).1
  have cu : ∀ d ∈ modulusBin rows j r, |AdaptiveWindow.sign d| ≤ 1 := fun d _ =>
    (AdaptiveWindow.abs_sign d).le
  have wu : ∀ p ∈ marks Z Y i, |markWeight Z Y i p| ≤ 1 := fun _ hp => markWeight_le zlo zy hi hp
  cases m with
  | early =>
    have hx : (2:ℕ)^(4*489) ≤ (n^2+2*n)^4 :=
      (Nat.pow_le_pow_right (by decide : 0<2) amin).trans height
    exact BrunLedger.early_modulus_cell hn legal hx _ _ _ _ db box cu wu
  | direct lin quad =>
    exact WeightedMarkedD5.word_sound theta hn height imin _ _ _ _ box db prime wu cu count legal.1 legal.2
  | completeModulus powers =>
    exact d6_modulus theta hn hA height imin _ _ _ _ box db prime sq wu cu count legal
  | completePrime powers =>
    exact d6_prime theta hn hA height imin _ _ _ _ box db prime sq wu cu count legal
  | truncateModulus length powers =>
    exact d7_modulus theta hn hA height imin legal.1 _ _ _ _ box db prime sq wu cu count legal.2
  | truncatePrime length lag powers =>
    have lim : length ≤ 4096 := legal.2.1.trans iCap
    exact d7_prime theta hn hA height imin legal.1 legal.2.1 lim
      _ _ _ _ box db prime sq wu cu count legal.2.2.1 legal.2.2.2

end
end OppermannP2.AdaptiveD9VariableMarkGeometry
