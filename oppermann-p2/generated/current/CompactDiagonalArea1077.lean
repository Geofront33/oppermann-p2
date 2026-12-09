import CompactDiagonalMesh1077
import CompactDiagonalProfileWords1077
import D9NonemptyIdentity1077
import Mathlib.Data.Nat.Sqrt

/-! Directed scalar evaluation of the fifteen near-long area quotes.
The only arrays are the two threshold-dependent smooth recurrences. -/

namespace OppermannP2.CompactDiagonalArea1077

open Finset Real
open CompactDiagonalMesh1077
open CompactDiagonalProfileWords1077 (squareWords harmonicWords square_word harmonic_word)
open SmoothProfileRecurrence (profile square1077 harmonic1077 scale last)

noncomputable section

private def floor0 : ℚ := 1077*0.6931471803

private def ceiling0 : ℚ := 1077*0.6931471808

def collisionSquare (i : ℕ) : ℚ := 3.8+0.481*min ((areaEnd i-nearLong)*ceiling0)
    (2.81+max 0 (areaEnd i-0.5)*ceiling0)

def clipUpper (i : ℕ) : ℚ := if i=14 then 0.011367 else 1

private def rootScale : ℕ := 100000000

def rootUpper (q : ℚ) : ℚ :=
  (Nat.sqrt ⌈q*(rootScale : ℚ)^2⌉₊+1 : ℚ)/rootScale

theorem root_upper (q : ℚ) : sqrt (q : ℝ) ≤ (rootUpper q : ℝ) := by
  have rp : (0 : ℝ) < rootScale := by norm_num [rootScale]
  let u : ℚ := q*(rootScale : ℚ)^2
  let k := ⌈u⌉₊
  have castK : (q : ℝ)*(rootScale : ℝ)^2 ≤ (k : ℝ) := by
    have h : u ≤ (k : ℚ) := Nat.le_ceil _
    unfold u at h
    exact_mod_cast h
  have upper : (k : ℝ) ≤ ((Nat.sqrt k : ℝ)+1)^2 := by
    have h := (Nat.lt_succ_sqrt' k).le
    exact_mod_cast h
  have root_eq : (rootUpper q : ℝ) = ((Nat.sqrt k : ℝ)+1)/(rootScale : ℝ) := by
    unfold rootUpper k u
    push_cast
    rfl
  rw [root_eq]
  apply (sqrt_le_left (by positivity)).mpr
  rw [div_pow]
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < (rootScale : ℝ)^2)).mpr (castK.trans upper)

theorem last_clip :
    ((2.2/0.4949 : ℝ)^(3/2 : ℝ))*((2 : ℝ)^(-155/16 : ℝ)) ≤ 0.011367 := by
  have left : (((2.2/0.4949 : ℝ)^(3/2 : ℝ)))^16 = (2.2/0.4949 : ℝ)^24 := by
    rw [← rpow_mul_natCast (by norm_num : 0 ≤ (2.2/0.4949 : ℝ)) (3/2 : ℝ) 16,
      show (3/2 : ℝ)*(16 : ℕ) = (24 : ℕ) by norm_num, rpow_natCast]
  have right : (((2 : ℝ)^(-155/16 : ℝ)))^16 = ((2 : ℝ)^155)⁻¹ := by
    rw [← rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ)) (-155/16 : ℝ) 16,
      show (-155/16 : ℝ)*(16 : ℕ) = -(155 : ℕ) by norm_num, rpow_neg (by norm_num), rpow_natCast]
  have check : ((2.2/0.4949 : ℝ)^(3/2 : ℝ)*(2 : ℝ)^(-155/16 : ℝ))^16 ≤
      (0.011367 : ℝ)^16 := by
    rw [mul_pow, left, right]
    norm_num
  exact le_of_pow_le_pow_left₀ (by decide : (16 : ℕ) ≠ 0) (by positivity) check

private def rawWord (table : Array ℕ) (j : ℕ) : ℚ := (table[min j last]! : ℚ)/scale

private def plainQ (square : Array ℕ) (i : ℕ) : ℚ :=
  0.896^2*rawWord square (plainIndex i)

private def markQ (harmonic : Array ℕ) (i j : ℕ) : ℚ :=
  let c := markFloor j
  2.004*((1-(263/125 : ℚ)*c)^2/c)*rawWord harmonic (quotientIndex i j)*
    (1/floor0+quotientStep/2)

private def markedQ (harmonic : Array ℕ) (i : ℕ) : ℚ := ∑ j ∈ range 12, markQ harmonic i j

private theorem ordinary_cast (i : ℕ) :
    (plainQ squareWords i : ℝ) = plainQuote i := by
  unfold plainQ plainQuote rawWord
  rw [square_word]
  push_cast
  norm_num

private theorem marked_cast (i : ℕ) :
    (markedQ harmonicWords i : ℝ) = markedQuote i := by
  unfold markedQ markedQuote
  push_cast
  apply sum_congr rfl
  intro j _
  unfold markQ markQuote floor0 rawWord
  rw [harmonic_word]
  push_cast
  norm_num

def quoteQ (square harmonic : Array ℕ) (i : ℕ) : ℚ :=
  min 1 (rootUpper 2*(rootUpper (plainQ square i)+rootUpper (markedQ harmonic i))/1.644) *
    rootUpper (collisionSquare i)*clipUpper i

private def quoteWords : Array ℕ := #[
  19061604860, 17268377781, 15646730129, 14010693694, 12509390818,
  11087253874, 9772141649, 8586372803, 7459770186, 6428306897,
  5487234163, 4589142336, 3772114931, 3252289183, 33577033]

def quote (i : ℕ) : ℚ := (quoteWords[i]! : ℚ)/10000000000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem quote_certificate (i : Fin 15) :
    quoteQ squareWords harmonicWords i ≤ quote i := by
  fin_cases i <;> decide +kernel

theorem quote_nonneg (i : ℕ) : 0 ≤ (quote i : ℝ) := by
  unfold quote
  push_cast
  positivity

private theorem quote_step (i : Fin 14) : quote ((i : ℕ)+1) ≤ quote i := by
  fin_cases i <;> decide +kernel

theorem quote_antitone : AntitoneOn (fun i => (quote i : ℝ)) (Set.Iio 15) := by
  intro i hi j hj ij
  change j < 15 at hj
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j ij ih =>
    have h := quote_step ⟨j, by omega⟩
    exact (show (quote (j+1) : ℝ) ≤ quote j by exact_mod_cast h).trans (ih (by omega))

/-- Pointwise scalar envelope for the anchored diagonal comparison. -/
theorem quote_upper (i : ℕ) (hi : i < 15) :
    min 1 (sqrt 2*(sqrt (plainQuote i)+sqrt (markedQuote i))/1.644) *
      sqrt (collisionSquare i : ℝ)*(clipUpper i : ℝ) ≤ (quote i : ℝ) := by
  have ordinary := root_upper (plainQ squareWords i)
  have marked := root_upper (markedQ harmonicWords i)
  rw [ordinary_cast] at ordinary
  rw [marked_cast] at marked
  have hclip : (0 : ℝ) ≤ clipUpper i := by
    unfold clipUpper
    split <;> norm_num
  have cert : quoteQ squareWords harmonicWords i ≤ quote i := quote_certificate ⟨i, hi⟩
  refine le_trans (b := (quoteQ squareWords harmonicWords i : ℝ)) ?_ ((Rat.cast_le (K := ℝ)).mpr cert)
  unfold quoteQ
  push_cast
  have root2 := root_upper 2
  norm_num at root2
  refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (root_upper (collisionSquare i)) (sqrt_nonneg _) ?_) hclip
  · exact min_le_min le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul root2 (add_le_add ordinary marked) (by positivity)
        ((sqrt_nonneg 2).trans root2)) (by norm_num))
  · apply le_min (by norm_num)
    have roots0 := add_nonneg ((sqrt_nonneg _).trans ordinary) ((sqrt_nonneg _).trans marked)
    exact div_nonneg (mul_nonneg ((sqrt_nonneg 2).trans root2) roots0) (by norm_num)

private def sumQuote : ℚ :=
  0.004*1077*(∑ i ∈ range 15, quote i)+quote 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sum_quote_rat : sumQuote ≤ 61.773 := by
  decide +kernel

theorem sum_quote :
    (0.004 : ℝ)*1077*(∑ i ∈ range 15, (quote i : ℝ))+(quote 0 : ℝ) ≤ 61.773 := by
  have h := sum_quote_rat
  unfold sumQuote at h
  have hR := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hR
  norm_num at hR ⊢
  exact hR

open LegendreP2.FullScore (Cell)
open TentTailCount (reference cutoff)
open TailHeight (height2)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes (ordinarySet markChecked)
open ShiftedTailTransport (label)
open HeadTailPhysicalCuts (columnMode)

/-- The two actual mode masks in the complete-kernel price are exactly
the two masks used by the occupied energy estimates. -/
theorem box_norm_on_tile {n i : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 1077 ≤ height2 n) (near : 0.4444*height2 n-16 ≤ (k.1 : ℝ))
    (top : (k.1 : ℝ) ≤ 0.4444*height2 n)
    (area : (k.1 : ℝ)+k.2 ≤ (areaEnd i : ℝ)*height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p) :
    D9NonemptyIdentity1077.boxNorm n (2^k.1) (D9NonemptyIdentity1077.columns n terminal k) ≤
      sqrt (plainQuote i/2)+sqrt (markedQuote i/2) := by
  have same : D9NonemptyIdentity1077.columns n terminal k =
      CompactDiagonalEnergy1077.columns n terminal k := rfl
  have plain : D9NonemptyIdentity1077.modeColumns n (D9NonemptyIdentity1077.columns n terminal k) false =
      CompactDiagonalEnergy1077.plainColumns n terminal k := by
    ext c
    simp [D9NonemptyIdentity1077.modeColumns, CompactDiagonalEnergy1077.plainColumns,
      same, label, columnMode, markChecked]
  have marked : D9NonemptyIdentity1077.modeColumns n (D9NonemptyIdentity1077.columns n terminal k) true =
      CompactDiagonalEnergy1077.markedColumns n terminal k := by
    ext c
    simp [D9NonemptyIdentity1077.modeColumns, CompactDiagonalEnergy1077.markedColumns,
      same, label, columnMode, markChecked]
  unfold D9NonemptyIdentity1077.boxNorm
  rw [plain, marked]
  exact eta_on_tile height near top area large choices

end

end OppermannP2.CompactDiagonalArea1077
