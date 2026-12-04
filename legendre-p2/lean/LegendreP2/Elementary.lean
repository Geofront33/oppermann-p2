module

public import LegendreP2.BlockSieve
public import Mathlib.Algebra.Order.Floor.Div

@[expose] public section

namespace LegendreP2.Elementary
open Finset

/-- Elementary symmetric sum of the given real weights. -/
noncomputable def e {α : Type*} (B : Finset α) (w : α → ℝ) (j : ℕ) : ℝ :=
  ∑ U ∈ B.powersetCard j, ∏ p ∈ U, w p

/-- Count a (j+1)-set with one distinguished element by removing that
element. The exact remaining mass is the sum over B minus the selected set. -/
theorem adjacent_identity {α : Type*} [DecidableEq α] (B : Finset α) (w : α → ℝ) (j : ℕ) :
    ((j+1:ℕ):ℝ) * e B w (j+1) =
      ∑ U ∈ B.powersetCard j, (∏ p ∈ U, w p) * ∑ p ∈ B \ U, w p := by
  classical
  let a := (B.powersetCard (j+1)).sigma (fun U => U)
  let b := (B.powersetCard j).sigma (fun U => B \ U)
  have hl (U : Finset α) (hU : U ∈ B.powersetCard (j+1)) :
      ((j+1:ℕ):ℝ) * (∏ p ∈ U, w p) = ∑ _p ∈ U, ∏ q ∈ U, w q := by
    simp only [sum_const,nsmul_eq_mul, (mem_powersetCard.mp hU).2]
  unfold e
  rw [Finset.mul_sum, Finset.sum_congr rfl hl, Finset.sum_sigma']
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma']
  change (∑ s ∈ a, ∏ q ∈ s.1, w q) = ∑ s ∈ b, (∏ q ∈ s.1, w q) * w s.2
  refine Finset.sum_bij' (fun s _ => ⟨s.1.erase s.2, s.2⟩)
    (fun s _ => ⟨insert s.2 s.1, s.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨U,p⟩ h
    obtain ⟨hu,hp⟩ := Finset.mem_sigma.mp h
    obtain ⟨hB,hj⟩ := Finset.mem_powersetCard.mp hu
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨(Finset.erase_subset ..).trans hB, by simp [Finset.card_erase_of_mem hp,hj]⟩,
      Finset.mem_sdiff.mpr ⟨hB hp,by simp⟩⟩
  · rintro ⟨U,p⟩ h
    obtain ⟨hu,hp⟩ := Finset.mem_sigma.mp h
    obtain ⟨hB,hj⟩ := Finset.mem_powersetCard.mp hu
    obtain ⟨hpB,hpU⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hpB hB, by simp [hpU,hj]⟩,Finset.mem_insert_self ..⟩
  · rintro ⟨U,p⟩ h
    have hp : p ∈ U := (Finset.mem_sigma.mp h).2
    simp [Finset.insert_erase hp]
  · rintro ⟨U,p⟩ h
    have hp : p ∉ U := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp h).2).2
    simp [Finset.erase_insert hp]
  · rintro ⟨U,p⟩ h
    have hp : p ∈ U := (Finset.mem_sigma.mp h).2
    exact (Finset.prod_erase_mul U w hp).symm

/-- Uniform adjacent two-sided bounds, including the cases of an empty
block, j = 0, and j at or above the size of the block. -/
theorem adjacent_bounds {α : Type*} (B : Finset α) (w : α → ℝ) (j : ℕ) {M : ℝ}
    (hw : ∀ p ∈ B, 0 ≤ w p ∧ w p ≤ M) :
    ((∑ p ∈ B, w p) - j*M) * e B w j ≤ ((j+1:ℕ):ℝ) * e B w (j+1) ∧
    ((j+1:ℕ):ℝ) * e B w (j+1) ≤ (∑ p ∈ B, w p) * e B w j := by
  classical
  rw [adjacent_identity]
  unfold e
  rw [Finset.mul_sum, Finset.mul_sum]
  have term (U : Finset α) (hU : U ∈ B.powersetCard j) :=
    (Finset.mem_powersetCard.mp hU)
  have nonneg (U : Finset α) (hU : U ∈ B.powersetCard j) :
      0 ≤ ∏ p ∈ U, w p := Finset.prod_nonneg fun p h => (hw p ((term U hU).1 h)).1
  constructor
  · apply Finset.sum_le_sum
    intro U hU
    obtain ⟨hB,hj⟩ := term U hU
    rw [mul_comm (∏ p ∈ U, w p), Finset.sum_sdiff_eq_sub hB]
    apply mul_le_mul_of_nonneg_right _ (nonneg U hU)
    apply sub_le_sub_left
    have h := Finset.sum_le_sum (s := U) (fun p hp => (hw p (hB hp)).2)
    simpa [hj,nsmul_eq_mul] using h
  · apply Finset.sum_le_sum
    intro U hU
    rw [mul_comm (∏ p ∈ U, w p), Finset.sum_sdiff_eq_sub (term U hU).1]
    apply mul_le_mul_of_nonneg_right _ (nonneg U hU)
    exact sub_le_self _ (Finset.sum_nonneg fun p hp => (hw p ((term U hU).1 hp)).1)

theorem coeff_eq (B : Finset ℕ) (j : ℕ) :
    BlockSieve.coeff B j = e B (fun p => (p:ℝ)⁻¹) j := by
  unfold BlockSieve.coeff e
  apply Finset.sum_congr rfl
  intro U _
  simp [BlockSieve.divisor,Finset.prod_inv_distrib]

/-- The two bounds used by the implicit prime blocks of the manuscript. -/
theorem prime_coeff_bounds (B : Finset ℕ) (j : ℕ) {M : ℝ}
    (hw : ∀ p ∈ B, (p:ℝ)⁻¹ ≤ M) :
    ((∑ p ∈ B, (p:ℝ)⁻¹) - j*M) * BlockSieve.coeff B j ≤
      ((j+1:ℕ):ℝ) * BlockSieve.coeff B (j+1) ∧
    ((j+1:ℕ):ℝ) * BlockSieve.coeff B (j+1) ≤
      (∑ p ∈ B, (p:ℝ)⁻¹) * BlockSieve.coeff B j := by
  simp only [coeff_eq]
  exact adjacent_bounds B _ j (fun p hp => ⟨inv_nonneg.mpr (Nat.cast_nonneg p),hw p hp⟩)


/-- Ceiling division on natural numerators, matching the implicit-block generator. -/
def up (a b : ℕ) : ℕ := (a+b-1)/b

private theorem le_up_mul (a b : ℕ) (hb : 0 < b) : a ≤ up a b*b := by
  rw [mul_comm]
  exact (ceilDiv_le_iff_le_mul hb).mp (le_refl (a ⌈/⌉ b))

/-- Integer numerators of e_j, in units Q, as in reciprocal_mass_block.
The natural subtraction in free is the program's max with zero. -/
def enclose (Q X low high : ℕ) : ℕ → ℕ×ℕ
  | 0 => (Q,Q)
  | j+1 =>
    let prev := enclose Q X low high j
    let free := low - up (Q*j) X
    (prev.1 * free / (Q*(j+1)), up (prev.2 * high) (Q*(j+1)))

private theorem free_bound {Q X low j : ℕ} {S : ℝ} (hX : 0 < X)
    (hlo : (low:ℝ) ≤ Q*S) :
    ((low-up (Q*j) X : ℕ):ℝ) ≤ (Q:ℝ) * max 0 (S-j/(X:ℝ)) := by
  have hX' : (0:ℝ) < X := by exact_mod_cast hX
  have hceil' : (Q:ℝ)*j ≤ (up (Q*j) X:ℝ)*X := by exact_mod_cast le_up_mul (Q*j) X hX
  have hceil := (div_le_iff₀ hX').mpr hceil'
  by_cases h : up (Q*j) X ≤ low
  · rw [Nat.cast_sub h]
    calc
      _ ≤ (Q:ℝ) * (S-j/X) := by rw [mul_sub,← mul_div_assoc]; linarith only [hlo,hceil]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right ..) (Nat.cast_nonneg _)
  · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (le_max_left ..)

/-- These integer arrays bound the elementary symmetric sums of the actual
weights from below and above at every order. -/
theorem enclose_sound {α : Type*} {Q X low high : ℕ} (B : Finset α) (w : α → ℝ)
    (hQ : 0 < Q) (hX : 0 < X) (hw : ∀ p ∈ B, 0 ≤ w p ∧ w p ≤ (X:ℝ)⁻¹)
    (hlo : (low:ℝ) ≤ (Q:ℝ)*∑ p ∈ B, w p)
    (hhi : (Q:ℝ)*(∑ p ∈ B, w p) ≤ high) (j : ℕ) :
    ((enclose Q X low high j).1:ℝ) ≤ Q*e B w j ∧
      Q*e B w j ≤ ((enclose Q X low high j).2:ℝ) := by
  classical
  have nonneg (i : ℕ) : 0 ≤ e B w i := by
    exact Finset.sum_nonneg fun U hU => Finset.prod_nonneg (fun p hp =>
      (hw p ((mem_powersetCard.mp hU).1 hp)).1)
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  induction j with
  | zero => simp [enclose,e]
  | succ j ih =>
    let prev := enclose Q X low high j
    let free := low-up (Q*j) X
    let S := ∑ p ∈ B, w p
    change ((prev.1*free/(Q*(j+1)):ℕ):ℝ) ≤ Q*e B w (j+1) ∧
      Q*e B w (j+1) ≤ ((up (prev.2*high) (Q*(j+1))):ℝ)
    have hb := adjacent_bounds B w j hw
    change (S-(j:ℝ)*(X:ℝ)⁻¹)*e B w j ≤ ((j+1:ℕ):ℝ)*e B w (j+1) ∧
      ((j+1:ℕ):ℝ)*e B w (j+1) ≤ S*e B w j at hb
    have hl : max 0 (S-(j:ℝ)/X) * e B w j ≤ ((j+1:ℕ):ℝ)*e B w (j+1) := by
      rw [max_mul_of_nonneg _ _ (nonneg j), zero_mul]
      exact max_le (mul_nonneg (Nat.cast_nonneg _) (nonneg _)) (by simpa [div_eq_mul_inv] using hb.1)
    have den : (0:ℝ) < (Q:ℝ)*((j+1:ℕ):ℝ) := by positivity
    constructor
    · have hfloor : ((prev.1*free/(Q*(j+1)):ℕ):ℝ) * ((Q:ℝ)*((j+1:ℕ):ℝ)) ≤ (prev.1:ℝ)*free :=
        by exact_mod_cast Nat.div_mul_le_self (prev.1*free) (Q*(j+1))
      apply le_of_mul_le_mul_right (a := (Q:ℝ)*((j+1:ℕ):ℝ)) _ den
      refine hfloor.trans ?_
      calc
        _ ≤ ((Q:ℝ)*e B w j) * ((Q:ℝ)*max 0 (S-(j:ℝ)/X)) :=
          mul_le_mul ih.1 (free_bound (j:=j) hX hlo) (Nat.cast_nonneg _) (mul_nonneg hQ'.le (nonneg _))
        _ = ((Q:ℝ)*Q) * (max 0 (S-(j:ℝ)/X)*e B w j) := by ring
        _ ≤ ((Q:ℝ)*Q) * (((j+1:ℕ):ℝ)*e B w (j+1)) :=
          mul_le_mul_of_nonneg_left hl (mul_nonneg hQ'.le hQ'.le)
        _ = _ := by ring
    · have hceil : (prev.2:ℝ)*high ≤ ((up (prev.2*high) (Q*(j+1))):ℝ) *
          ((Q:ℝ)*((j+1:ℕ):ℝ)) :=
        by exact_mod_cast le_up_mul (prev.2*high) (Q*(j+1)) (by positivity)
      apply le_of_mul_le_mul_right (a := (Q:ℝ)*((j+1:ℕ):ℝ)) _ den
      refine le_trans ?_ hceil
      calc
        _ = ((Q:ℝ)*Q) * (((j+1:ℕ):ℝ)*e B w (j+1)) := by ring
        _ ≤ ((Q:ℝ)*Q) * (S*e B w j) := mul_le_mul_of_nonneg_left hb.2 (mul_nonneg hQ'.le hQ'.le)
        _ = ((Q:ℝ)*e B w j) * ((Q:ℝ)*S) := by ring
        _ ≤ _ := mul_le_mul ih.2 hhi (mul_nonneg hQ'.le (sum_nonneg fun p hp => (hw p hp).1))
          (Nat.cast_nonneg _)

theorem reciprocal_enclose {Q X low high : ℕ} (B : Finset ℕ)
    (hQ : 0 < Q) (hX : 0 < X) (hw : ∀ p ∈ B, X ≤ p)
    (hlo : (low:ℝ) ≤ (Q:ℝ)*∑ p ∈ B, (p:ℝ)⁻¹)
    (hhi : (Q:ℝ)*(∑ p ∈ B, (p:ℝ)⁻¹) ≤ high) (j : ℕ) :
    ((enclose Q X low high j).1:ℝ) ≤ Q*BlockSieve.coeff B j ∧
      Q*BlockSieve.coeff B j ≤ ((enclose Q X low high j).2:ℝ) := by
  rw [coeff_eq]
  exact enclose_sound B _ hQ hX (fun p hp => ⟨inv_nonneg.mpr (Nat.cast_nonneg _),
    inv_anti₀ (by exact_mod_cast hX) (by exact_mod_cast hw p hp)⟩) hlo hhi j

end LegendreP2.Elementary
