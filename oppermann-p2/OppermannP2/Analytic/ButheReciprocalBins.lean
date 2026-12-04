import OppermannP2.Analytic.ButheBitmapStats
import OppermannP2.HalfGreavesHard

/-! Recover reciprocal prime mass using just a checked count and first moment. -/

namespace OppermannP2.ButheTransfer.ReciprocalBins

open Finset LegendreP2.FiniteSieve

private theorem term_interval {a length j : ℝ} (apos : 0 < a) (jpos : 0 ≤ j) (within : j ≤ length) :
    1/a-j/a^2 ≤ 1/(a+j) ∧ 1/(a+j) ≤ 1/a-j/a^2+length*j/a^3 := by
  have ap : 0 < a+j := apos.trans_le (le_add_of_nonneg_right jpos)
  have exactValue : 1/(a+j) = 1/a-j/a^2+j^2/(a^2*(a+j)) := by
    field_simp [apos.ne',ap.ne'] <;> ring
  rw [exactValue]
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · apply add_le_add (le_refl _)
    calc
      _ ≤ j^2/a^3 := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        nlinarith only [mul_nonneg (sq_nonneg a) jpos]
      _ ≤ length*j/a^3 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        simpa only [pow_two] using mul_le_mul_of_nonneg_right within jpos

def lowerWord (Q a count moment : ℕ) : ℤ :=
  -ceilZ ((Q:ℤ)*((moment:ℤ)-a*count)) (a^2)

def upperWord (Q a length count moment : ℕ) : ℤ :=
  ceilZ ((Q:ℤ)*((a:ℤ)^2*count-a*moment+length*moment)) (a^3)

theorem reciprocal_words {a length Q : ℕ} (apos : 0 < a) (s : Finset ℕ) (fit : ∀ j∈s,j ≤ length) :
    (lowerWord Q a s.card (∑ j∈s,j):ℝ) ≤ (Q:ℝ)*∑ j∈s,1/((a:ℝ)+j) ∧
      (Q:ℝ)*∑ j∈s,1/((a:ℝ)+j) ≤ (upperWord Q a length s.card (∑ j∈s,j):ℝ) := by
  have ap : (0:ℝ) < a := Nat.cast_pos.mpr apos
  let mass := ∑ j∈s,1/((a:ℝ)+j)
  let total := ∑ j∈s,(j:ℝ)
  let base := (s.card:ℝ)/a-total/a^2
  have baseline : (∑ j∈s,(1/(a:ℝ)-(j:ℝ)/a^2)) = base := by
    simp only [base,total,sum_sub_distrib,sum_const,nsmul_eq_mul,div_eq_mul_inv,sum_mul,one_mul]
  have remainder : (∑ j∈s,(length:ℝ)*j/a^3) = (length:ℝ)*total/a^3 := by
    simp only [total,div_eq_mul_inv,sum_mul,mul_sum]
  have lower : base ≤ mass := by
    have each := sum_le_sum (s:=s) (fun j hj => (term_interval ap (Nat.cast_nonneg j)
      (by exact_mod_cast fit j hj : (j:ℝ) ≤ length)).1)
    rwa [baseline] at each
  have upper : mass ≤ base+(length:ℝ)*total/a^3 := by
    have each := sum_le_sum (s:=s) (fun j hj => (term_interval ap (Nat.cast_nonneg j)
      (by exact_mod_cast fit j hj : (j:ℝ) ≤ length)).2)
    rwa [sum_add_distrib,baseline,remainder] at each
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg Q))
    have rounded := ceilZ_bound ((Q:ℤ)*((↑(∑ j∈s,j):ℤ)-a*s.card)) (pow_pos apos 2)
    unfold lowerWord
    rw [Int.cast_neg]
    apply neg_le_of_neg_le
    apply le_trans ?_ rounded
    push_cast
    unfold base total
    rw [show -(↑Q*((s.card:ℝ)/a-(∑ j∈s,(j:ℝ))/a^2)) =
      ↑Q*((∑ j∈s,(j:ℝ))-↑a*↑s.card)/(↑a)^2 by field_simp <;> ring]
  · apply (mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg Q)).trans
    have rounded := ceilZ_bound
      ((Q:ℤ)*((a:ℤ)^2*s.card-a*(↑(∑ j∈s,j):ℤ)+length*(↑(∑ j∈s,j):ℤ))) (pow_pos apos 3)
    unfold upperWord
    apply le_trans ?_ rounded
    push_cast
    unfold base total
    have expression : (Q:ℝ)*((s.card:ℝ)/a-(∑ j∈s,(j:ℝ))/a^2+length*(∑ j∈s,(j:ℝ))/a^3) =
        (Q:ℝ)*((a:ℝ)^2*s.card-a*(∑ j∈s,(j:ℝ))+length*(∑ j∈s,(j:ℝ)))/(a:ℝ)^3 := by
      field_simp <;> ring
    exact expression.le

/-- Feed the bitmap's two machine integers directly to the directed reciprocal bounds. -/
theorem reciprocal_slice {origin offset length width depth mask Q : ℕ}
    (positive : 0 < origin+offset)
    (prime : ∀ i ≤ width,mask.testBit i=true ↔ (origin+i).Prime)
    (span : offset+length ≤ width+1) (pad : length ≤ 8*2^depth) :
    let block := (range length).filter (fun j => (origin+offset+j).Prime)
    let word := bitmapSliceStats mask offset length depth
    (lowerWord Q (origin+offset) word.1 word.2:ℝ) ≤ (Q:ℝ)*∑ j∈block,1/(origin+offset+j:ℝ) ∧
      (Q:ℝ)*∑ j∈block,1/(origin+offset+j:ℝ) ≤ (upperWord Q (origin+offset) length word.1 word.2:ℝ) := by
  dsimp only
  obtain ⟨count,moment⟩ := bitmapSliceStats_prime prime span pad
  rw [count,moment]
  exact_mod_cast reciprocal_words (Q:=Q) positive _ (fun j hj => (mem_range.mp (mem_filter.mp hj).1).le)

#print axioms reciprocal_words
#print axioms reciprocal_slice

end OppermannP2.ButheTransfer.ReciprocalBins
