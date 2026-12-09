import CheckFixed800Tail
import ReverseTailTape

/-! Check the variation and maximum of the very same reversed tail used by the
convolution. Each local cost uses a bounded slice, with one extra digit shared
between consecutive slices. -/

namespace OppermannP2.FiniteFeeChord.Zero800.Fixed

open Finset FourierRadixCertificate

set_option Elab.async false

def tailPeak : ℕ := 3322754008293622
def tailVariationReceipt : ℕ := 171134413007962413191056

private theorem listSum_eq (n : ℕ) (f : ℕ→ℕ) :
    ((List.range n).map f).sum=∑ j∈range n,f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

private theorem sumBlocks (f : ℕ→ℕ) (n blockSize : ℕ) :
    (∑ j∈range (n*blockSize),f j)=∑ b∈range n,∑ j∈range blockSize,f (b*blockSize+j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

private def tailReceiptCharge (a b : ℕ) : ℕ :=
  (a-b)+(b-a)*22727273

private def pageVariation (word b : ℕ) : ℕ :=
  let page := tailPage word (64*b) 65
  ((List.range 64).map fun j =>
    tailReceiptCharge (readDigit page 128 (64-j)) (readDigit page 128 (63-j))).sum

private def endVariation (word : ℕ) : ℕ :=
  let page := tailPage word (557*64) 30
  ((List.range 30).map fun j =>
    tailReceiptCharge (readDigit page 128 (29-j)) (if j+1<30 then readDigit page 128 (28-j) else 0)).sum

private theorem pageVariation_eq (word b : ℕ) (live : b < 557) :
    pageVariation word b = ∑ j∈range 64,
      tailReceiptCharge (tailAt word (b*64+j)) (tailAt word (b*64+j+1)) := by
  unfold pageVariation
  rw [listSum_eq]
  apply sum_congr rfl
  intro j hj
  have valid := mem_range.mp hj
  rw [show b*64=64*b by omega,show 64*b+j+1=64*b+(j+1) by omega]
  rw [show 64-j=65-1-j by omega,tailPage_at (by omega) (by omega),
      show 63-j=65-1-(j+1) by omega,tailPage_at (by omega) (by omega)]

private theorem endVariation_eq (word : ℕ) :
    endVariation word = ∑ j∈range 30,
      tailReceiptCharge (tailAt word (557*64+j)) (tailAt word (557*64+j+1)) := by
  unfold endVariation
  rw [listSum_eq]
  apply sum_congr rfl
  intro j hj
  have valid := mem_range.mp hj
  rw [show 29-j=30-1-j by omega,tailPage_at (by decide) valid]
  by_cases next : j+1<30
  · rw [ite_eq_left next,show 28-j=30-1-(j+1) by omega,tailPage_at (by decide) next,
      Nat.add_assoc]
  · have terminal : ¬557*64+j+1<35678 := by omega
    have zero : tailAt word (557*64+j+1)=0 := by simp only [tailAt,reverseTailAt,ite_eq_right terminal]
    rw [ite_eq_right next,zero]

private theorem variation_eq (word : ℕ) :
    (∑ j∈range 35678,tailReceiptCharge (tailAt word j) (tailAt word (j+1))) =
      ((List.range 557).map (pageVariation word)).sum+endVariation word := by
  let charge := fun j => tailReceiptCharge (tailAt word j) (tailAt word (j+1))
  change (∑ j∈range (557*64+30),charge j) = _
  rw [sum_range_add charge (557*64) 30,sumBlocks charge 557 64]
  rw [listSum_eq 557 (pageVariation word),endVariation_eq word]
  apply congrArg₂ Nat.add
  · apply sum_congr rfl
    intro b hb
    exact (pageVariation_eq word b (mem_range.mp hb)).symm
  · rfl

private def pagePeakCheck (word start length : ℕ) : Bool :=
  let page := tailPage word start length
  (List.range length).all fun j => decide (readDigit page 128 (length-1-j) ≤ tailPeak)

private theorem pagePeakCheck_sound {word start length : ℕ} (fits : start+length ≤ 35678)
    (checked : pagePeakCheck word start length=true) {j : ℕ} (live : j < length) :
    tailAt word (start+j) ≤ tailPeak := by
  have localCheck := List.all_eq_true.mp checked j (List.mem_range.mpr live)
  rw [←tailPage_at fits live]
  exact of_decide_eq_true localCheck

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

theorem tailVolumeTapePaid :
    (∑ j∈range 35678,((tailAt tailWord j-tailAt tailWord (j+1))+
      (tailAt tailWord (j+1)-tailAt tailWord j)*22727273)) ≤ tailVariationReceipt := by
  change (∑ j∈range 35678,tailReceiptCharge (tailAt tailWord j) (tailAt tailWord (j+1))) ≤ _
  rw [variation_eq]
  decide +kernel

private theorem tailPagesPaid :
    (List.range 557).all (fun b=>pagePeakCheck tailWord (64*b) 64)=true := by decide +kernel

private theorem tailEndPaid : pagePeakCheck tailWord (557*64) 30=true := by decide +kernel

theorem tailPeakPaid {j : ℕ} (live : j < 35678) : tailAt tailWord j ≤ tailPeak := by
  by_cases early : j < 557*64
  · have page : j/64 < 557 := by omega
    have checked := List.all_eq_true.mp tailPagesPaid (j/64) (List.mem_range.mpr page)
    rw [←Nat.div_add_mod j 64]
    exact pagePeakCheck_sound (by omega) checked (Nat.mod_lt _ (by decide))
  · rw [show j=557*64+(j-557*64) by omega]
    exact pagePeakCheck_sound (by decide) tailEndPaid (by omega)

theorem tailWordWidth : tailWord < 2^(128*35678) := by decide +kernel

theorem actualTailWord : tailWord=packBits 128 16 (reversedWords 35678 (tailAt tailWord)) :=
  (tailAt_packed tailWordWidth).symm

#print axioms tailVolumeTapePaid
#print axioms tailPeakPaid
#print axioms actualTailWord

end OppermannP2.FiniteFeeChord.Zero800.Fixed
