import Payment800Funding

/-! Funding for the common zero-trim words that always read the eligible
saved stage. The head sums include 1120 raw units for rounding the bank. -/

namespace OppermannP2.FiniteFeeChord.Zero800

def fixedBill0 : ChordBill := { bill0 with variation := 246651553706087400145748 }
def fixedBill1 : ChordBill := { bill1 with variation := 246651553739415054958289 }
def fixedBill2 : ChordBill := { bill2 with variation := 246651553766747963191354 }
def fixedBill3 : ChordBill := { bill3 with variation := 246651553789522255625485 }

def fixedRowBill (i : ℕ) : ChordBill :=
  if i ≤ 137 then fixedBill0 else if i ≤ 275 then fixedBill1 else if i ≤ 413 then fixedBill2 else fixedBill3

def fixedExtraCount : ℕ := 7318858
def fixedRetainedCount : ℕ := originalCount+fixedExtraCount
def fixedCountDivisor : ℕ := 1411829

theorem fixedRowBill_live {i : ℕ} (inside : i ≤ 551) :
    (fixedRowBill i).first ≤ i ∧ i ≤ (fixedRowBill i).first+(fixedRowBill i).steps ∧
      0 < (fixedRowBill i).steps := by
  unfold fixedRowBill
  split_ifs
  · change 0 ≤ i ∧ i ≤ 137 ∧ 0 < 137
    omega
  · change 137 ≤ i ∧ i ≤ 275 ∧ 0 < 138
    omega
  · change 275 ≤ i ∧ i ≤ 413 ∧ 0 < 138
    omega
  · change 413 ≤ i ∧ i ≤ 551 ∧ 0 < 138
    omega

private theorem fixedEndpoint {b : ChordBill} {tail : ℕ → ℕ} {i cap : ℕ} {expected : ℤ}
    (directed : tail i ≤ cap)
    (checked : expected*(commonPaymentScale:ℤ) ≤ fundedReserve b (fun _=>cap) i) :
    expected*(commonPaymentScale:ℤ) ≤ fundedReserve b tail i := by
  apply checked.trans
  unfold fundedReserve
  have h : (tail i:ℤ) ≤ cap := by exact_mod_cast directed
  have c := mul_le_mul_of_nonneg_left h (show (0:ℤ) ≤ commonChordWidth by positivity)
  linarith only [c]

theorem fixedRoom800 {tail : ℕ → ℕ}
    (curve0 : ∀ j, j+2 ≤ 137 → -(2704751416*(feeTicks:ℤ)) ≤
      (tail (j+2):ℤ)-2*(tail (j+1):ℤ)+tail j)
    (curve1 : ∀ j, 137 ≤ j → j+2 ≤ 275 → -(2188076042*(feeTicks:ℤ)) ≤
      (tail (j+2):ℤ)-2*(tail (j+1):ℤ)+tail j)
    (curve2 : ∀ j, 275 ≤ j → j+2 ≤ 413 → -(1798950900*(feeTicks:ℤ)) ≤
      (tail (j+2):ℤ)-2*(tail (j+1):ℤ)+tail j)
    (curve3 : ∀ j, 413 ≤ j → j+2 ≤ 551 → -(1507767487*(feeTicks:ℤ)) ≤
      (tail (j+2):ℤ)-2*(tail (j+1):ℤ)+tail j)
    (at0 : tail 0 ≤ 2257533099114476834767654132)
    (at137 : tail 137 ≤ 2682542301736166631884941894)
    (at275 : tail 275 ≤ 3069079914488966601979227997)
    (at413 : tail 413 ≤ 3421289606025723975248711194)
    (at551 : tail 551 ≤ 3744736230858935500290995364)
    {i : ℕ} (inside : i ≤ 551) :
    paymentDebit (fixedRowBill i) (tail i) i+zeroSquareWords (paymentHeight i)+fixedRetainedCount ≤ baseAmount := by
  have size : (paymentHeight i:ℤ) ≤ 51200 := by unfold paymentHeight; omega
  have heightCredit : (fixedExtraCount:ℤ)*paymentHeight i*commonPaymentScale ≤
      ((fixedExtraCount:ℤ)*51200)*commonPaymentScale :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left size (by positivity)) (by positivity)
  have a0 : (81481806213674:ℤ)*commonPaymentScale ≤ fundedReserve fixedBill0 tail 0 :=
    fixedEndpoint at0 (by decide +kernel)
  have b0 : (59245193262914:ℤ)*commonPaymentScale ≤ fundedReserve fixedBill0 tail 137 :=
    fixedEndpoint at137 (by decide +kernel)
  have a1 : (59420356951349:ℤ)*commonPaymentScale ≤ fundedReserve fixedBill1 tail 137 :=
    fixedEndpoint at137 (by decide +kernel)
  have b1 : (38461134383185:ℤ)*commonPaymentScale ≤ fundedReserve fixedBill1 tail 275 :=
    fixedEndpoint at275 (by decide +kernel)
  have a2 : (38562208197496:ℤ)*commonPaymentScale ≤ fundedReserve fixedBill2 tail 275 :=
    fixedEndpoint at275 (by decide +kernel)
  have b2 : (18877490147901:ℤ)*commonPaymentScale ≤ fundedReserve fixedBill2 tail 413 :=
    fixedEndpoint at413 (by decide +kernel)
  have a3 : (18937664634284:ℤ)*commonPaymentScale ≤ fundedReserve fixedBill3 tail 413 :=
    fixedEndpoint at413 (by decide +kernel)
  have b3 : (374725537686:ℤ)*commonPaymentScale ≤ fundedReserve fixedBill3 tail 551 :=
    fixedEndpoint at551 (by decide +kernel)
  unfold fixedRowBill
  split_ifs with h0 h1 h2
  · apply paymentRoomOfReserve
      (by change 0 ≤ i; omega : fixedBill0.first ≤ i) h0 (by decide) (by decide) (by decide)
    exact heightCredit.trans (fundedChordInterior (b:=fixedBill0) (error:=2704751416)
      (target:=(fixedExtraCount:ℤ)*51200) (by decide) (by decide)
      (fun j _ r=>curve0 j r) a0 b0 (by decide +kernel) (by change 0 ≤ i; omega) h0)
  · apply paymentRoomOfReserve
      (by change 137 ≤ i; omega) h1 (by decide) (by decide) (by decide)
    exact heightCredit.trans (fundedChordRight (b:=fixedBill1) (error:=2188076042)
      (target:=(fixedExtraCount:ℤ)*51200) (by decide) (by decide)
      curve1 a1 b1 (by decide +kernel) (by decide +kernel)
      (by change 137 ≤ i; omega) h1)
  · apply paymentRoomOfReserve
      (by change 275 ≤ i; omega) h2 (by decide) (by decide) (by decide)
    exact heightCredit.trans (fundedChordRight (b:=fixedBill2) (error:=1798950900)
      (target:=(fixedExtraCount:ℤ)*51200) (by decide) (by decide)
      curve2 a2 b2 (by decide +kernel) (by decide +kernel)
      (by change 275 ≤ i; omega) h2)
  · apply paymentRoomOfReserve
      (by change 413 ≤ i; omega) inside (by decide) (by decide) (by decide)
    exact heightCredit.trans (fundedChordRight (b:=fixedBill3) (error:=1507767487)
      (target:=(fixedExtraCount:ℤ)*51200) (by decide) (by decide)
      curve3 a3 b3 (by decide +kernel) (by decide +kernel)
      (by change 413 ≤ i; omega) inside)

#print axioms fixedRoom800

end OppermannP2.FiniteFeeChord.Zero800
