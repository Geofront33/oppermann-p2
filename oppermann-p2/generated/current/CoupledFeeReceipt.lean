import SharpCenteredRateBank
import OppermannP2.HalfTerminalBankReplay

/-! A fee receipt has no dependency on the marked transition that supplied
the price tape. It checks the reciprocal bank, centered tail and count budget. -/

namespace OppermannP2.CoupledFee

open Finset LegendreP2
open LegendreP2.MarkBuckets (bucket)
open LegendreP2.FiniteSieve
open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket
open HalfTerminalQuadratic.CommonScaleFee (reciprocalTicks)
open SimdWords (digit)
open HalfTerminalFive (feeMassFrom_le_of_tail)
open HalfJoint (grossWord squareWordsOdd)

def packetCount (height : ℕ) : ℕ := (height-3200+127)/128

def packetPrice (amounts : Array ℕ) (i : ℕ) : ℕ := amounts[i]?.getD 0

structure FeeRates where
  capacity : ℕ
  principalWord : ℕ→ℕ
  fallWord : ℕ→ℕ
  principalAt : ∀ {i j}, i<capacity → j<128 →
    digit (principalWord i) (127-j)=reciprocalTicks (3200+128*i+j)
  fallAt : ∀ {i j}, i<capacity → j<128 →
    digit (fallWord i) (127-j)=fallTicks (3200+128*i) (3200+128*i+j)

def stockRates : FeeRates :=
  ⟨217, RateBank.principalWord, RateBank.fallWord, RateBank.recipAt, RateBank.fallAt⟩

def packetCheckUsing (bank : FeeRates) (prices : Prices) (height : ℕ) (amounts : Array ℕ) (i : ℕ) : Bool :=
  prices.connected height i &&
    (packet i (span height i) (prices.word i) (bank.principalWord i)
      (bank.fallWord i) == some (packetPrice amounts i))

def packetCheck := packetCheckUsing stockRates

def tailTotal (height : ℕ) (amounts : Array ℕ) : ℕ :=
  ∑ i ∈ range (packetCount height), packetPrice amounts i

def headTotal (fee : ℕ → ℕ) : ℕ :=
  lowWordFromBank (fun k => if k<1792 then 0 else fee k) + middleWord fee

theorem mass_of_packets_using {height head tail debit : ℕ} (bank : FeeRates)
    (prices : Prices) (amounts : Array ℕ) (live : 3200 ≤ height)
    (fits : packetCount height ≤ bank.capacity)
    (each : ∀ i < packetCount height, packetCheckUsing bank prices height amounts i = true)
    (paid : tailTotal height amounts ≤ centeredPrecision*tail)
    (head_eq : headTotal (prices.fee height) = head) (room : head+tail ≤ debit) :
    (∑ p ∈ bucket 1792 height, (prices.fee height (smallScore p):ℝ)/p) ≤ (debit:ℝ) := by
  have atIndex (i : ℕ) (inside : i < packetCount height) :
      tailPart (height-3200) (prices.fee height) (128*i) (span height i) = packetPrice amounts i := by
    obtain ⟨linked, accepted⟩ := Bool.and_eq_true_iff.mp (each i inside)
    have inBank := inside.trans_le fits
    have inPacket (j : ℕ) (here : j < span height i) : j < 128 :=
      here.trans_le (Nat.min_le_left _ _)
    exact packet_eq (fun j here => bank.principalAt inBank (inPacket j here))
      (fun j here => bank.fallAt inBank (inPacket j here)) (beq_iff_eq.mp accepted)
      (fun _ here => Prices.reads_at live linked here)
  have tailBound := tail_le_of_packets (packetPrice amounts) live atIndex paid
  have total := feeMassFrom_le_of_tail (Z:=1792) (by decide) (by decide) live (prices.fee height)
    tailBound
  rw [lowWord_eq_bank, ← headTotal, head_eq] at total
  exact total.trans (Nat.cast_le.mpr room)

theorem mass_of_packets {height head tail debit : ℕ} (prices : Prices) (amounts : Array ℕ)
    (live : 3200 ≤ height) (fits : packetCount height ≤ 217)
    (each : ∀ i < packetCount height, packetCheck prices height amounts i = true)
    (paid : tailTotal height amounts ≤ centeredPrecision*tail)
    (head_eq : headTotal (prices.fee height) = head) (room : head+tail ≤ debit) :
    (∑ p ∈ bucket 1792 height, (prices.fee height (smallScore p):ℝ)/p) ≤ (debit:ℝ) :=
  mass_of_packets_using stockRates prices amounts live fits each paid head_eq room

/-- The same positive reserve and density comparison as the released finite
count theorem, paired with the new checked reciprocal mass. -/
structure RowReceipt (lo hi base debit reserve : ℕ) (fee : ℕ → ℕ) : Prop where
  mass : (∑ p ∈ bucket 1792 (hi-400), (fee (smallScore p):ℝ)/p) ≤ (debit:ℝ)
  room : debit + squareWordsOdd lo hi 14 (hi-400) Grid.Q + reserve ≤ grossWord base hi (hi-400)
  positive : 0 < reserve*(hi-400)
  count : 2*Grid.Q*(hi-1200) ≤ 3421467*reserve*(hi-400)

#print axioms mass_of_packets

end OppermannP2.CoupledFee
