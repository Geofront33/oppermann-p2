import OppermannP2.Analytic.D8Pilot1968
import OppermannP2.Analytic.AdaptiveD9FastMarker
import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.FastPowers

/-! Check the unchanged marking fee without importing the old D8 pair choices. -/

namespace OppermannP2.D8Pilot1968

open Finset
open AdaptiveD9CompactBand1968Through1972 (columns)
open AdaptiveD9CompactRows.MarkersAt192 (markerBank)
open AdaptiveD9CompactMarkerBank.AtCutoff (fastMarkWord fastMarkWord_eq)

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 10000000

abbrev fastPower := AdaptiveD9CompactBand2000Through2008.fastPackedPower

theorem fastPower_sound (m : ℤ) : BrunBudget.PowerWord m 32 (fastPower m) := by
  change BrunBudget.PowerWord m 32 (AdaptiveD9CompactBand2000Through2008.fastPackedPower m)
  rw [AdaptiveD9CompactBand2000Through2008.fastPackedPower_eq]
  exact AdaptiveD9CompactBand2000Through2008.packedPower_certified m

def fastMarked (k : Fin 4) (i : ℕ) : ℕ :=
  match columns i with
  | none => FineD9.markedBitWords (tables k 192) 0 192 (trim k) i
  | some col => fastMarkWord true markerBank fastPower (localHeight k) (trim k) i col

theorem fastMarked_eq (k : Fin 4) (i : ℕ) : fastMarked k i = markedFor fastPower k i := by
  unfold fastMarked
  rw [markedFor_eq fastPower k i rfl]
  cases columns i with
  | none => rfl
  | some col => simp only [markedForOn,fastMarkWord_eq]

/-- The old marker switches from the analytic bound to the table bound
at position 219, identically for all four heights. -/
def markedBill (k : Fin 4) (i : ℕ) : ℕ :=
  if i < 219 then fastMarked k i
  else FineD9.markedBitWords (tables k 192) 0 192 (trim k) i


def markChunk (k : Fin 4) (first count : ℕ) : ℕ :=
  (List.ofFn (fun i : Fin count => markedBill k (first+i.val))).sum

theorem markChunk_eq (k : Fin 4) (first count : ℕ) :
    markChunk k first count = ∑ i ∈ Ico first (first+count), markedBill k i := by
  unfold markChunk
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  rw [Finset.sum_range,List.sum_ofFn]

private def upper (k : Fin 4) (j : ℕ) : ℕ := ((#[#[1966077495550, 1401751853118, 1060017172476, 844617486132, 718147580343, 622512326173, 525602324615, 439900175034, 356681521707, 300766937937, 295095447891, 178185960007, 658102484], #[1965945660665, 1401580817395, 1059718148098, 844100167342, 717318876257, 621818674624, 524977771154, 439299437483, 356193330918, 299670435019, 293499268012, 177064757248, 648642851], #[1966437446299, 1402039483838, 1060071543562, 844284260170, 717288196112, 622010675017, 525329404439, 439792966658, 356936171976, 300205155819, 294749544604, 181523016944, 1148105183], #[1966326542298, 1401893185697, 1059813840041, 843838094900, 716573056557, 621411403228, 524789551064, 439272886660, 356510942757, 299276844133, 293344570533, 180388259049, 1136203928]] : Array (Array ℕ))[k.val]!)[j]!

private def chunkSize (j : ℕ) : ℕ := if j<12 then 16 else 1

private theorem chunk_add (k : Fin 4) (first left right : ℕ) :
    markChunk k first (left+right) = markChunk k first left+markChunk k (first+left) right := by
  simp_rw [markChunk_eq]
  simpa only [Nat.add_assoc] using (sum_Ico_consecutive (markedBill k)
    (Nat.le_add_right first left) (Nat.le_add_right (first+left) right)).symm

private theorem consecutive_chunks (k : Fin 4) (t : ℕ) :
    markChunk k 48 (16*t) = ∑ j ∈ range t, markChunk k (48+16*j) 16 := by
  induction t with
  | zero => simp [markChunk]
  | succ t ih => rw [Nat.mul_succ,chunk_add,ih,Finset.sum_range_succ]

private theorem grouped_price (k : Fin 4) :
    (∑ i ∈ Icc 48 ((trim k-1)/4), markedBill k i) =
      ∑ j ∈ range 13, markChunk k (48+16*j) (chunkSize j) := by
  have last : ∀ k : Fin 4, (trim k-1)/4=240 := by decide +kernel
  let pay (j : ℕ) := markChunk k (48+16*j) (chunkSize j)
  have first : (∑ j ∈ range 12, markChunk k (48+16*j) 16) = ∑ j ∈ range 12, pay j :=
    sum_congr rfl (fun j hj => by unfold pay; rw [chunkSize,ite_eq_left (mem_range.mp hj)])
  calc
    _ = markChunk k 48 193 := by
      rw [last,←Finset.Ico_add_one_right_eq_Icc (48:ℕ) 240]
      exact (markChunk_eq k 48 193).symm
    _ = markChunk k 48 (16*12)+pay 12 := chunk_add k 48 (16*12) 1
    _ = (∑ j ∈ range 12, pay j)+pay 12 :=
      congrArg (· + pay 12) ((consecutive_chunks k 12).trans first)
    _ = _ := (Finset.sum_range_succ pay 12).symm

private theorem total_upper : ∀ k : Fin 4, (∑ j ∈ range 13, upper k j) = pilotMark k := by
  decide +kernel

private theorem chunk0 (k : Fin 4) :
    markChunk k (48+16*0) (chunkSize 0) ≤ upper k 0 := by
  fin_cases k <;> decide +kernel

#print axioms chunk0

private theorem chunk1 (k : Fin 4) :
    markChunk k (48+16*1) (chunkSize 1) ≤ upper k 1 := by
  fin_cases k <;> decide +kernel

#print axioms chunk1

private theorem chunk2 (k : Fin 4) :
    markChunk k (48+16*2) (chunkSize 2) ≤ upper k 2 := by
  fin_cases k <;> decide +kernel

#print axioms chunk2

private theorem chunk3 (k : Fin 4) :
    markChunk k (48+16*3) (chunkSize 3) ≤ upper k 3 := by
  fin_cases k <;> decide +kernel

#print axioms chunk3

private theorem chunk4 (k : Fin 4) :
    markChunk k (48+16*4) (chunkSize 4) ≤ upper k 4 := by
  fin_cases k <;> decide +kernel

#print axioms chunk4

private theorem chunk5 (k : Fin 4) :
    markChunk k (48+16*5) (chunkSize 5) ≤ upper k 5 := by
  fin_cases k <;> decide +kernel

#print axioms chunk5

private theorem chunk6 (k : Fin 4) :
    markChunk k (48+16*6) (chunkSize 6) ≤ upper k 6 := by
  fin_cases k <;> decide +kernel

#print axioms chunk6

private theorem chunk7 (k : Fin 4) :
    markChunk k (48+16*7) (chunkSize 7) ≤ upper k 7 := by
  fin_cases k <;> decide +kernel

#print axioms chunk7

private theorem chunk8 (k : Fin 4) :
    markChunk k (48+16*8) (chunkSize 8) ≤ upper k 8 := by
  fin_cases k <;> decide +kernel

#print axioms chunk8

private theorem chunk9 (k : Fin 4) :
    markChunk k (48+16*9) (chunkSize 9) ≤ upper k 9 := by
  fin_cases k <;> decide +kernel

#print axioms chunk9

private theorem chunk10 (k : Fin 4) :
    markChunk k (48+16*10) (chunkSize 10) ≤ upper k 10 := by
  fin_cases k <;> decide +kernel

#print axioms chunk10

private theorem chunk11 (k : Fin 4) :
    markChunk k (48+16*11) (chunkSize 11) ≤ upper k 11 := by
  fin_cases k <;> decide +kernel

#print axioms chunk11

private theorem chunk12 (k : Fin 4) :
    markChunk k (48+16*12) (chunkSize 12) ≤ upper k 12 := by
  fin_cases k <;> decide +kernel

#print axioms chunk12

private theorem chunks (k : Fin 4) (j : Fin 13) :
    markChunk k (48+16*j.val) (chunkSize j.val) ≤ upper k j.val := by
  fin_cases j
  · exact chunk0 k
  · exact chunk1 k
  · exact chunk2 k
  · exact chunk3 k
  · exact chunk4 k
  · exact chunk5 k
  · exact chunk6 k
  · exact chunk7 k
  · exact chunk8 k
  · exact chunk9 k
  · exact chunk10 k
  · exact chunk11 k
  · exact chunk12 k

theorem marker_check (k : Fin 4) : (∑ i ∈ Icc 48 ((trim k-1)/4),
    min (markedFor fastPower k i) (FineD9.markedBitWords (tables k 192) 0 192 (trim k) i)) ≤ pilotMark k := by
  have chosen (i : ℕ) : min (markedFor fastPower k i)
      (FineD9.markedBitWords (tables k 192) 0 192 (trim k) i) ≤ markedBill k i := by
    unfold markedBill
    split
    · rw [fastMarked_eq]
      exact min_le_left ..
    · exact min_le_right ..
  have total : (∑ i ∈ Icc 48 ((trim k-1)/4), markedBill k i) ≤ pilotMark k := by
    rw [grouped_price,←total_upper k]
    exact sum_le_sum fun j hj => chunks k ⟨j,mem_range.mp hj⟩
  exact (sum_le_sum (fun i _ => chosen i)).trans total

#print axioms marker_check

end
end OppermannP2.D8Pilot1968
