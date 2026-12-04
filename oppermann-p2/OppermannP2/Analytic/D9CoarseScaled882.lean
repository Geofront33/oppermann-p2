import OppermannP2.Analytic.D9CoarseVerified882
import OppermannP2.Analytic.D9RunReceiptsHeight
import OppermannP2.Analytic.D9TerminalPairsBank871

/-! Retime the checked 882 run ledger and reuse the same aligned pair bank. -/

namespace OppermannP2.D9Terminal.H882

open Finset FineD9 SievePointwise
open H871 (shortPairRow shortPair_refund_read)
open BrunBudget D9CoarseProfile
open HalfTable (scale halfTableVolume)
open HalfTable.Packed (expandQuarter)
open HalfTable.Packed.HighReadout
open HalfTable.Packed.TerminalCutoff341 (table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open LegendreP2.DyadicPrimeMass (boundary)
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

theorem verified_height_of_books {n h B T S F : ℕ} (first : 882≤h) (last : h<892)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (rough_bound : B ≤ scale-expandQuarter physical false (offset h))
    (top_bound : (∑ i∈Ico 414 435,markedBitWords (expandQuarter physical) (offset h) 341 1738 i) ≤ T)
    (space : ℕ→ℕ) (space_total : (∑ i∈Ico 85 414,space i) ≤ S)
    (space_sound : ∀ A i, 1999≤n → (A=n^2 ∨ A=n*(n+1)) → i∈Ico 85 414 →
      (2:ℕ)^(4*h) ≤ (n^2+2*n)^4 →
      |halfTentRectangle n A (upperModuli 341 (level i)) (primesInBit anchor i) sieveSign (weight 1738)| ≤
        value (space i)*halfTableVolume n 341)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1738*halfTableVolume n 341 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 341),halfTent n A m*refund (4*(h+1):ℕ) 1738 m)
    (margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 1738/scale:ℕ):ℤ) -
      ((8444822482229+S+T:ℕ):ℤ) - dyadicSquareDebit (4*h) 341 scale+F) :
    HoldsAt n := by
  have large : (2:ℕ)^48≤ n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n h).mp lo))
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hn : 1999≤ n := (by decide : 1999≤ 2^48).trans large
  have raw : 2^(4*h)≤((n+1)^2-1)^4 := (quarter_score_le_iff _ h).mpr lo
  have lower : 2^(4*h)≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤ 2^(4*(h+1)) := by
    rw [←window_x,Nat.mul_comm 4 (h+1),pow_mul]
    exact Nat.pow_le_pow_left hi.le 4
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=4*h)
    (J:=4*(h+1)) (z:=341) (Y:=1738) («width»:=28913) (offset:=offset h) (split:=414)
    (F:=F) (B:=B) (H:=8444822482229) (S:=S) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic space
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    rough_bound harmonic_exact.le space_total top_bound margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (341/4) ((1738-1)/4) := by
      obtain ⟨l,r⟩ := mem_Ico.mp inside
      exact mem_Icc.mpr ⟨l,by omega⟩
    exact D9Terminal.one_mark theta (by decide) (by decide) (by decide) inAll (level_fit i)
      snapshot_checked (space_sound A i hn side inside lower)
  · intro A hA
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have npos : 0<n := by omega
    have left : 1≤ A := by
      rcases side with rfl|rfl
      · exact show 0<n^2 by positivity
      · exact show 0<n*(n+1) by positivity
    exact credit A large left raw

noncomputable def runSpatialAt (H i : ℕ) : ℕ := productWord (heightWord (H-882)) (runSpatial i)

theorem runSpatialAt_sound {n A i H : ℕ} (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 882≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 85 414) :
    |halfTentRectangle n A (upperModuli 341 (level i)) (primesInBit anchor i) sieveSign (weight 1738)| ≤
      value (runSpatialAt H i)*halfTableVolume n 341 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_height Registry882.checked Registry882.lookup physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))

theorem runSpatialAt_total (H : ℕ) :
    (∑ i∈Ico 85 414,runSpatialAt H i)≤productWord (heightWord (H-882)) 150389723484+329 :=
  sum_height_words_le (Ico 85 414) runSpatial runSpatial_total.le

private def lowerTail : ℕ := packedLowerTail% physical,5438
private def upperTail : ℕ := packedUpperTail% physical,7095
private def roughAt (h : ℕ) : ℕ := roughRead lowerTail 5438 h
private def markAt (h : ℕ) : ℕ := topRead upperTail 7095 h 1738 414

private theorem rough_bound {first h : ℕ} (higher : first≤h) (past : h<892) :
    roughAt first ≤ scale-expandQuarter physical false (offset h) := by
  have at_first := rough_eq (words:=physical) (tail:=lowerTail) (start:=5438) (h:=first)
    (by rfl) (by unfold offset; omega)
  apply at_first.ge.trans
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone higher) (by unfold offset; omega)) _

private theorem mark_bound {first h : ℕ} (known : 882 ≤ first) (higher : first ≤ h) (past : h < 892) :
    (∑ i∈Ico 414 435,markedBitWords (expandQuarter physical) (offset h) 341 1738 i) ≤ markAt first := by
  have concrete := top_le (words:=physical) (tail:=upperTail) (start:=7095) (h:=h) (z:=341) (Y:=1738) (split:=414)
    (by rfl) (by unfold offset; omega) (by decide)
  exact concrete.trans (topRead_le_at_left (words:=physical) (tail:=upperTail) (start:=7095)
    (first:=first) (h:=h) (Y:=1738) (split:=414) ordered_table (by rfl) higher
    (by unfold offset; omega) (by unfold offset; omega))

private theorem charge889 :
    241258211891 ≤ ∑ i∈range 11,shortPairRow 341 889 3560 1738 138 i := by
  decide +kernel

private theorem refund889 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^3556≤((n+1)^2-1)^4) (enough : 3560≤J) :
    (241258211891:ℝ)*1738*halfTableVolume n 341 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 341),halfTent n A m*refund (J:ℝ) 1738 m := by
  apply shortPair_refund_read (h:=889) (J₀:=3560) (rows:=11) (cols:=138) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge889
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

theorem scaled883_endpoint :
    (((roughAt 883*initialWord (4*885) 1738/scale:ℕ):ℤ) -
      ((8444822482229+115966330123+markAt 883:ℕ):ℤ)-((1:ℕ):ℤ)+((219470396504:ℕ):ℤ)) =
       2057870550 := by decide +kernel

theorem scaled885_endpoint :
    (((roughAt 885*initialWord (4*887) 1738/scale:ℕ):ℤ) -
      ((8444822482229+68953992575+markAt 885:ℕ):ℤ)-((1:ℕ):ℤ)+((219470396504:ℕ):ℤ)) =
       13724959500 := by decide +kernel

theorem scaled887_endpoint :
    (((roughAt 887*initialWord (4*889) 1738/scale:ℕ):ℤ) -
      ((8444822482229+41000289423+markAt 887:ℕ):ℤ)-((1:ℕ):ℤ)+((219470396504:ℕ):ℤ)) =
       5909029087 := by decide +kernel

theorem scaled889_endpoint :
    (((roughAt 889*initialWord (4*891) 1738/scale:ℕ):ℤ) -
      ((8444822482229+24378918083+markAt 889:ℕ):ℤ)-((1:ℕ):ℤ)+((241258211891:ℕ):ℤ)) =
       8174924173 := by decide +kernel

theorem scaled891_endpoint :
    (((roughAt 891*initialWord (4*892) 1738/scale:ℕ):ℤ) -
      ((8444822482229+14495791554+markAt 891:ℕ):ℤ)-((1:ℕ):ℤ)+((241258211891:ℕ):ℤ)) =
       1822587767 := by decide +kernel

private theorem verified_scaled_cell {n h first past S F : ℕ} (anchorUsed : 882≤first)
    (loHeight : first≤h) (to_ : h<past) (pastValid : past≤892)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (paid : productWord (heightWord (first-882)) 150389723484+329 ≤ S)
    (pairs : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1738*halfTableVolume n 341 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 341),halfTent n A m*refund (4*(h+1):ℕ) 1738 m)
    (positive : (0:ℤ)<((roughAt first*initialWord (4*past) 1738/scale:ℕ):ℤ) -
      ((8444822482229+S+markAt first:ℕ):ℤ)-((1:ℕ):ℤ)+(F:ℤ)) : HoldsAt n := by
  have square := square_debit_le_at_left (show 4*882≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*882) 341 scale≤1)
  refine verified_height_of_books (anchorUsed.trans loHeight) (to_.trans_le pastValid) lo hi
    (rough_bound loHeight (to_.trans_le pastValid)) (mark_bound anchorUsed loHeight (to_.trans_le pastValid))
    (runSpatialAt first) ((runSpatialAt_total first).trans paid) ?_ pairs
    (integer_margin_of_right to_ le_rfl le_rfl square positive)
  intro A i hn side inside lower
  exact runSpatialAt_sound hn side anchorUsed
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 loHeight)).trans lower) inside

theorem verified_after883_height {n h : ℕ} (first : 883≤h) (past : h<892)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases before885 : h<885
  · refine verified_scaled_cell (first:=883) (past:=885) (S:=115966330123) (F:=219470396504)
      (by decide) first before885 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled883_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3528≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before887 : h<887
  · refine verified_scaled_cell (first:=885) (past:=887) (S:=68953992575) (F:=219470396504)
      (by decide) (le_of_not_gt before885) before887 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled885_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3528≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before889 : h<889
  · refine verified_scaled_cell (first:=887) (past:=889) (S:=41000289423) (F:=219470396504)
      (by decide) (le_of_not_gt before887) before889 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled887_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3528≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before891 : h<891
  · refine verified_scaled_cell (first:=889) (past:=891) (S:=24378918083) (F:=241258211891)
      (by decide) (le_of_not_gt before889) before891 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled889_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3556≤4*h by omega)).trans raw
    exact refund889 large left rawAt (by omega)
  refine verified_scaled_cell (first:=891) (past:=892) (S:=14495791554) (F:=241258211891)
      (by decide) (le_of_not_gt before891) past (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled891_endpoint]; decide)
  intro A large left raw
  have rawAt := (Nat.pow_le_pow_right (by decide) (show 3556≤4*h by omega)).trans raw
  exact refund889 large left rawAt (by omega)

theorem verified_through892 {n : ℕ} (lo : 2^882≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^892) : HoldsAt n := by
  by_cases earlier : (n+1)^2-1<2^883
  · exact verified lo earlier
  exact of_binary_height_cells (fun _ => verified_after883_height) (le_of_not_gt earlier) hi

#print axioms runSpatialAt_sound
#print axioms scaled883_endpoint
#print axioms scaled885_endpoint
#print axioms scaled887_endpoint
#print axioms scaled889_endpoint
#print axioms scaled891_endpoint
#print axioms verified_through892

end OppermannP2.D9Terminal.H882
