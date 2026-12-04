import OppermannP2.Analytic.D9CoarseVerified926Wide
import OppermannP2.Analytic.D9RunReceiptsHeight
import OppermannP2.Analytic.D9TerminalPairsBank926Wide

/-! Retime the checked 926 run ledger and reuse the same aligned pair bank. -/

namespace OppermannP2.D9Terminal.H926Wide

open Finset FineD9 SievePointwise
open BrunBudget D9CoarseProfile
open HalfTable (scale halfTableVolume)
open HalfTable.Packed (expandQuarter)
open HalfTable.Packed.HighReadout
open HalfTable.Packed.TerminalCutoff374 (table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open LegendreP2.DyadicPrimeMass (boundary)
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

theorem verified_height_of_books {n h B T S F : ℕ} (first : 926≤h) (last : h<941)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (rough_bound : B ≤ scale-expandQuarter physical false (offset h))
    (top_bound : (∑ i∈Ico 436 457,markedBitWords (expandQuarter physical) (offset h) 374 1826 i) ≤ T)
    (space : ℕ→ℕ) (space_total : (∑ i∈Ico 93 436,space i) ≤ S)
    (space_sound : ∀ A i, 1999≤n → (A=n^2 ∨ A=n*(n+1)) → i∈Ico 93 436 →
      (2:ℕ)^(4*h) ≤ (n^2+2*n)^4 →
      |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 1826)| ≤
        value (space i)*halfTableVolume n 374)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1826*halfTableVolume n 374 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (4*(h+1):ℕ) 1826 m)
    (margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 1826/scale:ℕ):ℤ) -
      ((8310453999427+S+T:ℕ):ℤ) - dyadicSquareDebit (4*h) 374 scale+F) :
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
    (J:=4*(h+1)) (z:=374) (Y:=1826) («width»:=28913) (offset:=offset h) (split:=436)
    (F:=F) (B:=B) (H:=8310453999427) (S:=S) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic space
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    rough_bound harmonic_exact.le space_total top_bound margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (374/4) ((1826-1)/4) := by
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

noncomputable def runSpatialAt (H i : ℕ) : ℕ := productWord (heightWord (H-926)) (runSpatial i)

theorem runSpatialAt_sound {n A i H : ℕ} (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 926≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 93 436) :
    |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 1826)| ≤
      value (runSpatialAt H i)*halfTableVolume n 374 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_height Registry926Wide.checked Registry926Wide.lookup physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))

theorem runSpatialAt_total (H : ℕ) :
    (∑ i∈Ico 93 436,runSpatialAt H i)≤productWord (heightWord (H-926)) 213903760529+343 :=
  sum_height_words_le (Ico 93 436) runSpatial runSpatial_total.le

private def lowerTail : ℕ := packedLowerTail% physical,5340
private def upperTail : ℕ := packedUpperTail% physical,7085
private def roughAt (h : ℕ) : ℕ := roughRead lowerTail 5340 h
private def markAt (h : ℕ) : ℕ := topRead upperTail 7085 h 1826 436

private theorem rough_bound {first h : ℕ} (higher : first≤h) (past : h<941) :
    roughAt first ≤ scale-expandQuarter physical false (offset h) := by
  have at_first := rough_eq (words:=physical) (tail:=lowerTail) (start:=5340) (h:=first)
    (by rfl) (by unfold offset; omega)
  apply at_first.ge.trans
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone higher) (by unfold offset; omega)) _

private theorem mark_bound {first h : ℕ} (known : 926 ≤ first) (higher : first ≤ h) (past : h < 941) :
    (∑ i∈Ico 436 457,markedBitWords (expandQuarter physical) (offset h) 374 1826 i) ≤ markAt first := by
  have concrete := top_le (words:=physical) (tail:=upperTail) (start:=7085) (h:=h) (z:=374) (Y:=1826) (split:=436)
    (by rfl) (by unfold offset; omega) (by decide)
  exact concrete.trans (topRead_le_at_left (words:=physical) (tail:=upperTail) (start:=7085)
    (first:=first) (h:=h) (Y:=1826) (split:=436) ordered_table (by rfl) higher
    (by unfold offset; omega) (by unfold offset; omega))

private theorem charge939 :
    167685939028 ≤ ∑ i∈range 14,shortPairRow 374 939 3760 1826 142 i := by
  decide +kernel

private theorem refund939 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^3756≤((n+1)^2-1)^4) (enough : 3760≤J) :
    (167685939028:ℝ)*1826*halfTableVolume n 374 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 1826 m := by
  apply shortPair_refund_read (h:=939) (J₀:=3760) (rows:=14) (cols:=142) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge939
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

theorem scaled927_endpoint :
    (((roughAt 927*initialWord (4*928) 1826/scale:ℕ):ℤ) -
      ((8310453999427+164942347885+markAt 927:ℕ):ℤ)-((1:ℕ):ℤ)+((137241344981:ℕ):ℤ)) =
       34256472852 := by decide +kernel

theorem scaled928_endpoint :
    (((roughAt 928*initialWord (4*931) 1826/scale:ℕ):ℤ) -
      ((8310453999427+127188044316+markAt 928:ℕ):ℤ)-((1:ℕ):ℤ)+((137241344981:ℕ):ℤ)) =
       16975260813 := by decide +kernel

theorem scaled931_endpoint :
    (((roughAt 931*initialWord (4*935) 1826/scale:ℕ):ℤ) -
      ((8310453999427+58315926569+markAt 931:ℕ):ℤ)-((1:ℕ):ℤ)+((137241344981:ℕ):ℤ)) =
       16263297069 := by decide +kernel

theorem scaled935_endpoint :
    (((roughAt 935*initialWord (4*938) 1826/scale:ℕ):ℤ) -
      ((8310453999427+20617793786+markAt 935:ℕ):ℤ)-((1:ℕ):ℤ)+((137241344981:ℕ):ℤ)) =
       4787710533 := by decide +kernel

theorem scaled938_endpoint :
    (((roughAt 938*initialWord (4*939) 1826/scale:ℕ):ℤ) -
      ((8310453999427+9453300318+markAt 938:ℕ):ℤ)-((1:ℕ):ℤ)+((137241344981:ℕ):ℤ)) =
       2358973866 := by decide +kernel

theorem scaled939_endpoint :
    (((roughAt 939*initialWord (4*940) 1826/scale:ℕ):ℤ) -
      ((8310453999427+7289491122+markAt 939:ℕ):ℤ)-((1:ℕ):ℤ)+((167685939028:ℕ):ℤ)) =
       17485559739 := by decide +kernel

theorem scaled940_endpoint :
    (((roughAt 940*initialWord (4*941) 1826/scale:ℕ):ℤ) -
      ((8310453999427+5620966138+markAt 940:ℕ):ℤ)-((1:ℕ):ℤ)+((167685939028:ℕ):ℤ)) =
       1615633862 := by decide +kernel

private theorem verified_scaled_cell {n h first past S F : ℕ} (anchorUsed : 926≤first)
    (loHeight : first≤h) (to_ : h<past) (pastValid : past≤941)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (paid : productWord (heightWord (first-926)) 213903760529+343 ≤ S)
    (pairs : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1826*halfTableVolume n 374 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (4*(h+1):ℕ) 1826 m)
    (positive : (0:ℤ)<((roughAt first*initialWord (4*past) 1826/scale:ℕ):ℤ) -
      ((8310453999427+S+markAt first:ℕ):ℤ)-((1:ℕ):ℤ)+(F:ℤ)) : HoldsAt n := by
  have square := square_debit_le_at_left (show 4*926≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*926) 374 scale≤1)
  refine verified_height_of_books (anchorUsed.trans loHeight) (to_.trans_le pastValid) lo hi
    (rough_bound loHeight (to_.trans_le pastValid)) (mark_bound anchorUsed loHeight (to_.trans_le pastValid))
    (runSpatialAt first) ((runSpatialAt_total first).trans paid) ?_ pairs
    (integer_margin_of_right to_ le_rfl le_rfl square positive)
  intro A i hn side inside lower
  exact runSpatialAt_sound hn side anchorUsed
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 loHeight)).trans lower) inside

theorem verified_after927_height {n h : ℕ} (first : 927≤h) (past : h<941)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases before928 : h<928
  · refine verified_scaled_cell (first:=927) (past:=928) (S:=164942347885) (F:=137241344981)
      (by decide) first before928 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled927_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3704≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before931 : h<931
  · refine verified_scaled_cell (first:=928) (past:=931) (S:=127188044316) (F:=137241344981)
      (by decide) (le_of_not_gt before928) before931 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled928_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3704≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before935 : h<935
  · refine verified_scaled_cell (first:=931) (past:=935) (S:=58315926569) (F:=137241344981)
      (by decide) (le_of_not_gt before931) before935 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled931_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3704≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before938 : h<938
  · refine verified_scaled_cell (first:=935) (past:=938) (S:=20617793786) (F:=137241344981)
      (by decide) (le_of_not_gt before935) before938 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled935_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3704≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before939 : h<939
  · refine verified_scaled_cell (first:=938) (past:=939) (S:=9453300318) (F:=137241344981)
      (by decide) (le_of_not_gt before938) before939 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled938_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3704≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before940 : h<940
  · refine verified_scaled_cell (first:=939) (past:=940) (S:=7289491122) (F:=167685939028)
      (by decide) (le_of_not_gt before939) before940 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled939_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3756≤4*h by omega)).trans raw
    exact refund939 large left rawAt (by omega)
  refine verified_scaled_cell (first:=940) (past:=941) (S:=5620966138) (F:=167685939028)
      (by decide) (le_of_not_gt before940) past (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled940_endpoint]; decide)
  intro A large left raw
  have rawAt := (Nat.pow_le_pow_right (by decide) (show 3756≤4*h by omega)).trans raw
  exact refund939 large left rawAt (by omega)

theorem verified_through941 {n : ℕ} (lo : 2^926≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^941) : HoldsAt n := by
  by_cases earlier : (n+1)^2-1<2^927
  · exact verified lo earlier
  exact of_binary_height_cells (fun _ => verified_after927_height) (le_of_not_gt earlier) hi

#print axioms runSpatialAt_sound
#print axioms scaled927_endpoint
#print axioms scaled928_endpoint
#print axioms scaled931_endpoint
#print axioms scaled935_endpoint
#print axioms scaled938_endpoint
#print axioms scaled939_endpoint
#print axioms scaled940_endpoint
#print axioms verified_through941

end OppermannP2.D9Terminal.H926Wide
