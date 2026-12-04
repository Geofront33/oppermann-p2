import OppermannP2.Analytic.D9CoarseVerified941Wide
import OppermannP2.Analytic.D9RunReceiptsHeight
import OppermannP2.Analytic.D9TerminalPairsBank926Wide

/-! Retime the checked 941 run ledger and reuse the same aligned pair bank. -/

namespace OppermannP2.D9Terminal.H941Wide

open Finset FineD9 SievePointwise
open H926Wide (shortPairRow shortPair_refund_read)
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

theorem verified_height_of_books {n h B T S F : ℕ} (first : 941≤h) (last : h<956)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (rough_bound : B ≤ scale-expandQuarter physical false (offset h))
    (top_bound : (∑ i∈Ico 443 464,markedBitWords (expandQuarter physical) (offset h) 374 1854 i) ≤ T)
    (space : ℕ→ℕ) (space_total : (∑ i∈Ico 93 443,space i) ≤ S)
    (space_sound : ∀ A i, 1999≤n → (A=n^2 ∨ A=n*(n+1)) → i∈Ico 93 443 →
      (2:ℕ)^(4*h) ≤ (n^2+2*n)^4 →
      |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 1854)| ≤
        value (space i)*halfTableVolume n 374)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1854*halfTableVolume n 374 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (4*(h+1):ℕ) 1854 m)
    (margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 1854/scale:ℕ):ℤ) -
      ((8338372562145+S+T:ℕ):ℤ) - dyadicSquareDebit (4*h) 374 scale+F) :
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
    (J:=4*(h+1)) (z:=374) (Y:=1854) («width»:=28913) (offset:=offset h) (split:=443)
    (F:=F) (B:=B) (H:=8338372562145) (S:=S) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic space
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    rough_bound harmonic_exact.le space_total top_bound margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (374/4) ((1854-1)/4) := by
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

noncomputable def runSpatialAt (H i : ℕ) : ℕ := productWord (heightWord (H-941)) (runSpatial i)

theorem runSpatialAt_sound {n A i H : ℕ} (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 941≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 93 443) :
    |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 1854)| ≤
      value (runSpatialAt H i)*halfTableVolume n 374 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_height Registry941Wide.checked Registry941Wide.lookup physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))

theorem runSpatialAt_total (H : ℕ) :
    (∑ i∈Ico 93 443,runSpatialAt H i)≤productWord (heightWord (H-941)) 207109139809+350 :=
  sum_height_words_le (Ico 93 443) runSpatial runSpatial_total.le

private def lowerTail : ℕ := packedLowerTail% physical,5310
private def upperTail : ℕ := packedUpperTail% physical,7083
private def roughAt (h : ℕ) : ℕ := roughRead lowerTail 5310 h
private def markAt (h : ℕ) : ℕ := topRead upperTail 7083 h 1854 443

private theorem rough_bound {first h : ℕ} (higher : first≤h) (past : h<956) :
    roughAt first ≤ scale-expandQuarter physical false (offset h) := by
  have at_first := rough_eq (words:=physical) (tail:=lowerTail) (start:=5310) (h:=first)
    (by rfl) (by unfold offset; omega)
  apply at_first.ge.trans
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone higher) (by unfold offset; omega)) _

private theorem mark_bound {first h : ℕ} (known : 941 ≤ first) (higher : first ≤ h) (past : h < 956) :
    (∑ i∈Ico 443 464,markedBitWords (expandQuarter physical) (offset h) 374 1854 i) ≤ markAt first := by
  have concrete := top_le (words:=physical) (tail:=upperTail) (start:=7083) (h:=h) (z:=374) (Y:=1854) (split:=443)
    (by rfl) (by unfold offset; omega) (by decide)
  exact concrete.trans (topRead_le_at_left (words:=physical) (tail:=upperTail) (start:=7083)
    (first:=first) (h:=h) (Y:=1854) (split:=443) ordered_table (by rfl) higher
    (by unfold offset; omega) (by unfold offset; omega))

private theorem charge952 :
    193710372051 ≤ ∑ i∈range 14,shortPairRow 374 952 3812 1854 146 i := by
  decide +kernel

private theorem refund952 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^3808≤((n+1)^2-1)^4) (enough : 3812≤J) :
    (193710372051:ℝ)*1854*halfTableVolume n 374 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 1854 m := by
  apply shortPair_refund_read (h:=952) (J₀:=3812) (rows:=14) (cols:=146) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge952
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

private theorem charge955 :
    201864716832 ≤ ∑ i∈range 14,shortPairRow 374 955 3824 1854 146 i := by
  decide +kernel

private theorem refund955 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^3820≤((n+1)^2-1)^4) (enough : 3824≤J) :
    (201864716832:ℝ)*1854*halfTableVolume n 374 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 1854 m := by
  apply shortPair_refund_read (h:=955) (J₀:=3824) (rows:=14) (cols:=146) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge955
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

theorem scaled942_endpoint :
    (((roughAt 942*initialWord (4*944) 1854/scale:ℕ):ℤ) -
      ((8338372562145+159702979078+markAt 942:ℕ):ℤ)-((1:ℕ):ℤ)+((165506668334:ℕ):ℤ)) =
       15170892471 := by decide +kernel

theorem scaled944_endpoint :
    (((roughAt 944*initialWord (4*948) 1854/scale:ℕ):ℤ) -
      ((8338372562145+94959959645+markAt 944:ℕ):ℤ)-((1:ℕ):ℤ)+((165506668334:ℕ):ℤ)) =
       8908695472 := by decide +kernel

theorem scaled948_endpoint :
    (((roughAt 948*initialWord (4*952) 1854/scale:ℕ):ℤ) -
      ((8338372562145+33573415930+markAt 948:ℕ):ℤ)-((1:ℕ):ℤ)+((165506668334:ℕ):ℤ)) =
       2980058871 := by decide +kernel

theorem scaled952_endpoint :
    (((roughAt 952*initialWord (4*955) 1854/scale:ℕ):ℤ) -
      ((8338372562145+11869995262+markAt 952:ℕ):ℤ)-((1:ℕ):ℤ)+((193710372051:ℕ):ℤ)) =
       3351575867 := by decide +kernel

theorem scaled955_endpoint :
    (((roughAt 955*initialWord (4*956) 1854/scale:ℕ):ℤ) -
      ((8338372562145+5442417014+markAt 955:ℕ):ℤ)-((1:ℕ):ℤ)+((201864716832:ℕ):ℤ)) =
       3858162304 := by decide +kernel

private theorem verified_scaled_cell {n h first past S F : ℕ} (anchorUsed : 941≤first)
    (loHeight : first≤h) (to_ : h<past) (pastValid : past≤956)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (paid : productWord (heightWord (first-941)) 207109139809+350 ≤ S)
    (pairs : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1854*halfTableVolume n 374 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (4*(h+1):ℕ) 1854 m)
    (positive : (0:ℤ)<((roughAt first*initialWord (4*past) 1854/scale:ℕ):ℤ) -
      ((8338372562145+S+markAt first:ℕ):ℤ)-((1:ℕ):ℤ)+(F:ℤ)) : HoldsAt n := by
  have square := square_debit_le_at_left (show 4*941≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*941) 374 scale≤1)
  refine verified_height_of_books (anchorUsed.trans loHeight) (to_.trans_le pastValid) lo hi
    (rough_bound loHeight (to_.trans_le pastValid)) (mark_bound anchorUsed loHeight (to_.trans_le pastValid))
    (runSpatialAt first) ((runSpatialAt_total first).trans paid) ?_ pairs
    (integer_margin_of_right to_ le_rfl le_rfl square positive)
  intro A i hn side inside lower
  exact runSpatialAt_sound hn side anchorUsed
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 loHeight)).trans lower) inside

theorem verified_after942_height {n h : ℕ} (first : 942≤h) (past : h<956)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases before944 : h<944
  · refine verified_scaled_cell (first:=942) (past:=944) (S:=159702979078) (F:=165506668334)
      (by decide) first before944 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled942_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3764≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before948 : h<948
  · refine verified_scaled_cell (first:=944) (past:=948) (S:=94959959645) (F:=165506668334)
      (by decide) (le_of_not_gt before944) before948 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled944_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3764≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before952 : h<952
  · refine verified_scaled_cell (first:=948) (past:=952) (S:=33573415930) (F:=165506668334)
      (by decide) (le_of_not_gt before948) before952 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled948_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3764≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before955 : h<955
  · refine verified_scaled_cell (first:=952) (past:=955) (S:=11869995262) (F:=193710372051)
      (by decide) (le_of_not_gt before952) before955 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled952_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3808≤4*h by omega)).trans raw
    exact refund952 large left rawAt (by omega)
  refine verified_scaled_cell (first:=955) (past:=956) (S:=5442417014) (F:=201864716832)
      (by decide) (le_of_not_gt before955) past (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled955_endpoint]; decide)
  intro A large left raw
  have rawAt := (Nat.pow_le_pow_right (by decide) (show 3820≤4*h by omega)).trans raw
  exact refund955 large left rawAt (by omega)

theorem verified_through956 {n : ℕ} (lo : 2^941≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^956) : HoldsAt n := by
  by_cases earlier : (n+1)^2-1<2^942
  · exact verified lo earlier
  exact of_binary_height_cells (fun _ => verified_after942_height) (le_of_not_gt earlier) hi

#print axioms runSpatialAt_sound
#print axioms scaled942_endpoint
#print axioms scaled944_endpoint
#print axioms scaled948_endpoint
#print axioms scaled952_endpoint
#print axioms scaled955_endpoint
#print axioms verified_through956

end OppermannP2.D9Terminal.H941Wide
