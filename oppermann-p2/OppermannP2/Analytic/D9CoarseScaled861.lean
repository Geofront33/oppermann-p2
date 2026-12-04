import OppermannP2.Analytic.D9CoarseVerified861
import OppermannP2.Analytic.D9RunReceiptsHeight
import OppermannP2.Analytic.D9TerminalPairsBank861

/-! Retime the checked 861 run ledger and reuse the same aligned pair bank. -/

namespace OppermannP2.D9Terminal.H861

open Finset FineD9 SievePointwise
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

theorem verified_height_of_books {n h B T S F : ℕ} (first : 861≤h) (last : h<871)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (rough_bound : B ≤ scale-expandQuarter physical false (offset h))
    (top_bound : (∑ i∈Ico 403 424,markedBitWords (expandQuarter physical) (offset h) 341 1694 i) ≤ T)
    (space : ℕ→ℕ) (space_total : (∑ i∈Ico 85 403,space i) ≤ S)
    (space_sound : ∀ A i, 1999≤n → (A=n^2 ∨ A=n*(n+1)) → i∈Ico 85 403 →
      (2:ℕ)^(4*h) ≤ (n^2+2*n)^4 →
      |halfTentRectangle n A (upperModuli 341 (level i)) (primesInBit anchor i) sieveSign (weight 1694)| ≤
        value (space i)*halfTableVolume n 341)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1694*halfTableVolume n 341 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 341),halfTent n A m*refund (4*(h+1):ℕ) 1694 m)
    (margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 1694/scale:ℕ):ℤ) -
      ((8365093066166+S+T:ℕ):ℤ) - dyadicSquareDebit (4*h) 341 scale+F) :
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
    (J:=4*(h+1)) (z:=341) (Y:=1694) («width»:=28913) (offset:=offset h) (split:=403)
    (F:=F) (B:=B) (H:=8365093066166) (S:=S) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic space
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    rough_bound harmonic_exact.le space_total top_bound margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (341/4) ((1694-1)/4) := by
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

noncomputable def runSpatialAt (H i : ℕ) : ℕ := productWord (heightWord (H-861)) (runSpatial i)

theorem runSpatialAt_sound {n A i H : ℕ} (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 861≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 85 403) :
    |halfTentRectangle n A (upperModuli 341 (level i)) (primesInBit anchor i) sieveSign (weight 1694)| ≤
      value (runSpatialAt H i)*halfTableVolume n 341 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_height Registry861.checked Registry861.lookup physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))

theorem runSpatialAt_total (H : ℕ) :
    (∑ i∈Ico 85 403,runSpatialAt H i)≤productWord (heightWord (H-861)) 127825596522+318 :=
  sum_height_words_le (Ico 85 403) runSpatial runSpatial_total.le

private def lowerTail : ℕ := packedLowerTail% physical,5480
private def upperTail : ℕ := packedUpperTail% physical,7093
private def roughAt (h : ℕ) : ℕ := roughRead lowerTail 5480 h
private def markAt (h : ℕ) : ℕ := topRead upperTail 7093 h 1694 403

private theorem rough_bound {first h : ℕ} (higher : first≤h) (past : h<871) :
    roughAt first ≤ scale-expandQuarter physical false (offset h) := by
  have at_first := rough_eq (words:=physical) (tail:=lowerTail) (start:=5480) (h:=first)
    (by rfl) (by unfold offset; omega)
  apply at_first.ge.trans
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone higher) (by unfold offset; omega)) _

private theorem mark_bound {first h : ℕ} (known : 861 ≤ first) (higher : first ≤ h) (past : h < 871) :
    (∑ i∈Ico 403 424,markedBitWords (expandQuarter physical) (offset h) 341 1694 i) ≤ markAt first := by
  have concrete := top_le (words:=physical) (tail:=upperTail) (start:=7093) (h:=h) (z:=341) (Y:=1694) (split:=403)
    (by rfl) (by unfold offset; omega) (by decide)
  exact concrete.trans (topRead_le_at_left (words:=physical) (tail:=upperTail) (start:=7093)
    (first:=first) (h:=h) (Y:=1694) (split:=403) ordered_table (by rfl) higher
    (by unfold offset; omega) (by unfold offset; omega))

private theorem charge868 :
    192761902016 ≤ ∑ i∈range 11,shortPairRow 341 868 3476 1694 133 i := by
  decide +kernel

private theorem refund868 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^3472≤((n+1)^2-1)^4) (enough : 3476≤J) :
    (192761902016:ℝ)*1694*halfTableVolume n 341 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 341),halfTent n A m*refund (J:ℝ) 1694 m := by
  apply shortPair_refund_read (h:=868) (J₀:=3476) (rows:=11) (cols:=133) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge868
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

private theorem charge870 :
    198567509534 ≤ ∑ i∈range 11,shortPairRow 341 870 3484 1694 133 i := by
  decide +kernel

private theorem refund870 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^3480≤((n+1)^2-1)^4) (enough : 3484≤J) :
    (198567509534:ℝ)*1694*halfTableVolume n 341 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 341),halfTent n A m*refund (J:ℝ) 1694 m := by
  apply shortPair_refund_read (h:=870) (J₀:=3484) (rows:=11) (cols:=133) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge870
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

theorem scaled863_endpoint :
    (((roughAt 863*initialWord (4*866) 1694/scale:ℕ):ℤ) -
      ((8365093066166+76005554750+markAt 863:ℕ):ℤ)-((1:ℕ):ℤ)+((173060266083:ℕ):ℤ)) =
       381786525 := by decide +kernel

theorem scaled866_endpoint :
    (((roughAt 866*initialWord (4*868) 1694/scale:ℕ):ℤ) -
      ((8365093066166+34848700678+markAt 866:ℕ):ℤ)-((1:ℕ):ℤ)+((173060266083:ℕ):ℤ)) =
       7421058238 := by decide +kernel

theorem scaled868_endpoint :
    (((roughAt 868*initialWord (4*870) 1694/scale:ℕ):ℤ) -
      ((8365093066166+20721161527+markAt 868:ℕ):ℤ)-((1:ℕ):ℤ)+((192761902016:ℕ):ℤ)) =
       4205474410 := by decide +kernel

theorem scaled870_endpoint :
    (((roughAt 870*initialWord (4*871) 1694/scale:ℕ):ℤ) -
      ((8365093066166+12320876489+markAt 870:ℕ):ℤ)-((1:ℕ):ℤ)+((198567509534:ℕ):ℤ)) =
       1794405919 := by decide +kernel

private theorem verified_scaled_cell {n h first past S F : ℕ} (anchorUsed : 861≤first)
    (loHeight : first≤h) (to_ : h<past) (pastValid : past≤871)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (paid : productWord (heightWord (first-861)) 127825596522+318 ≤ S)
    (pairs : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1694*halfTableVolume n 341 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 341),halfTent n A m*refund (4*(h+1):ℕ) 1694 m)
    (positive : (0:ℤ)<((roughAt first*initialWord (4*past) 1694/scale:ℕ):ℤ) -
      ((8365093066166+S+markAt first:ℕ):ℤ)-((1:ℕ):ℤ)+(F:ℤ)) : HoldsAt n := by
  have square := square_debit_le_at_left (show 4*861≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*861) 341 scale≤1)
  refine verified_height_of_books (anchorUsed.trans loHeight) (to_.trans_le pastValid) lo hi
    (rough_bound loHeight (to_.trans_le pastValid)) (mark_bound anchorUsed loHeight (to_.trans_le pastValid))
    (runSpatialAt first) ((runSpatialAt_total first).trans paid) ?_ pairs
    (integer_margin_of_right to_ le_rfl le_rfl square positive)
  intro A i hn side inside lower
  exact runSpatialAt_sound hn side anchorUsed
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 loHeight)).trans lower) inside

theorem verified_after863_height {n h : ℕ} (first : 863≤h) (past : h<871)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases before866 : h<866
  · refine verified_scaled_cell (first:=863) (past:=866) (S:=76005554750) (F:=173060266083)
      (by decide) first before866 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled863_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3444≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before868 : h<868
  · refine verified_scaled_cell (first:=866) (past:=868) (S:=34848700678) (F:=173060266083)
      (by decide) (le_of_not_gt before866) before868 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled866_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3444≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before870 : h<870
  · refine verified_scaled_cell (first:=868) (past:=870) (S:=20721161527) (F:=192761902016)
      (by decide) (le_of_not_gt before868) before870 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled868_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3472≤4*h by omega)).trans raw
    exact refund868 large left rawAt (by omega)
  refine verified_scaled_cell (first:=870) (past:=871) (S:=12320876489) (F:=198567509534)
      (by decide) (le_of_not_gt before870) past (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled870_endpoint]; decide)
  intro A large left raw
  have rawAt := (Nat.pow_le_pow_right (by decide) (show 3480≤4*h by omega)).trans raw
  exact refund870 large left rawAt (by omega)

theorem verified_through871 {n : ℕ} (lo : 2^861≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^871) : HoldsAt n := by
  by_cases earlier : (n+1)^2-1<2^863
  · exact verified lo earlier
  exact of_binary_height_cells (fun _ => verified_after863_height) (le_of_not_gt earlier) hi

#print axioms runSpatialAt_sound
#print axioms scaled863_endpoint
#print axioms scaled866_endpoint
#print axioms scaled868_endpoint
#print axioms scaled870_endpoint
#print axioms verified_through871

end OppermannP2.D9Terminal.H861
