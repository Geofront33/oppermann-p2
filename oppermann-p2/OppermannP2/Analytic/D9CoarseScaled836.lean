import OppermannP2.Analytic.D9CoarseVerified836
import OppermannP2.Analytic.D9RunReceiptsHeight
import OppermannP2.Analytic.D9TerminalPairsSmallBank829

/-! Retime the checked 836 run ledger to the next three heights. -/

namespace OppermannP2.D9Terminal.H836

open Finset FineD9 SievePointwise
open BrunBudget D9CoarseProfile
open HalfTable (scale halfTableVolume)
open HalfTable.Packed (expandQuarter)
open HalfTable.Packed.HighReadout
open HalfTable.Packed.TerminalCutoff339 (table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open LegendreP2.DyadicPrimeMass (boundary)
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

theorem verified_height_of_books {n h B T S F : ℕ} (first : 836≤h) (last : h<843)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (rough_bound : B ≤ scale-expandQuarter physical false (offset h))
    (top_bound : (∑ i∈Ico 390 411,markedBitWords (expandQuarter physical) (offset h) 339 1642 i) ≤ T)
    (space : ℕ→ℕ) (space_total : (∑ i∈Ico 84 390,space i) ≤ S)
    (space_sound : ∀ A i, 1999≤n → (A=n^2 ∨ A=n*(n+1)) → i∈Ico 84 390 →
      (2:ℕ)^(4*h) ≤ (n^2+2*n)^4 →
      |halfTentRectangle n A (upperModuli 339 (level i)) (primesInBit anchor i) sieveSign (weight 1642)| ≤
        value (space i)*halfTableVolume n 339)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1642*halfTableVolume n 339 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 339),halfTent n A m*refund (4*(h+1):ℕ) 1642 m)
    (margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 1642/scale:ℕ):ℤ) -
      ((8315484258724+S+T:ℕ):ℤ) - dyadicSquareDebit (4*h) 339 scale+F) :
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
    (J:=4*(h+1)) (z:=339) (Y:=1642) («width»:=28913) (offset:=offset h) (split:=390)
    (F:=F) (B:=B) (H:=8315484258724) (S:=S) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic space
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    rough_bound harmonic_exact.le space_total top_bound margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (339/4) ((1642-1)/4) := by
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

noncomputable def runSpatialAt (H i : ℕ) : ℕ := productWord (heightWord (H-836)) (runSpatial i)

theorem runSpatialAt_sound {n A i H : ℕ} (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 836≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 84 390) :
    |halfTentRectangle n A (upperModuli 339 (level i)) (primesInBit anchor i) sieveSign (weight 1642)| ≤
      value (runSpatialAt H i)*halfTableVolume n 339 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_height Registry836.checked Registry836.lookup physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))

theorem runSpatialAt_total (H : ℕ) :
    (∑ i∈Ico 84 390,runSpatialAt H i)≤productWord (heightWord (H-836)) 55036880731+306 :=
  sum_height_words_le (Ico 84 390) runSpatial runSpatial_total.le

private def lowerTail : ℕ := packedLowerTail% physical,5536
private def upperTail : ℕ := packedUpperTail% physical,7097
private def roughAt (h : ℕ) : ℕ := roughRead lowerTail 5536 h
private def markAt (h : ℕ) : ℕ := topRead upperTail 7097 h 1642 390

private theorem rough_bound {first h : ℕ} (higher : first≤h) (past : h<843) :
    roughAt first ≤ scale-expandQuarter physical false (offset h) := by
  have at_first := rough_eq (words:=physical) (tail:=lowerTail) (start:=5536) (h:=first)
    (by rfl) (by unfold offset; omega)
  apply at_first.ge.trans
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone higher) (by unfold offset; omega)) _

private theorem mark_bound {first h : ℕ} (known : 836 ≤ first) (higher : first ≤ h) (past : h < 843) :
    (∑ i∈Ico 390 411,markedBitWords (expandQuarter physical) (offset h) 339 1642 i) ≤ markAt first := by
  have concrete := top_le (words:=physical) (tail:=upperTail) (start:=7097) (h:=h) (z:=339) (Y:=1642) (split:=390)
    (by rfl) (by unfold offset; omega) (by decide)
  exact concrete.trans (topRead_le_at_left (words:=physical) (tail:=upperTail) (start:=7097)
    (first:=first) (h:=h) (Y:=1642) (split:=390) ordered_table (by rfl) higher
    (by unfold offset; omega) (by unfold offset; omega))

private theorem charge842 :
    147483201142 ≤ ∑ i∈range 11,H829.shortPairRow 339 842 3372 1642 126 i := by
  decide +kernel

private theorem refund842 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^3368≤((n+1)^2-1)^4) (enough : 3372≤J) :
    (147483201142:ℝ)*1642*halfTableVolume n 339 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 339),halfTent n A m*refund (J:ℝ) 1642 m := by
  apply H829.shortPair_refund_read (h:=842) (J₀:=3372) (rows:=11) (cols:=126) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge842
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

theorem scaled840_endpoint :
    (((roughAt 840*initialWord (4*842) 1642/scale:ℕ):ℤ) -
      ((8315484258724+19458476097+markAt 840:ℕ):ℤ)-((1:ℕ):ℤ)+((132747013381:ℕ):ℤ)) =
       7484152747 := by decide +kernel

theorem scaled842_endpoint :
    (((roughAt 842*initialWord (4*843) 1642/scale:ℕ):ℤ) -
      ((8315484258724+11570079235+markAt 842:ℕ):ℤ)-((1:ℕ):ℤ)+((147483201142:ℕ):ℤ)) =
       13525761318 := by decide +kernel

private theorem verified_scaled_cell {n h first past S F : ℕ} (anchorUsed : 836≤first)
    (loHeight : first≤h) (to_ : h<past) (pastValid : past≤843)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (paid : productWord (heightWord (first-836)) 55036880731+306 ≤ S)
    (pairs : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1642*halfTableVolume n 339 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 339),halfTent n A m*refund (4*(h+1):ℕ) 1642 m)
    (positive : (0:ℤ)<((roughAt first*initialWord (4*past) 1642/scale:ℕ):ℤ) -
      ((8315484258724+S+markAt first:ℕ):ℤ)-((1:ℕ):ℤ)+(F:ℤ)) : HoldsAt n := by
  have square := square_debit_le_at_left (show 4*836≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*836) 339 scale≤1)
  refine verified_height_of_books (anchorUsed.trans loHeight) (to_.trans_le pastValid) lo hi
    (rough_bound loHeight (to_.trans_le pastValid)) (mark_bound anchorUsed loHeight (to_.trans_le pastValid))
    (runSpatialAt first) ((runSpatialAt_total first).trans paid) ?_ pairs
    (integer_margin_of_right to_ le_rfl le_rfl square positive)
  intro A i hn side inside lower
  exact runSpatialAt_sound hn side anchorUsed
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 loHeight)).trans lower) inside

theorem verified_after840_height {n h : ℕ} (first : 840≤h) (past : h<843)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases early : h<842
  · refine verified_scaled_cell (first:=840) (past:=842) (S:=19458476097) (F:=132747013381)
      (by decide) first early (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled840_endpoint]; decide)
    intro A large left raw
    have raw836 := (Nat.pow_le_pow_right (by decide) (show 3344≤4*h by omega)).trans raw
    exact refund_read large left raw836 (by omega)
  · have late : h=842 := by omega
    subst h
    refine verified_scaled_cell (first:=842) (past:=843) (S:=11570079235) (F:=147483201142)
      (by decide) le_rfl (by decide) le_rfl lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled842_endpoint]; decide)
    intro A large left raw
    exact refund842 large left raw (by decide)

theorem verified_through843 {n : ℕ} (lo : 2^836≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^843) : HoldsAt n := by
  by_cases early : (n+1)^2-1<2^840
  · exact verified lo early
  exact of_binary_height_cells (fun _ => verified_after840_height) (le_of_not_gt early) hi

#print axioms runSpatialAt_sound
#print axioms scaled840_endpoint
#print axioms scaled842_endpoint
#print axioms verified_through843

end OppermannP2.D9Terminal.H836
