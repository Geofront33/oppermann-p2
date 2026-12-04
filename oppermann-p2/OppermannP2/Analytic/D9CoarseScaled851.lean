import OppermannP2.Analytic.D9CoarseVerified851
import OppermannP2.Analytic.D9RunReceiptsHeight
import OppermannP2.Analytic.D9TerminalPairsBank851

/-! Retime the checked 851 run ledger and reuse the same aligned pair bank. -/

namespace OppermannP2.D9Terminal.H851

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

theorem verified_height_of_books {n h B T S F : ℕ} (first : 851≤h) (last : h<861)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (rough_bound : B ≤ scale-expandQuarter physical false (offset h))
    (top_bound : (∑ i∈Ico 398 419,markedBitWords (expandQuarter physical) (offset h) 341 1673 i) ≤ T)
    (space : ℕ→ℕ) (space_total : (∑ i∈Ico 85 398,space i) ≤ S)
    (space_sound : ∀ A i, 1999≤n → (A=n^2 ∨ A=n*(n+1)) → i∈Ico 85 398 →
      (2:ℕ)^(4*h) ≤ (n^2+2*n)^4 →
      |halfTentRectangle n A (upperModuli 341 (level i)) (primesInBit anchor i) sieveSign (weight 1673)| ≤
        value (space i)*halfTableVolume n 341)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1673*halfTableVolume n 341 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 341),halfTent n A m*refund (4*(h+1):ℕ) 1673 m)
    (margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 1673/scale:ℕ):ℤ) -
      ((8322912878843+S+T:ℕ):ℤ) - dyadicSquareDebit (4*h) 341 scale+F) :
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
    (J:=4*(h+1)) (z:=341) (Y:=1673) («width»:=28913) (offset:=offset h) (split:=398)
    (F:=F) (B:=B) (H:=8322912878843) (S:=S) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic space
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    rough_bound harmonic_exact.le space_total top_bound margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (341/4) ((1673-1)/4) := by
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

noncomputable def runSpatialAt (H i : ℕ) : ℕ := productWord (heightWord (H-851)) (runSpatial i)

theorem runSpatialAt_sound {n A i H : ℕ} (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 851≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 85 398) :
    |halfTentRectangle n A (upperModuli 341 (level i)) (primesInBit anchor i) sieveSign (weight 1673)| ≤
      value (runSpatialAt H i)*halfTableVolume n 341 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_height Registry851.checked Registry851.lookup physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))

theorem runSpatialAt_total (H : ℕ) :
    (∑ i∈Ico 85 398,runSpatialAt H i)≤productWord (heightWord (H-851)) 131783255668+313 :=
  sum_height_words_le (Ico 85 398) runSpatial runSpatial_total.le

private def lowerTail : ℕ := packedLowerTail% physical,5500
private def upperTail : ℕ := packedUpperTail% physical,7093
private def roughAt (h : ℕ) : ℕ := roughRead lowerTail 5500 h
private def markAt (h : ℕ) : ℕ := topRead upperTail 7093 h 1673 398

private theorem rough_bound {first h : ℕ} (higher : first≤h) (past : h<861) :
    roughAt first ≤ scale-expandQuarter physical false (offset h) := by
  have at_first := rough_eq (words:=physical) (tail:=lowerTail) (start:=5500) (h:=first)
    (by rfl) (by unfold offset; omega)
  apply at_first.ge.trans
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone higher) (by unfold offset; omega)) _

private theorem mark_bound {first h : ℕ} (known : 851 ≤ first) (higher : first ≤ h) (past : h < 861) :
    (∑ i∈Ico 398 419,markedBitWords (expandQuarter physical) (offset h) 341 1673 i) ≤ markAt first := by
  have concrete := top_le (words:=physical) (tail:=upperTail) (start:=7093) (h:=h) (z:=341) (Y:=1673) (split:=398)
    (by rfl) (by unfold offset; omega) (by decide)
  exact concrete.trans (topRead_le_at_left (words:=physical) (tail:=upperTail) (start:=7093)
    (first:=first) (h:=h) (Y:=1673) (split:=398) ordered_table (by rfl) higher
    (by unfold offset; omega) (by unfold offset; omega))

private theorem charge858 :
    170866524869 ≤ ∑ i∈range 11,shortPairRow 341 858 3436 1673 130 i := by
  decide +kernel

private theorem refund858 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^3432≤((n+1)^2-1)^4) (enough : 3436≤J) :
    (170866524869:ℝ)*1673*halfTableVolume n 341 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 341),halfTent n A m*refund (J:ℝ) 1673 m := by
  apply shortPair_refund_read (h:=858) (J₀:=3436) (rows:=11) (cols:=130) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge858
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

private theorem charge860 :
    176420832553 ≤ ∑ i∈range 11,shortPairRow 341 860 3444 1673 131 i := by
  decide +kernel

private theorem refund860 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^3440≤((n+1)^2-1)^4) (enough : 3444≤J) :
    (176420832553:ℝ)*1673*halfTableVolume n 341 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 341),halfTent n A m*refund (J:ℝ) 1673 m := by
  apply shortPair_refund_read (h:=860) (J₀:=3444) (rows:=11) (cols:=131) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge860
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

theorem scaled853_endpoint :
    (((roughAt 853*initialWord (4*856) 1673/scale:ℕ):ℤ) -
      ((8322912878843+78358792953+markAt 853:ℕ):ℤ)-((1:ℕ):ℤ)+((152374242008:ℕ):ℤ)) =
       2717059895 := by decide +kernel

theorem scaled856_endpoint :
    (((roughAt 856*initialWord (4*858) 1673/scale:ℕ):ℤ) -
      ((8322912878843+35927665149+markAt 856:ℕ):ℤ)-((1:ℕ):ℤ)+((152374242008:ℕ):ℤ)) =
       10525385824 := by decide +kernel

theorem scaled858_endpoint :
    (((roughAt 858*initialWord (4*860) 1673/scale:ℕ):ℤ) -
      ((8322912878843+21362717637+markAt 858:ℕ):ℤ)-((1:ℕ):ℤ)+((170866524869:ℕ):ℤ)) =
       6038518250 := by decide +kernel

theorem scaled860_endpoint :
    (((roughAt 860*initialWord (4*861) 1673/scale:ℕ):ℤ) -
      ((8322912878843+12702348032+markAt 860:ℕ):ℤ)-((1:ℕ):ℤ)+((176420832553:ℕ):ℤ)) =
       3396079999 := by decide +kernel

private theorem verified_scaled_cell {n h first past S F : ℕ} (anchorUsed : 851≤first)
    (loHeight : first≤h) (to_ : h<past) (pastValid : past≤861)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (paid : productWord (heightWord (first-851)) 131783255668+313 ≤ S)
    (pairs : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1673*halfTableVolume n 341 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 341),halfTent n A m*refund (4*(h+1):ℕ) 1673 m)
    (positive : (0:ℤ)<((roughAt first*initialWord (4*past) 1673/scale:ℕ):ℤ) -
      ((8322912878843+S+markAt first:ℕ):ℤ)-((1:ℕ):ℤ)+(F:ℤ)) : HoldsAt n := by
  have square := square_debit_le_at_left (show 4*851≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*851) 341 scale≤1)
  refine verified_height_of_books (anchorUsed.trans loHeight) (to_.trans_le pastValid) lo hi
    (rough_bound loHeight (to_.trans_le pastValid)) (mark_bound anchorUsed loHeight (to_.trans_le pastValid))
    (runSpatialAt first) ((runSpatialAt_total first).trans paid) ?_ pairs
    (integer_margin_of_right to_ le_rfl le_rfl square positive)
  intro A i hn side inside lower
  exact runSpatialAt_sound hn side anchorUsed
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 loHeight)).trans lower) inside

theorem verified_after853_height {n h : ℕ} (first : 853≤h) (past : h<861)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases before856 : h<856
  · refine verified_scaled_cell (first:=853) (past:=856) (S:=78358792953) (F:=152374242008)
      (by decide) first before856 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled853_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3404≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before858 : h<858
  · refine verified_scaled_cell (first:=856) (past:=858) (S:=35927665149) (F:=152374242008)
      (by decide) (le_of_not_gt before856) before858 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled856_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3404≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before860 : h<860
  · refine verified_scaled_cell (first:=858) (past:=860) (S:=21362717637) (F:=170866524869)
      (by decide) (le_of_not_gt before858) before860 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled858_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3432≤4*h by omega)).trans raw
    exact refund858 large left rawAt (by omega)
  refine verified_scaled_cell (first:=860) (past:=861) (S:=12702348032) (F:=176420832553)
      (by decide) (le_of_not_gt before860) past (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled860_endpoint]; decide)
  intro A large left raw
  have rawAt := (Nat.pow_le_pow_right (by decide) (show 3440≤4*h by omega)).trans raw
  exact refund860 large left rawAt (by omega)

theorem verified_through861 {n : ℕ} (lo : 2^851≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^861) : HoldsAt n := by
  by_cases earlier : (n+1)^2-1<2^853
  · exact verified lo earlier
  exact of_binary_height_cells (fun _ => verified_after853_height) (le_of_not_gt earlier) hi

#print axioms runSpatialAt_sound
#print axioms scaled853_endpoint
#print axioms scaled856_endpoint
#print axioms scaled858_endpoint
#print axioms scaled860_endpoint
#print axioms verified_through861

end OppermannP2.D9Terminal.H851
