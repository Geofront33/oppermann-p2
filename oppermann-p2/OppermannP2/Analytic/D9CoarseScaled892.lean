import OppermannP2.Analytic.D9CoarseVerified892
import OppermannP2.Analytic.D9RunReceiptsHeight
import OppermannP2.Analytic.D9TerminalPairsBank871

/-! Retime the checked 892 run ledger and reuse the same aligned pair bank. -/

namespace OppermannP2.D9Terminal.H892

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

theorem verified_height_of_books {n h B T S F : ℕ} (first : 892≤h) (last : h<902)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (rough_bound : B ≤ scale-expandQuarter physical false (offset h))
    (top_bound : (∑ i∈Ico 419 440,markedBitWords (expandQuarter physical) (offset h) 341 1758 i) ≤ T)
    (space : ℕ→ℕ) (space_total : (∑ i∈Ico 85 419,space i) ≤ S)
    (space_sound : ∀ A i, 1999≤n → (A=n^2 ∨ A=n*(n+1)) → i∈Ico 85 419 →
      (2:ℕ)^(4*h) ≤ (n^2+2*n)^4 →
      |halfTentRectangle n A (upperModuli 341 (level i)) (primesInBit anchor i) sieveSign (weight 1758)| ≤
        value (space i)*halfTableVolume n 341)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1758*halfTableVolume n 341 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 341),halfTent n A m*refund (4*(h+1):ℕ) 1758 m)
    (margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 1758/scale:ℕ):ℤ) -
      ((8483177792059+S+T:ℕ):ℤ) - dyadicSquareDebit (4*h) 341 scale+F) :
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
    (J:=4*(h+1)) (z:=341) (Y:=1758) («width»:=28913) (offset:=offset h) (split:=419)
    (F:=F) (B:=B) (H:=8483177792059) (S:=S) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic space
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    rough_bound harmonic_exact.le space_total top_bound margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (341/4) ((1758-1)/4) := by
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

noncomputable def runSpatialAt (H i : ℕ) : ℕ := productWord (heightWord (H-892)) (runSpatial i)

theorem runSpatialAt_sound {n A i H : ℕ} (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 892≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 85 419) :
    |halfTentRectangle n A (upperModuli 341 (level i)) (primesInBit anchor i) sieveSign (weight 1758)| ≤
      value (runSpatialAt H i)*halfTableVolume n 341 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_height Registry892.checked Registry892.lookup physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))

theorem runSpatialAt_total (H : ℕ) :
    (∑ i∈Ico 85 419,runSpatialAt H i)≤productWord (heightWord (H-892)) 147677955632+334 :=
  sum_height_words_le (Ico 85 419) runSpatial runSpatial_total.le

private def lowerTail : ℕ := packedLowerTail% physical,5418
private def upperTail : ℕ := packedUpperTail% physical,7095
private def roughAt (h : ℕ) : ℕ := roughRead lowerTail 5418 h
private def markAt (h : ℕ) : ℕ := topRead upperTail 7095 h 1758 419

private theorem rough_bound {first h : ℕ} (higher : first≤h) (past : h<902) :
    roughAt first ≤ scale-expandQuarter physical false (offset h) := by
  have at_first := rough_eq (words:=physical) (tail:=lowerTail) (start:=5418) (h:=first)
    (by rfl) (by unfold offset; omega)
  apply at_first.ge.trans
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone higher) (by unfold offset; omega)) _

private theorem mark_bound {first h : ℕ} (known : 892 ≤ first) (higher : first ≤ h) (past : h < 902) :
    (∑ i∈Ico 419 440,markedBitWords (expandQuarter physical) (offset h) 341 1758 i) ≤ markAt first := by
  have concrete := top_le (words:=physical) (tail:=upperTail) (start:=7095) (h:=h) (z:=341) (Y:=1758) (split:=419)
    (by rfl) (by unfold offset; omega) (by decide)
  exact concrete.trans (topRead_le_at_left (words:=physical) (tail:=upperTail) (start:=7095)
    (first:=first) (h:=h) (Y:=1758) (split:=419) ordered_table (by rfl) higher
    (by unfold offset; omega) (by unfold offset; omega))

private theorem charge900 :
    269025411453 ≤ ∑ i∈range 11,shortPairRow 341 900 3604 1758 141 i := by
  decide +kernel

private theorem refund900 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^3600≤((n+1)^2-1)^4) (enough : 3604≤J) :
    (269025411453:ℝ)*1758*halfTableVolume n 341 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 341),halfTent n A m*refund (J:ℝ) 1758 m := by
  apply shortPair_refund_read (h:=900) (J₀:=3604) (rows:=11) (cols:=141) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge900
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

theorem scaled893_endpoint :
    (((roughAt 893*initialWord (4*894) 1758/scale:ℕ):ℤ) -
      ((8483177792059+113875271259+markAt 893:ℕ):ℤ)-((1:ℕ):ℤ)+((243043826051:ℕ):ℤ)) =
       17002927001 := by decide +kernel

theorem scaled894_endpoint :
    (((roughAt 894*initialWord (4*896) 1758/scale:ℕ):ℤ) -
      ((8483177792059+87809854907+markAt 894:ℕ):ℤ)-((1:ℕ):ℤ)+((243043826051:ℕ):ℤ)) =
       5606551558 := by decide +kernel

theorem scaled896_endpoint :
    (((roughAt 896*initialWord (4*898) 1758/scale:ℕ):ℤ) -
      ((8483177792059+52212042264+markAt 896:ℕ):ℤ)-((1:ℕ):ℤ)+((243043826051:ℕ):ℤ)) =
       5953831565 := by decide +kernel

theorem scaled898_endpoint :
    (((roughAt 898*initialWord (4*899) 1758/scale:ℕ):ℤ) -
      ((8483177792059+31045466210+markAt 898:ℕ):ℤ)-((1:ℕ):ℤ)+((243043826051:ℕ):ℤ)) =
       11479808610 := by decide +kernel

theorem scaled899_endpoint :
    (((roughAt 899*initialWord (4*900) 1758/scale:ℕ):ℤ) -
      ((8483177792059+23939327111+markAt 899:ℕ):ℤ)-((1:ℕ):ℤ)+((243043826051:ℕ):ℤ)) =
       636756772 := by decide +kernel

theorem scaled900_endpoint :
    (((roughAt 900*initialWord (4*901) 1758/scale:ℕ):ℤ) -
      ((8483177792059+18459744788+markAt 900:ℕ):ℤ)-((1:ℕ):ℤ)+((269025411453:ℕ):ℤ)) =
       14071358741 := by decide +kernel

theorem scaled901_endpoint :
    (((roughAt 901*initialWord (4*902) 1758/scale:ℕ):ℤ) -
      ((8483177792059+14234409200+markAt 901:ℕ):ℤ)-((1:ℕ):ℤ)+((269025411453:ℕ):ℤ)) =
       197364761 := by decide +kernel

private theorem verified_scaled_cell {n h first past S F : ℕ} (anchorUsed : 892≤first)
    (loHeight : first≤h) (to_ : h<past) (pastValid : past≤902)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (paid : productWord (heightWord (first-892)) 147677955632+334 ≤ S)
    (pairs : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1758*halfTableVolume n 341 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 341),halfTent n A m*refund (4*(h+1):ℕ) 1758 m)
    (positive : (0:ℤ)<((roughAt first*initialWord (4*past) 1758/scale:ℕ):ℤ) -
      ((8483177792059+S+markAt first:ℕ):ℤ)-((1:ℕ):ℤ)+(F:ℤ)) : HoldsAt n := by
  have square := square_debit_le_at_left (show 4*892≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*892) 341 scale≤1)
  refine verified_height_of_books (anchorUsed.trans loHeight) (to_.trans_le pastValid) lo hi
    (rough_bound loHeight (to_.trans_le pastValid)) (mark_bound anchorUsed loHeight (to_.trans_le pastValid))
    (runSpatialAt first) ((runSpatialAt_total first).trans paid) ?_ pairs
    (integer_margin_of_right to_ le_rfl le_rfl square positive)
  intro A i hn side inside lower
  exact runSpatialAt_sound hn side anchorUsed
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 loHeight)).trans lower) inside

theorem verified_after893_height {n h : ℕ} (first : 893≤h) (past : h<902)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases before894 : h<894
  · refine verified_scaled_cell (first:=893) (past:=894) (S:=113875271259) (F:=243043826051)
      (by decide) first before894 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled893_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3568≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before896 : h<896
  · refine verified_scaled_cell (first:=894) (past:=896) (S:=87809854907) (F:=243043826051)
      (by decide) (le_of_not_gt before894) before896 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled894_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3568≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before898 : h<898
  · refine verified_scaled_cell (first:=896) (past:=898) (S:=52212042264) (F:=243043826051)
      (by decide) (le_of_not_gt before896) before898 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled896_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3568≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before899 : h<899
  · refine verified_scaled_cell (first:=898) (past:=899) (S:=31045466210) (F:=243043826051)
      (by decide) (le_of_not_gt before898) before899 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled898_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3568≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before900 : h<900
  · refine verified_scaled_cell (first:=899) (past:=900) (S:=23939327111) (F:=243043826051)
      (by decide) (le_of_not_gt before899) before900 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled899_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3568≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before901 : h<901
  · refine verified_scaled_cell (first:=900) (past:=901) (S:=18459744788) (F:=269025411453)
      (by decide) (le_of_not_gt before900) before901 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled900_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3600≤4*h by omega)).trans raw
    exact refund900 large left rawAt (by omega)
  refine verified_scaled_cell (first:=901) (past:=902) (S:=14234409200) (F:=269025411453)
      (by decide) (le_of_not_gt before901) past (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled901_endpoint]; decide)
  intro A large left raw
  have rawAt := (Nat.pow_le_pow_right (by decide) (show 3600≤4*h by omega)).trans raw
  exact refund900 large left rawAt (by omega)

theorem verified_through902 {n : ℕ} (lo : 2^892≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^902) : HoldsAt n := by
  by_cases earlier : (n+1)^2-1<2^893
  · exact verified lo earlier
  exact of_binary_height_cells (fun _ => verified_after893_height) (le_of_not_gt earlier) hi

theorem verified_through901 {n : ℕ} (lo : 2^892≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^901) : HoldsAt n := by
  exact verified_through902 lo (hi.trans_le (Nat.pow_le_pow_right (by decide) (by decide)))

#print axioms runSpatialAt_sound
#print axioms scaled893_endpoint
#print axioms scaled894_endpoint
#print axioms scaled896_endpoint
#print axioms scaled898_endpoint
#print axioms scaled899_endpoint
#print axioms scaled900_endpoint
#print axioms scaled901_endpoint
#print axioms verified_through902
#print axioms verified_through901

end OppermannP2.D9Terminal.H892
