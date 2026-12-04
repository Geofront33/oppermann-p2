import OppermannP2.Analytic.D9CoarseVerified956Wide
import OppermannP2.Analytic.D9RunReceiptsHeight
import OppermannP2.Analytic.D9TerminalPairsBank926Wide

/-! Retime the checked 956 run ledger and reuse the same aligned pair bank. -/

namespace OppermannP2.D9Terminal.H956Wide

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

theorem verified_height_of_books {n h B T S F : ℕ} (first : 956≤h) (last : h<971)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (rough_bound : B ≤ scale-expandQuarter physical false (offset h))
    (top_bound : (∑ i∈Ico 451 472,markedBitWords (expandQuarter physical) (offset h) 374 1886 i) ≤ T)
    (space : ℕ→ℕ) (space_total : (∑ i∈Ico 93 451,space i) ≤ S)
    (space_sound : ∀ A i, 1999≤n → (A=n^2 ∨ A=n*(n+1)) → i∈Ico 93 451 →
      (2:ℕ)^(4*h) ≤ (n^2+2*n)^4 →
      |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 1886)| ≤
        value (space i)*halfTableVolume n 374)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1886*halfTableVolume n 374 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (4*(h+1):ℕ) 1886 m)
    (margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 1886/scale:ℕ):ℤ) -
      ((8405659253423+S+T:ℕ):ℤ) - dyadicSquareDebit (4*h) 374 scale+F) :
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
    (J:=4*(h+1)) (z:=374) (Y:=1886) («width»:=28913) (offset:=offset h) (split:=451)
    (F:=F) (B:=B) (H:=8405659253423) (S:=S) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic space
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    rough_bound harmonic_exact.le space_total top_bound margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (374/4) ((1886-1)/4) := by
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

noncomputable def runSpatialAt (H i : ℕ) : ℕ := productWord (heightWord (H-956)) (runSpatial i)

theorem runSpatialAt_sound {n A i H : ℕ} (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 956≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 93 451) :
    |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 1886)| ≤
      value (runSpatialAt H i)*halfTableVolume n 374 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_height Registry956Wide.checked Registry956Wide.lookup physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))

theorem runSpatialAt_total (H : ℕ) :
    (∑ i∈Ico 93 451,runSpatialAt H i)≤productWord (heightWord (H-956)) 199067718482+358 :=
  sum_height_words_le (Ico 93 451) runSpatial runSpatial_total.le

private def lowerTail : ℕ := packedLowerTail% physical,5280
private def upperTail : ℕ := packedUpperTail% physical,7085
private def roughAt (h : ℕ) : ℕ := roughRead lowerTail 5280 h
private def markAt (h : ℕ) : ℕ := topRead upperTail 7085 h 1886 451

private theorem rough_bound {first h : ℕ} (higher : first≤h) (past : h<971) :
    roughAt first ≤ scale-expandQuarter physical false (offset h) := by
  have at_first := rough_eq (words:=physical) (tail:=lowerTail) (start:=5280) (h:=first)
    (by rfl) (by unfold offset; omega)
  apply at_first.ge.trans
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone higher) (by unfold offset; omega)) _

private theorem mark_bound {first h : ℕ} (known : 956 ≤ first) (higher : first ≤ h) (past : h < 971) :
    (∑ i∈Ico 451 472,markedBitWords (expandQuarter physical) (offset h) 374 1886 i) ≤ markAt first := by
  have concrete := top_le (words:=physical) (tail:=upperTail) (start:=7085) (h:=h) (z:=374) (Y:=1886) (split:=451)
    (by rfl) (by unfold offset; omega) (by decide)
  exact concrete.trans (topRead_le_at_left (words:=physical) (tail:=upperTail) (start:=7085)
    (first:=first) (h:=h) (Y:=1886) (split:=451) ordered_table (by rfl) higher
    (by unfold offset; omega) (by unfold offset; omega))

private theorem charge965 :
    219999321862 ≤ ∑ i∈range 14,shortPairRow 374 965 3864 1886 149 i := by
  decide +kernel

private theorem refund965 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^3860≤((n+1)^2-1)^4) (enough : 3864≤J) :
    (219999321862:ℝ)*1886*halfTableVolume n 374 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 1886 m := by
  apply shortPair_refund_read (h:=965) (J₀:=3864) (rows:=14) (cols:=149) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge965
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

private theorem charge970 :
    234591269845 ≤ ∑ i∈range 14,shortPairRow 374 970 3884 1886 150 i := by
  decide +kernel

private theorem refund970 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^3880≤((n+1)^2-1)^4) (enough : 3884≤J) :
    (234591269845:ℝ)*1886*halfTableVolume n 374 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 1886 m := by
  apply shortPair_refund_read (h:=970) (J₀:=3884) (rows:=14) (cols:=150) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge970
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

theorem scaled957_endpoint :
    (((roughAt 957*initialWord (4*958) 1886/scale:ℕ):ℤ) -
      ((8405659253423+153502195575+markAt 957:ℕ):ℤ)-((1:ℕ):ℤ)+((195098910075:ℕ):ℤ)) =
       30293910955 := by decide +kernel

theorem scaled958_endpoint :
    (((roughAt 958*initialWord (4*961) 1886/scale:ℕ):ℤ) -
      ((8405659253423+118366541424+markAt 958:ℕ):ℤ)-((1:ℕ):ℤ)+((195098910075:ℕ):ℤ)) =
       11970761343 := by decide +kernel

theorem scaled961_endpoint :
    (((roughAt 961*initialWord (4*965) 1886/scale:ℕ):ℤ) -
      ((8405659253423+54271221941+markAt 961:ℕ):ℤ)-((1:ℕ):ℤ)+((195098910075:ℕ):ℤ)) =
       8256605012 := by decide +kernel

theorem scaled965_endpoint :
    (((roughAt 965*initialWord (4*969) 1886/scale:ℕ):ℤ) -
      ((8405659253423+19187774761+markAt 965:ℕ):ℤ)-((1:ℕ):ℤ)+((219999321862:ℕ):ℤ)) =
       1487067251 := by decide +kernel

theorem scaled969_endpoint :
    (((roughAt 969*initialWord (4*970) 1886/scale:ℕ):ℤ) -
      ((8405659253423+6783903056+markAt 969:ℕ):ℤ)-((1:ℕ):ℤ)+((219999321862:ℕ):ℤ)) =
       1993042341 := by decide +kernel

theorem scaled970_endpoint :
    (((roughAt 970*initialWord (4*971) 1886/scale:ℕ):ℤ) -
      ((8405659253423+5231104448+markAt 970:ℕ):ℤ)-((1:ℕ):ℤ)+((234591269845:ℕ):ℤ)) =
       1047009495 := by decide +kernel

private theorem verified_scaled_cell {n h first past S F : ℕ} (anchorUsed : 956≤first)
    (loHeight : first≤h) (to_ : h<past) (pastValid : past≤971)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (paid : productWord (heightWord (first-956)) 199067718482+358 ≤ S)
    (pairs : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1886*halfTableVolume n 374 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (4*(h+1):ℕ) 1886 m)
    (positive : (0:ℤ)<((roughAt first*initialWord (4*past) 1886/scale:ℕ):ℤ) -
      ((8405659253423+S+markAt first:ℕ):ℤ)-((1:ℕ):ℤ)+(F:ℤ)) : HoldsAt n := by
  have square := square_debit_le_at_left (show 4*956≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*956) 374 scale≤1)
  refine verified_height_of_books (anchorUsed.trans loHeight) (to_.trans_le pastValid) lo hi
    (rough_bound loHeight (to_.trans_le pastValid)) (mark_bound anchorUsed loHeight (to_.trans_le pastValid))
    (runSpatialAt first) ((runSpatialAt_total first).trans paid) ?_ pairs
    (integer_margin_of_right to_ le_rfl le_rfl square positive)
  intro A i hn side inside lower
  exact runSpatialAt_sound hn side anchorUsed
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 loHeight)).trans lower) inside

theorem verified_after957_height {n h : ℕ} (first : 957≤h) (past : h<971)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases before958 : h<958
  · refine verified_scaled_cell (first:=957) (past:=958) (S:=153502195575) (F:=195098910075)
      (by decide) first before958 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled957_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3824≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before961 : h<961
  · refine verified_scaled_cell (first:=958) (past:=961) (S:=118366541424) (F:=195098910075)
      (by decide) (le_of_not_gt before958) before961 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled958_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3824≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before965 : h<965
  · refine verified_scaled_cell (first:=961) (past:=965) (S:=54271221941) (F:=195098910075)
      (by decide) (le_of_not_gt before961) before965 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled961_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3824≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before969 : h<969
  · refine verified_scaled_cell (first:=965) (past:=969) (S:=19187774761) (F:=219999321862)
      (by decide) (le_of_not_gt before965) before969 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled965_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3860≤4*h by omega)).trans raw
    exact refund965 large left rawAt (by omega)
  by_cases before970 : h<970
  · refine verified_scaled_cell (first:=969) (past:=970) (S:=6783903056) (F:=219999321862)
      (by decide) (le_of_not_gt before969) before970 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled969_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3860≤4*h by omega)).trans raw
    exact refund965 large left rawAt (by omega)
  refine verified_scaled_cell (first:=970) (past:=971) (S:=5231104448) (F:=234591269845)
      (by decide) (le_of_not_gt before970) past (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled970_endpoint]; decide)
  intro A large left raw
  have rawAt := (Nat.pow_le_pow_right (by decide) (show 3880≤4*h by omega)).trans raw
  exact refund970 large left rawAt (by omega)

theorem verified_through971 {n : ℕ} (lo : 2^956≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^971) : HoldsAt n := by
  by_cases earlier : (n+1)^2-1<2^957
  · exact verified lo earlier
  exact of_binary_height_cells (fun _ => verified_after957_height) (le_of_not_gt earlier) hi

#print axioms runSpatialAt_sound
#print axioms scaled957_endpoint
#print axioms scaled958_endpoint
#print axioms scaled961_endpoint
#print axioms scaled965_endpoint
#print axioms scaled969_endpoint
#print axioms scaled970_endpoint
#print axioms verified_through971

end OppermannP2.D9Terminal.H956Wide
