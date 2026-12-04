import OppermannP2.Analytic.D9CoarseVerified972Wide
import OppermannP2.Analytic.D9RunReceiptsHeight
import OppermannP2.Analytic.D9TerminalPairsBank926Wide

/-! Retime the checked 972 run ledger and reuse the same aligned pair bank. -/

namespace OppermannP2.D9Terminal.H972Wide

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

theorem verified_height_of_books {n h B T S F : ℕ} (first : 972≤h) (last : h<986)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (rough_bound : B ≤ scale-expandQuarter physical false (offset h))
    (top_bound : (∑ i∈Ico 459 480,markedBitWords (expandQuarter physical) (offset h) 374 1918 i) ≤ T)
    (space : ℕ→ℕ) (space_total : (∑ i∈Ico 93 459,space i) ≤ S)
    (space_sound : ∀ A i, 1999≤n → (A=n^2 ∨ A=n*(n+1)) → i∈Ico 93 459 →
      (2:ℕ)^(4*h) ≤ (n^2+2*n)^4 →
      |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 1918)| ≤
        value (space i)*halfTableVolume n 374)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1918*halfTableVolume n 374 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (4*(h+1):ℕ) 1918 m)
    (margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 1918/scale:ℕ):ℤ) -
      ((8463171470535+S+T:ℕ):ℤ) - dyadicSquareDebit (4*h) 374 scale+F) :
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
    (J:=4*(h+1)) (z:=374) (Y:=1918) («width»:=28913) (offset:=offset h) (split:=459)
    (F:=F) (B:=B) (H:=8463171470535) (S:=S) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic space
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    rough_bound harmonic_exact.le space_total top_bound margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (374/4) ((1918-1)/4) := by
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

noncomputable def runSpatialAt (H i : ℕ) : ℕ := productWord (heightWord (H-972)) (runSpatial i)

theorem runSpatialAt_sound {n A i H : ℕ} (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 972≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 93 459) :
    |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 1918)| ≤
      value (runSpatialAt H i)*halfTableVolume n 374 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_height Registry972Wide.checked Registry972Wide.lookup physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))

theorem runSpatialAt_total (H : ℕ) :
    (∑ i∈Ico 93 459,runSpatialAt H i)≤productWord (heightWord (H-972)) 185750387197+366 :=
  sum_height_words_le (Ico 93 459) runSpatial runSpatial_total.le

private def lowerTail : ℕ := packedLowerTail% physical,5250
private def upperTail : ℕ := packedUpperTail% physical,7087
private def roughAt (h : ℕ) : ℕ := roughRead lowerTail 5250 h
private def markAt (h : ℕ) : ℕ := topRead upperTail 7087 h 1918 459

private theorem rough_bound {first h : ℕ} (higher : first≤h) (past : h<986) :
    roughAt first ≤ scale-expandQuarter physical false (offset h) := by
  have at_first := rough_eq (words:=physical) (tail:=lowerTail) (start:=5250) (h:=first)
    (by rfl) (by unfold offset; omega)
  apply at_first.ge.trans
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone higher) (by unfold offset; omega)) _

private theorem mark_bound {first h : ℕ} (known : 972 ≤ first) (higher : first ≤ h) (past : h < 986) :
    (∑ i∈Ico 459 480,markedBitWords (expandQuarter physical) (offset h) 374 1918 i) ≤ markAt first := by
  have concrete := top_le (words:=physical) (tail:=upperTail) (start:=7087) (h:=h) (z:=374) (Y:=1918) (split:=459)
    (by rfl) (by unfold offset; omega) (by decide)
  exact concrete.trans (topRead_le_at_left (words:=physical) (tail:=upperTail) (start:=7087)
    (first:=first) (h:=h) (Y:=1918) (split:=459) ordered_table (by rfl) higher
    (by unfold offset; omega) (by unfold offset; omega))

private theorem charge983 :
    262785283881 ≤ ∑ i∈range 14,shortPairRow 374 983 3936 1918 153 i := by
  decide +kernel

private theorem refund983 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^3932≤((n+1)^2-1)^4) (enough : 3936≤J) :
    (262785283881:ℝ)*1918*halfTableVolume n 374 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 1918 m := by
  apply shortPair_refund_read (h:=983) (J₀:=3936) (rows:=14) (cols:=153) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge983
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

theorem scaled973_endpoint :
    (((roughAt 973*initialWord (4*975) 1918/scale:ℕ):ℤ) -
      ((8463171470535+143233129346+markAt 973:ℕ):ℤ)-((1:ℕ):ℤ)+((229605845463:ℕ):ℤ)) =
       9654261777 := by decide +kernel

theorem scaled975_endpoint :
    (((roughAt 975*initialWord (4*978) 1918/scale:ℕ):ℤ) -
      ((8463171470535+85166928410+markAt 975:ℕ):ℤ)-((1:ℕ):ℤ)+((229605845463:ℕ):ℤ)) =
       17316383523 := by decide +kernel

theorem scaled978_endpoint :
    (((roughAt 978*initialWord (4*981) 1918/scale:ℕ):ℤ) -
      ((8463171470535+39049209048+markAt 978:ℕ):ℤ)-((1:ℕ):ℤ)+((229605845463:ℕ):ℤ)) =
       14620556293 := by decide +kernel

theorem scaled981_endpoint :
    (((roughAt 981*initialWord (4*983) 1918/scale:ℕ):ℤ) -
      ((8463171470535+17904141489+markAt 981:ℕ):ℤ)-((1:ℕ):ℤ)+((229605845463:ℕ):ℤ)) =
       4583532789 := by decide +kernel

theorem scaled983_endpoint :
    (((roughAt 983*initialWord (4*985) 1918/scale:ℕ):ℤ) -
      ((8463171470535+10645866372+markAt 983:ℕ):ℤ)-((1:ℕ):ℤ)+((262785283881:ℕ):ℤ)) =
       11691321060 := by decide +kernel

theorem scaled985_endpoint :
    (((roughAt 985*initialWord (4*986) 1918/scale:ℕ):ℤ) -
      ((8463171470535+6330070166+markAt 985:ℕ):ℤ)-((1:ℕ):ℤ)+((262785283881:ℕ):ℤ)) =
       782158039 := by decide +kernel

private theorem verified_scaled_cell {n h first past S F : ℕ} (anchorUsed : 972≤first)
    (loHeight : first≤h) (to_ : h<past) (pastValid : past≤986)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (paid : productWord (heightWord (first-972)) 185750387197+366 ≤ S)
    (pairs : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1918*halfTableVolume n 374 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (4*(h+1):ℕ) 1918 m)
    (positive : (0:ℤ)<((roughAt first*initialWord (4*past) 1918/scale:ℕ):ℤ) -
      ((8463171470535+S+markAt first:ℕ):ℤ)-((1:ℕ):ℤ)+(F:ℤ)) : HoldsAt n := by
  have square := square_debit_le_at_left (show 4*972≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*972) 374 scale≤1)
  refine verified_height_of_books (anchorUsed.trans loHeight) (to_.trans_le pastValid) lo hi
    (rough_bound loHeight (to_.trans_le pastValid)) (mark_bound anchorUsed loHeight (to_.trans_le pastValid))
    (runSpatialAt first) ((runSpatialAt_total first).trans paid) ?_ pairs
    (integer_margin_of_right to_ le_rfl le_rfl square positive)
  intro A i hn side inside lower
  exact runSpatialAt_sound hn side anchorUsed
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 loHeight)).trans lower) inside

theorem verified_after973_height {n h : ℕ} (first : 973≤h) (past : h<986)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases before975 : h<975
  · refine verified_scaled_cell (first:=973) (past:=975) (S:=143233129346) (F:=229605845463)
      (by decide) first before975 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled973_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3888≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before978 : h<978
  · refine verified_scaled_cell (first:=975) (past:=978) (S:=85166928410) (F:=229605845463)
      (by decide) (le_of_not_gt before975) before978 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled975_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3888≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before981 : h<981
  · refine verified_scaled_cell (first:=978) (past:=981) (S:=39049209048) (F:=229605845463)
      (by decide) (le_of_not_gt before978) before981 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled978_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3888≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before983 : h<983
  · refine verified_scaled_cell (first:=981) (past:=983) (S:=17904141489) (F:=229605845463)
      (by decide) (le_of_not_gt before981) before983 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled981_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3888≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before985 : h<985
  · refine verified_scaled_cell (first:=983) (past:=985) (S:=10645866372) (F:=262785283881)
      (by decide) (le_of_not_gt before983) before985 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled983_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3932≤4*h by omega)).trans raw
    exact refund983 large left rawAt (by omega)
  refine verified_scaled_cell (first:=985) (past:=986) (S:=6330070166) (F:=262785283881)
      (by decide) (le_of_not_gt before985) past (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled985_endpoint]; decide)
  intro A large left raw
  have rawAt := (Nat.pow_le_pow_right (by decide) (show 3932≤4*h by omega)).trans raw
  exact refund983 large left rawAt (by omega)

theorem verified_through986 {n : ℕ} (lo : 2^972≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^986) : HoldsAt n := by
  by_cases earlier : (n+1)^2-1<2^973
  · exact verified lo earlier
  exact of_binary_height_cells (fun _ => verified_after973_height) (le_of_not_gt earlier) hi

#print axioms runSpatialAt_sound
#print axioms scaled973_endpoint
#print axioms scaled975_endpoint
#print axioms scaled978_endpoint
#print axioms scaled981_endpoint
#print axioms scaled983_endpoint
#print axioms scaled985_endpoint
#print axioms verified_through986

end OppermannP2.D9Terminal.H972Wide
