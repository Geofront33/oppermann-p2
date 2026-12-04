import OppermannP2.Analytic.D9CoarseVerified871
import OppermannP2.Analytic.D9RunReceiptsHeight
import OppermannP2.Analytic.D9TerminalPairsBank871

/-! Retime the checked 871 run ledger and reuse the same aligned pair bank. -/

namespace OppermannP2.D9Terminal.H871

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

theorem verified_height_of_books {n h B T S F : ℕ} (first : 871≤h) (last : h<882)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (rough_bound : B ≤ scale-expandQuarter physical false (offset h))
    (top_bound : (∑ i∈Ico 409 430,markedBitWords (expandQuarter physical) (offset h) 341 1718 i) ≤ T)
    (space : ℕ→ℕ) (space_total : (∑ i∈Ico 85 409,space i) ≤ S)
    (space_sound : ∀ A i, 1999≤n → (A=n^2 ∨ A=n*(n+1)) → i∈Ico 85 409 →
      (2:ℕ)^(4*h) ≤ (n^2+2*n)^4 →
      |halfTentRectangle n A (upperModuli 341 (level i)) (primesInBit anchor i) sieveSign (weight 1718)| ≤
        value (space i)*halfTableVolume n 341)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1718*halfTableVolume n 341 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 341),halfTent n A m*refund (4*(h+1):ℕ) 1718 m)
    (margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 1718/scale:ℕ):ℤ) -
      ((8420071234629+S+T:ℕ):ℤ) - dyadicSquareDebit (4*h) 341 scale+F) :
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
    (J:=4*(h+1)) (z:=341) (Y:=1718) («width»:=28913) (offset:=offset h) (split:=409)
    (F:=F) (B:=B) (H:=8420071234629) (S:=S) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic space
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    rough_bound harmonic_exact.le space_total top_bound margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (341/4) ((1718-1)/4) := by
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

noncomputable def runSpatialAt (H i : ℕ) : ℕ := productWord (heightWord (H-871)) (runSpatial i)

theorem runSpatialAt_sound {n A i H : ℕ} (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 871≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 85 409) :
    |halfTentRectangle n A (upperModuli 341 (level i)) (primesInBit anchor i) sieveSign (weight 1718)| ≤
      value (runSpatialAt H i)*halfTableVolume n 341 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_height Registry871.checked Registry871.lookup physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))

theorem runSpatialAt_total (H : ℕ) :
    (∑ i∈Ico 85 409,runSpatialAt H i)≤productWord (heightWord (H-871)) 162464052345+324 :=
  sum_height_words_le (Ico 85 409) runSpatial runSpatial_total.le

private def lowerTail : ℕ := packedLowerTail% physical,5458
private def upperTail : ℕ := packedUpperTail% physical,7095
private def roughAt (h : ℕ) : ℕ := roughRead lowerTail 5458 h
private def markAt (h : ℕ) : ℕ := topRead upperTail 7095 h 1718 409

private theorem rough_bound {first h : ℕ} (higher : first≤h) (past : h<882) :
    roughAt first ≤ scale-expandQuarter physical false (offset h) := by
  have at_first := rough_eq (words:=physical) (tail:=lowerTail) (start:=5458) (h:=first)
    (by rfl) (by unfold offset; omega)
  apply at_first.ge.trans
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone higher) (by unfold offset; omega)) _

private theorem mark_bound {first h : ℕ} (known : 871 ≤ first) (higher : first ≤ h) (past : h < 882) :
    (∑ i∈Ico 409 430,markedBitWords (expandQuarter physical) (offset h) 341 1718 i) ≤ markAt first := by
  have concrete := top_le (words:=physical) (tail:=upperTail) (start:=7095) (h:=h) (z:=341) (Y:=1718) (split:=409)
    (by rfl) (by unfold offset; omega) (by decide)
  exact concrete.trans (topRead_le_at_left (words:=physical) (tail:=upperTail) (start:=7095)
    (first:=first) (h:=h) (Y:=1718) (split:=409) ordered_table (by rfl) higher
    (by unfold offset; omega) (by unfold offset; omega))

private theorem charge879 :
    217457408124 ≤ ∑ i∈range 11,shortPairRow 341 879 3520 1718 135 i := by
  decide +kernel

private theorem refund879 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^3516≤((n+1)^2-1)^4) (enough : 3520≤J) :
    (217457408124:ℝ)*1718*halfTableVolume n 341 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 341),halfTent n A m*refund (J:ℝ) 1718 m := by
  apply shortPair_refund_read (h:=879) (J₀:=3520) (rows:=11) (cols:=135) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge879
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

private theorem charge881 :
    223589479095 ≤ ∑ i∈range 11,shortPairRow 341 881 3528 1718 136 i := by
  decide +kernel

private theorem refund881 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^3524≤((n+1)^2-1)^4) (enough : 3528≤J) :
    (223589479095:ℝ)*1718*halfTableVolume n 341 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 341),halfTent n A m*refund (J:ℝ) 1718 m := by
  apply shortPair_refund_read (h:=881) (J₀:=3528) (rows:=11) (cols:=136) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge881
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

theorem scaled872_endpoint :
    (((roughAt 872*initialWord (4*873) 1718/scale:ℕ):ℤ) -
      ((8420071234629+125276910458+markAt 872:ℕ):ℤ)-((1:ℕ):ℤ)+((193772332152:ℕ):ℤ)) =
       21888861250 := by decide +kernel

theorem scaled873_endpoint :
    (((roughAt 873*initialWord (4*875) 1718/scale:ℕ):ℤ) -
      ((8420071234629+96601703815+markAt 873:ℕ):ℤ)-((1:ℕ):ℤ)+((193772332152:ℕ):ℤ)) =
       12458650607 := by decide +kernel

theorem scaled875_endpoint :
    (((roughAt 875*initialWord (4*877) 1718/scale:ℕ):ℤ) -
      ((8420071234629+57439716881+markAt 875:ℕ):ℤ)-((1:ℕ):ℤ)+((193772332152:ℕ):ℤ)) =
       15967446218 := by decide +kernel

theorem scaled877_endpoint :
    (((roughAt 877*initialWord (4*879) 1718/scale:ℕ):ℤ) -
      ((8420071234629+34153860131+markAt 877:ℕ):ℤ)-((1:ℕ):ℤ)+((193772332152:ℕ):ℤ)) =
       3164325200 := by decide +kernel

theorem scaled879_endpoint :
    (((roughAt 879*initialWord (4*881) 1718/scale:ℕ):ℤ) -
      ((8420071234629+20308006868+markAt 879:ℕ):ℤ)-((1:ℕ):ℤ)+((217457408124:ℕ):ℤ)) =
       4222460011 := by decide +kernel

theorem scaled881_endpoint :
    (((roughAt 881*initialWord (4*882) 1718/scale:ℕ):ℤ) -
      ((8420071234629+12075213261+markAt 881:ℕ):ℤ)-((1:ℕ):ℤ)+((223589479095:ℕ):ℤ)) =
       2246051108 := by decide +kernel

private theorem verified_scaled_cell {n h first past S F : ℕ} (anchorUsed : 871≤first)
    (loHeight : first≤h) (to_ : h<past) (pastValid : past≤882)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (paid : productWord (heightWord (first-871)) 162464052345+324 ≤ S)
    (pairs : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1718*halfTableVolume n 341 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 341),halfTent n A m*refund (4*(h+1):ℕ) 1718 m)
    (positive : (0:ℤ)<((roughAt first*initialWord (4*past) 1718/scale:ℕ):ℤ) -
      ((8420071234629+S+markAt first:ℕ):ℤ)-((1:ℕ):ℤ)+(F:ℤ)) : HoldsAt n := by
  have square := square_debit_le_at_left (show 4*871≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*871) 341 scale≤1)
  refine verified_height_of_books (anchorUsed.trans loHeight) (to_.trans_le pastValid) lo hi
    (rough_bound loHeight (to_.trans_le pastValid)) (mark_bound anchorUsed loHeight (to_.trans_le pastValid))
    (runSpatialAt first) ((runSpatialAt_total first).trans paid) ?_ pairs
    (integer_margin_of_right to_ le_rfl le_rfl square positive)
  intro A i hn side inside lower
  exact runSpatialAt_sound hn side anchorUsed
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 loHeight)).trans lower) inside

theorem verified_after872_height {n h : ℕ} (first : 872≤h) (past : h<882)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases before873 : h<873
  · refine verified_scaled_cell (first:=872) (past:=873) (S:=125276910458) (F:=193772332152)
      (by decide) first before873 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled872_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3484≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before875 : h<875
  · refine verified_scaled_cell (first:=873) (past:=875) (S:=96601703815) (F:=193772332152)
      (by decide) (le_of_not_gt before873) before875 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled873_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3484≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before877 : h<877
  · refine verified_scaled_cell (first:=875) (past:=877) (S:=57439716881) (F:=193772332152)
      (by decide) (le_of_not_gt before875) before877 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled875_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3484≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before879 : h<879
  · refine verified_scaled_cell (first:=877) (past:=879) (S:=34153860131) (F:=193772332152)
      (by decide) (le_of_not_gt before877) before879 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled877_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3484≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before881 : h<881
  · refine verified_scaled_cell (first:=879) (past:=881) (S:=20308006868) (F:=217457408124)
      (by decide) (le_of_not_gt before879) before881 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled879_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3516≤4*h by omega)).trans raw
    exact refund879 large left rawAt (by omega)
  refine verified_scaled_cell (first:=881) (past:=882) (S:=12075213261) (F:=223589479095)
      (by decide) (le_of_not_gt before881) past (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled881_endpoint]; decide)
  intro A large left raw
  have rawAt := (Nat.pow_le_pow_right (by decide) (show 3524≤4*h by omega)).trans raw
  exact refund881 large left rawAt (by omega)

theorem verified_through882 {n : ℕ} (lo : 2^871≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^882) : HoldsAt n := by
  by_cases earlier : (n+1)^2-1<2^872
  · exact verified lo earlier
  exact of_binary_height_cells (fun _ => verified_after872_height) (le_of_not_gt earlier) hi

#print axioms runSpatialAt_sound
#print axioms scaled872_endpoint
#print axioms scaled873_endpoint
#print axioms scaled875_endpoint
#print axioms scaled877_endpoint
#print axioms scaled879_endpoint
#print axioms scaled881_endpoint
#print axioms verified_through882

end OppermannP2.D9Terminal.H871
