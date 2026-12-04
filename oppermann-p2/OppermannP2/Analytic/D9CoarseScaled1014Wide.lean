import OppermannP2.Analytic.D9CoarseVerified1014Wide
import OppermannP2.Analytic.D9RunReceiptsHeight
import OppermannP2.Analytic.D9TerminalPairsBank374Deep

/-! Retime the checked 1014 run ledger and reuse the same aligned pair bank. -/

namespace OppermannP2.D9Terminal.H1014Wide

open Finset FineD9 SievePointwise
open SharedZ374 (shortPairRow shortPair_refund_read)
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

theorem verified_height_of_books {n h B T S F : ℕ} (first : 1014≤h) (last : h<1026)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (rough_bound : B ≤ scale-expandQuarter physical false (offset h))
    (top_bound : (∑ i∈Ico 479 500,markedBitWords (expandQuarter physical) (offset h) 374 1998 i) ≤ T)
    (space : ℕ→ℕ) (space_total : (∑ i∈Ico 93 479,space i) ≤ S)
    (space_sound : ∀ A i, 1999≤n → (A=n^2 ∨ A=n*(n+1)) → i∈Ico 93 479 →
      (2:ℕ)^(4*h) ≤ (n^2+2*n)^4 →
      |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 1998)| ≤
        value (space i)*halfTableVolume n 374)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1998*halfTableVolume n 374 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (4*(h+1):ℕ) 1998 m)
    (margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 1998/scale:ℕ):ℤ) -
      ((8593637891459+S+T:ℕ):ℤ) - dyadicSquareDebit (4*h) 374 scale+F) :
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
    (J:=4*(h+1)) (z:=374) (Y:=1998) («width»:=28913) (offset:=offset h) (split:=479)
    (F:=F) (B:=B) (H:=8593637891459) (S:=S) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic space
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    rough_bound harmonic_exact.le space_total top_bound margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (374/4) ((1998-1)/4) := by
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

noncomputable def runSpatialAt (H i : ℕ) : ℕ := productWord (heightWord (H-1014)) (runSpatial i)

theorem runSpatialAt_sound {n A i H : ℕ} (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 1014≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 93 479) :
    |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 1998)| ≤
      value (runSpatialAt H i)*halfTableVolume n 374 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_height Registry1014Wide.checked Registry1014Wide.lookup physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))

theorem runSpatialAt_total (H : ℕ) :
    (∑ i∈Ico 93 479,runSpatialAt H i)≤productWord (heightWord (H-1014)) 150138261828+386 :=
  sum_height_words_le (Ico 93 479) runSpatial runSpatial_total.le

private def lowerTail : ℕ := packedLowerTail% physical,5170
private def upperTail : ℕ := packedUpperTail% physical,7087
private def roughAt (h : ℕ) : ℕ := roughRead lowerTail 5170 h
private def markAt (h : ℕ) : ℕ := topRead upperTail 7087 h 1998 479

private theorem rough_bound {first h : ℕ} (higher : first≤h) (past : h<1026) :
    roughAt first ≤ scale-expandQuarter physical false (offset h) := by
  have at_first := rough_eq (words:=physical) (tail:=lowerTail) (start:=5170) (h:=first)
    (by rfl) (by unfold offset; omega)
  apply at_first.ge.trans
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone higher) (by unfold offset; omega)) _

private theorem mark_bound {first h : ℕ} (known : 1014 ≤ first) (higher : first ≤ h) (past : h < 1026) :
    (∑ i∈Ico 479 500,markedBitWords (expandQuarter physical) (offset h) 374 1998 i) ≤ markAt first := by
  have concrete := top_le (words:=physical) (tail:=upperTail) (start:=7087) (h:=h) (z:=374) (Y:=1998) (split:=479)
    (by rfl) (by unfold offset; omega) (by decide)
  exact concrete.trans (topRead_le_at_left (words:=physical) (tail:=upperTail) (start:=7087)
    (first:=first) (h:=h) (Y:=1998) (split:=479) ordered_table (by rfl) higher
    (by unfold offset; omega) (by unfold offset; omega))

private theorem charge1023_chunk0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1023 4096 1998 163 i)=78816855883 := by
  decide +kernel

private theorem charge1023_prefix0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1023 4096 1998 163 i)=78816855883 :=
  charge1023_chunk0

private theorem charge1023_chunk1 :
    (∑ i∈Finset.Ico 2 4,shortPairRow 374 1023 4096 1998 163 i)=99105088726 := by
  decide +kernel

private theorem charge1023_prefix1 :
    (∑ i∈Finset.Ico 0 4,shortPairRow 374 1023 4096 1998 163 i)=177921944609 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1023 4096 1998 163) (by decide : 0 ≤ 2)
      (by decide : 2 ≤ 4),charge1023_prefix0,charge1023_chunk1]

private theorem charge1023_chunk2 :
    (∑ i∈Finset.Ico 4 6,shortPairRow 374 1023 4096 1998 163 i)=71993651296 := by
  decide +kernel

private theorem charge1023_prefix2 :
    (∑ i∈Finset.Ico 0 6,shortPairRow 374 1023 4096 1998 163 i)=249915595905 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1023 4096 1998 163) (by decide : 0 ≤ 4)
      (by decide : 4 ≤ 6),charge1023_prefix1,charge1023_chunk2]

private theorem charge1023_chunk3 :
    (∑ i∈Finset.Ico 6 8,shortPairRow 374 1023 4096 1998 163 i)=50063548444 := by
  decide +kernel

private theorem charge1023_prefix3 :
    (∑ i∈Finset.Ico 0 8,shortPairRow 374 1023 4096 1998 163 i)=299979144349 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1023 4096 1998 163) (by decide : 0 ≤ 6)
      (by decide : 6 ≤ 8),charge1023_prefix2,charge1023_chunk3]

private theorem charge1023_chunk4 :
    (∑ i∈Finset.Ico 8 10,shortPairRow 374 1023 4096 1998 163 i)=32702193168 := by
  decide +kernel

private theorem charge1023_prefix4 :
    (∑ i∈Finset.Ico 0 10,shortPairRow 374 1023 4096 1998 163 i)=332681337517 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1023 4096 1998 163) (by decide : 0 ≤ 8)
      (by decide : 8 ≤ 10),charge1023_prefix3,charge1023_chunk4]

private theorem charge1023_chunk5 :
    (∑ i∈Finset.Ico 10 12,shortPairRow 374 1023 4096 1998 163 i)=19416514901 := by
  decide +kernel

private theorem charge1023_prefix5 :
    (∑ i∈Finset.Ico 0 12,shortPairRow 374 1023 4096 1998 163 i)=352097852418 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1023 4096 1998 163) (by decide : 0 ≤ 10)
      (by decide : 10 ≤ 12),charge1023_prefix4,charge1023_chunk5]

private theorem charge1023_chunk6 :
    (∑ i∈Finset.Ico 12 14,shortPairRow 374 1023 4096 1998 163 i)=9813972571 := by
  decide +kernel

private theorem charge1023_prefix6 :
    (∑ i∈Finset.Ico 0 14,shortPairRow 374 1023 4096 1998 163 i)=361911824989 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1023 4096 1998 163) (by decide : 0 ≤ 12)
      (by decide : 12 ≤ 14),charge1023_prefix5,charge1023_chunk6]

private theorem charge1023_chunk7 :
    (∑ i∈Finset.Ico 14 16,shortPairRow 374 1023 4096 1998 163 i)=3588180067 := by
  decide +kernel

private theorem charge1023_prefix7 :
    (∑ i∈Finset.Ico 0 16,shortPairRow 374 1023 4096 1998 163 i)=365500005056 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1023 4096 1998 163) (by decide : 0 ≤ 14)
      (by decide : 14 ≤ 16),charge1023_prefix6,charge1023_chunk7]

private theorem charge1023_chunk8 :
    (∑ i∈Finset.Ico 16 18,shortPairRow 374 1023 4096 1998 163 i)=508994281 := by
  decide +kernel

private theorem charge1023_prefix8 :
    (∑ i∈Finset.Ico 0 18,shortPairRow 374 1023 4096 1998 163 i)=366008999337 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1023 4096 1998 163) (by decide : 0 ≤ 16)
      (by decide : 16 ≤ 18),charge1023_prefix7,charge1023_chunk8]

private theorem charge1023_chunk9 :
    (∑ i∈Finset.Ico 18 20,shortPairRow 374 1023 4096 1998 163 i)=0 := by
  decide +kernel

private theorem charge1023_prefix9 :
    (∑ i∈Finset.Ico 0 20,shortPairRow 374 1023 4096 1998 163 i)=366008999337 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1023 4096 1998 163) (by decide : 0 ≤ 18)
      (by decide : 18 ≤ 20),charge1023_prefix8,charge1023_chunk9]

private theorem charge1023_chunk10 :
    (∑ i∈Finset.Ico 20 22,shortPairRow 374 1023 4096 1998 163 i)=0 := by
  decide +kernel

private theorem charge1023_prefix10 :
    (∑ i∈Finset.Ico 0 22,shortPairRow 374 1023 4096 1998 163 i)=366008999337 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1023 4096 1998 163) (by decide : 0 ≤ 20)
      (by decide : 20 ≤ 22),charge1023_prefix9,charge1023_chunk10]

private theorem charge1023 :
    366008999337 ≤ ∑ i∈range 22,shortPairRow 374 1023 4096 1998 163 i := by
  rw [←Nat.Ico_zero_eq_range]
  exact charge1023_prefix10.ge

private theorem refund1023 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^4092≤((n+1)^2-1)^4) (enough : 4096≤J) :
    (366008999337:ℝ)*1998*halfTableVolume n 374 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 1998 m := by
  apply shortPair_refund_read (h:=1023) (J₀:=4096) (rows:=22) (cols:=163) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge1023
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

theorem scaled1015_endpoint :
    (((roughAt 1015*initialWord (4*1017) 1998/scale:ℕ):ℤ) -
      ((8593637891459+115772426736+markAt 1015:ℕ):ℤ)-((1:ℕ):ℤ)+((333156555926:ℕ):ℤ)) =
       2899906334 := by decide +kernel

theorem scaled1017_endpoint :
    (((roughAt 1017*initialWord (4*1020) 1998/scale:ℕ):ℤ) -
      ((8593637891459+68838696955+markAt 1017:ℕ):ℤ)-((1:ℕ):ℤ)+((333156555926:ℕ):ℤ)) =
       821575631 := by decide +kernel

theorem scaled1020_endpoint :
    (((roughAt 1020*initialWord (4*1022) 1998/scale:ℕ):ℤ) -
      ((8593637891459+31562681927+markAt 1020:ℕ):ℤ)-((1:ℕ):ℤ)+((333156555926:ℕ):ℤ)) =
       8025133834 := by decide +kernel

theorem scaled1022_endpoint :
    (((roughAt 1022*initialWord (4*1023) 1998/scale:ℕ):ℤ) -
      ((8593637891459+18767283115+markAt 1022:ℕ):ℤ)-((1:ℕ):ℤ)+((333156555926:ℕ):ℤ)) =
       6327198528 := by decide +kernel

theorem scaled1023_endpoint :
    (((roughAt 1023*initialWord (4*1025) 1998/scale:ℕ):ℤ) -
      ((8593637891459+14471553680+markAt 1023:ℕ):ℤ)-((1:ℕ):ℤ)+((366008999337:ℕ):ℤ)) =
       9742322754 := by decide +kernel

theorem scaled1025_endpoint :
    (((roughAt 1025*initialWord (4*1026) 1998/scale:ℕ):ℤ) -
      ((8593637891459+8604837458+markAt 1025:ℕ):ℤ)-((1:ℕ):ℤ)+((366008999337:ℕ):ℤ)) =
       798993968 := by decide +kernel

private theorem verified_scaled_cell {n h first past S F : ℕ} (anchorUsed : 1014≤first)
    (loHeight : first≤h) (to_ : h<past) (pastValid : past≤1026)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (paid : productWord (heightWord (first-1014)) 150138261828+386 ≤ S)
    (pairs : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1998*halfTableVolume n 374 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (4*(h+1):ℕ) 1998 m)
    (positive : (0:ℤ)<((roughAt first*initialWord (4*past) 1998/scale:ℕ):ℤ) -
      ((8593637891459+S+markAt first:ℕ):ℤ)-((1:ℕ):ℤ)+(F:ℤ)) : HoldsAt n := by
  have square := square_debit_le_at_left (show 4*1014≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*1014) 374 scale≤1)
  refine verified_height_of_books (anchorUsed.trans loHeight) (to_.trans_le pastValid) lo hi
    (rough_bound loHeight (to_.trans_le pastValid)) (mark_bound anchorUsed loHeight (to_.trans_le pastValid))
    (runSpatialAt first) ((runSpatialAt_total first).trans paid) ?_ pairs
    (integer_margin_of_right to_ le_rfl le_rfl square positive)
  intro A i hn side inside lower
  exact runSpatialAt_sound hn side anchorUsed
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 loHeight)).trans lower) inside

theorem verified_after1015_height {n h : ℕ} (first : 1015≤h) (past : h<1026)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases before1017 : h<1017
  · refine verified_scaled_cell (first:=1015) (past:=1017) (S:=115772426736) (F:=333156555926)
      (by decide) first before1017 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1015_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4056≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1020 : h<1020
  · refine verified_scaled_cell (first:=1017) (past:=1020) (S:=68838696955) (F:=333156555926)
      (by decide) (le_of_not_gt before1017) before1020 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1017_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4056≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1022 : h<1022
  · refine verified_scaled_cell (first:=1020) (past:=1022) (S:=31562681927) (F:=333156555926)
      (by decide) (le_of_not_gt before1020) before1022 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1020_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4056≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1023 : h<1023
  · refine verified_scaled_cell (first:=1022) (past:=1023) (S:=18767283115) (F:=333156555926)
      (by decide) (le_of_not_gt before1022) before1023 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1022_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4056≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1025 : h<1025
  · refine verified_scaled_cell (first:=1023) (past:=1025) (S:=14471553680) (F:=366008999337)
      (by decide) (le_of_not_gt before1023) before1025 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1023_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4092≤4*h by omega)).trans raw
    exact refund1023 large left rawAt (by omega)
  refine verified_scaled_cell (first:=1025) (past:=1026) (S:=8604837458) (F:=366008999337)
      (by decide) (le_of_not_gt before1025) past (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1025_endpoint]; decide)
  intro A large left raw
  have rawAt := (Nat.pow_le_pow_right (by decide) (show 4092≤4*h by omega)).trans raw
  exact refund1023 large left rawAt (by omega)

theorem verified_through1026 {n : ℕ} (lo : 2^1014≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^1026) : HoldsAt n := by
  by_cases earlier : (n+1)^2-1<2^1015
  · exact verified lo earlier
  exact of_binary_height_cells (fun _ => verified_after1015_height) (le_of_not_gt earlier) hi

#print axioms runSpatialAt_sound
#print axioms scaled1015_endpoint
#print axioms scaled1017_endpoint
#print axioms scaled1020_endpoint
#print axioms scaled1022_endpoint
#print axioms scaled1023_endpoint
#print axioms scaled1025_endpoint
#print axioms verified_through1026

end OppermannP2.D9Terminal.H1014Wide
