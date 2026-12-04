import OppermannP2.Analytic.D9CoarseVerified1048Wide
import OppermannP2.Analytic.D9RunReceiptsHeight
import OppermannP2.Analytic.D9TerminalPairsBank374Deep

/-! Retime the checked 1048 run ledger and reuse the same aligned pair bank. -/

namespace OppermannP2.D9Terminal.H1048Wide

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

theorem verified_height_of_books {n h B T S F : ℕ} (first : 1048≤h) (last : h<1058)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (rough_bound : B ≤ scale-expandQuarter physical false (offset h))
    (top_bound : (∑ i∈Ico 498 519,markedBitWords (expandQuarter physical) (offset h) 374 2076 i) ≤ T)
    (space : ℕ→ℕ) (space_total : (∑ i∈Ico 93 498,space i) ≤ S)
    (space_sound : ∀ A i, 1999≤n → (A=n^2 ∨ A=n*(n+1)) → i∈Ico 93 498 →
      (2:ℕ)^(4*h) ≤ (n^2+2*n)^4 →
      |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 2076)| ≤
        value (space i)*halfTableVolume n 374)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*2076*halfTableVolume n 374 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (4*(h+1):ℕ) 2076 m)
    (margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 2076/scale:ℕ):ℤ) -
      ((8814234811574+S+T:ℕ):ℤ) - dyadicSquareDebit (4*h) 374 scale+F) :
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
    (J:=4*(h+1)) (z:=374) (Y:=2076) («width»:=28913) (offset:=offset h) (split:=498)
    (F:=F) (B:=B) (H:=8814234811574) (S:=S) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic space
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    rough_bound harmonic_exact.le space_total top_bound margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (374/4) ((2076-1)/4) := by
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

noncomputable def runSpatialAt (H i : ℕ) : ℕ := productWord (heightWord (H-1048)) (runSpatial i)

theorem runSpatialAt_sound {n A i H : ℕ} (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 1048≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 93 498) :
    |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 2076)| ≤
      value (runSpatialAt H i)*halfTableVolume n 374 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_height Registry1048Wide.checked Registry1048Wide.lookup physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))

theorem runSpatialAt_total (H : ℕ) :
    (∑ i∈Ico 93 498,runSpatialAt H i)≤productWord (heightWord (H-1048)) 105541495776+405 :=
  sum_height_words_le (Ico 93 498) runSpatial runSpatial_total.le

private def lowerTail : ℕ := packedLowerTail% physical,5106
private def upperTail : ℕ := packedUpperTail% physical,7099
private def roughAt (h : ℕ) : ℕ := roughRead lowerTail 5106 h
private def markAt (h : ℕ) : ℕ := topRead upperTail 7099 h 2076 498

private theorem rough_bound {first h : ℕ} (higher : first≤h) (past : h<1058) :
    roughAt first ≤ scale-expandQuarter physical false (offset h) := by
  have at_first := rough_eq (words:=physical) (tail:=lowerTail) (start:=5106) (h:=first)
    (by rfl) (by unfold offset; omega)
  apply at_first.ge.trans
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone higher) (by unfold offset; omega)) _

private theorem mark_bound {first h : ℕ} (known : 1048 ≤ first) (higher : first ≤ h) (past : h < 1058) :
    (∑ i∈Ico 498 519,markedBitWords (expandQuarter physical) (offset h) 374 2076 i) ≤ markAt first := by
  have concrete := top_le (words:=physical) (tail:=upperTail) (start:=7099) (h:=h) (z:=374) (Y:=2076) (split:=498)
    (by rfl) (by unfold offset; omega) (by decide)
  exact concrete.trans (topRead_le_at_left (words:=physical) (tail:=upperTail) (start:=7099)
    (first:=first) (h:=h) (Y:=2076) (split:=498) ordered_table (by rfl) higher
    (by unfold offset; omega) (by unfold offset; omega))

private theorem charge1054_chunk0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1054 4220 2076 171 i)=87606506507 := by
  decide +kernel

private theorem charge1054_prefix0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1054 4220 2076 171 i)=87606506507 :=
  charge1054_chunk0

private theorem charge1054_chunk1 :
    (∑ i∈Finset.Ico 2 4,shortPairRow 374 1054 4220 2076 171 i)=112547091728 := by
  decide +kernel

private theorem charge1054_prefix1 :
    (∑ i∈Finset.Ico 0 4,shortPairRow 374 1054 4220 2076 171 i)=200153598235 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1054 4220 2076 171) (by decide : 0 ≤ 2)
      (by decide : 2 ≤ 4),charge1054_prefix0,charge1054_chunk1]

private theorem charge1054_chunk2 :
    (∑ i∈Finset.Ico 4 6,shortPairRow 374 1054 4220 2076 171 i)=84479202329 := by
  decide +kernel

private theorem charge1054_prefix2 :
    (∑ i∈Finset.Ico 0 6,shortPairRow 374 1054 4220 2076 171 i)=284632800564 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1054 4220 2076 171) (by decide : 0 ≤ 4)
      (by decide : 4 ≤ 6),charge1054_prefix1,charge1054_chunk2]

private theorem charge1054_chunk3 :
    (∑ i∈Finset.Ico 6 8,shortPairRow 374 1054 4220 2076 171 i)=61392335757 := by
  decide +kernel

private theorem charge1054_prefix3 :
    (∑ i∈Finset.Ico 0 8,shortPairRow 374 1054 4220 2076 171 i)=346025136321 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1054 4220 2076 171) (by decide : 0 ≤ 6)
      (by decide : 6 ≤ 8),charge1054_prefix2,charge1054_chunk3]

private theorem charge1054_chunk4 :
    (∑ i∈Finset.Ico 8 10,shortPairRow 374 1054 4220 2076 171 i)=42677644356 := by
  decide +kernel

private theorem charge1054_prefix4 :
    (∑ i∈Finset.Ico 0 10,shortPairRow 374 1054 4220 2076 171 i)=388702780677 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1054 4220 2076 171) (by decide : 0 ≤ 8)
      (by decide : 8 ≤ 10),charge1054_prefix3,charge1054_chunk4]

private theorem charge1054_chunk5 :
    (∑ i∈Finset.Ico 10 12,shortPairRow 374 1054 4220 2076 171 i)=27840056893 := by
  decide +kernel

private theorem charge1054_prefix5 :
    (∑ i∈Finset.Ico 0 12,shortPairRow 374 1054 4220 2076 171 i)=416542837570 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1054 4220 2076 171) (by decide : 0 ≤ 10)
      (by decide : 10 ≤ 12),charge1054_prefix4,charge1054_chunk5]

private theorem charge1054_chunk6 :
    (∑ i∈Finset.Ico 12 14,shortPairRow 374 1054 4220 2076 171 i)=16479321550 := by
  decide +kernel

private theorem charge1054_prefix6 :
    (∑ i∈Finset.Ico 0 14,shortPairRow 374 1054 4220 2076 171 i)=433022159120 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1054 4220 2076 171) (by decide : 0 ≤ 12)
      (by decide : 12 ≤ 14),charge1054_prefix5,charge1054_chunk6]

private theorem charge1054_chunk7 :
    (∑ i∈Finset.Ico 14 16,shortPairRow 374 1054 4220 2076 171 i)=8275254479 := by
  decide +kernel

private theorem charge1054_prefix7 :
    (∑ i∈Finset.Ico 0 16,shortPairRow 374 1054 4220 2076 171 i)=441297413599 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1054 4220 2076 171) (by decide : 0 ≤ 14)
      (by decide : 14 ≤ 16),charge1054_prefix6,charge1054_chunk7]

private theorem charge1054_chunk8 :
    (∑ i∈Finset.Ico 16 18,shortPairRow 374 1054 4220 2076 171 i)=2977131178 := by
  decide +kernel

private theorem charge1054_prefix8 :
    (∑ i∈Finset.Ico 0 18,shortPairRow 374 1054 4220 2076 171 i)=444274544777 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1054 4220 2076 171) (by decide : 0 ≤ 16)
      (by decide : 16 ≤ 18),charge1054_prefix7,charge1054_chunk8]

private theorem charge1054_chunk9 :
    (∑ i∈Finset.Ico 18 20,shortPairRow 374 1054 4220 2076 171 i)=395386396 := by
  decide +kernel

private theorem charge1054_prefix9 :
    (∑ i∈Finset.Ico 0 20,shortPairRow 374 1054 4220 2076 171 i)=444669931173 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1054 4220 2076 171) (by decide : 0 ≤ 18)
      (by decide : 18 ≤ 20),charge1054_prefix8,charge1054_chunk9]

private theorem charge1054_chunk10 :
    (∑ i∈Finset.Ico 20 22,shortPairRow 374 1054 4220 2076 171 i)=0 := by
  decide +kernel

private theorem charge1054_prefix10 :
    (∑ i∈Finset.Ico 0 22,shortPairRow 374 1054 4220 2076 171 i)=444669931173 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1054 4220 2076 171) (by decide : 0 ≤ 20)
      (by decide : 20 ≤ 22),charge1054_prefix9,charge1054_chunk10]

private theorem charge1054 :
    444669931173 ≤ ∑ i∈range 22,shortPairRow 374 1054 4220 2076 171 i := by
  rw [←Nat.Ico_zero_eq_range]
  exact charge1054_prefix10.ge

private theorem refund1054 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^4216≤((n+1)^2-1)^4) (enough : 4220≤J) :
    (444669931173:ℝ)*2076*halfTableVolume n 374 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 2076 m := by
  apply shortPair_refund_read (h:=1054) (J₀:=4220) (rows:=22) (cols:=171) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge1054
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

private theorem charge1057_chunk0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1057 4232 2076 172 i)=89312657696 := by
  decide +kernel

private theorem charge1057_prefix0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1057 4232 2076 172 i)=89312657696 :=
  charge1057_chunk0

private theorem charge1057_chunk1 :
    (∑ i∈Finset.Ico 2 4,shortPairRow 374 1057 4232 2076 172 i)=114954531589 := by
  decide +kernel

private theorem charge1057_prefix1 :
    (∑ i∈Finset.Ico 0 4,shortPairRow 374 1057 4232 2076 172 i)=204267189285 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1057 4232 2076 172) (by decide : 0 ≤ 2)
      (by decide : 2 ≤ 4),charge1057_prefix0,charge1057_chunk1]

private theorem charge1057_chunk2 :
    (∑ i∈Finset.Ico 4 6,shortPairRow 374 1057 4232 2076 172 i)=86528992584 := by
  decide +kernel

private theorem charge1057_prefix2 :
    (∑ i∈Finset.Ico 0 6,shortPairRow 374 1057 4232 2076 172 i)=290796181869 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1057 4232 2076 172) (by decide : 0 ≤ 4)
      (by decide : 4 ≤ 6),charge1057_prefix1,charge1057_chunk2]

private theorem charge1057_chunk3 :
    (∑ i∈Finset.Ico 6 8,shortPairRow 374 1057 4232 2076 172 i)=63114119229 := by
  decide +kernel

private theorem charge1057_prefix3 :
    (∑ i∈Finset.Ico 0 8,shortPairRow 374 1057 4232 2076 172 i)=353910301098 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1057 4232 2076 172) (by decide : 0 ≤ 6)
      (by decide : 6 ≤ 8),charge1057_prefix2,charge1057_chunk3]

private theorem charge1057_chunk4 :
    (∑ i∈Finset.Ico 8 10,shortPairRow 374 1057 4232 2076 172 i)=44096176553 := by
  decide +kernel

private theorem charge1057_prefix4 :
    (∑ i∈Finset.Ico 0 10,shortPairRow 374 1057 4232 2076 172 i)=398006477651 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1057 4232 2076 172) (by decide : 0 ≤ 8)
      (by decide : 8 ≤ 10),charge1057_prefix3,charge1057_chunk4]

private theorem charge1057_chunk5 :
    (∑ i∈Finset.Ico 10 12,shortPairRow 374 1057 4232 2076 172 i)=28975761497 := by
  decide +kernel

private theorem charge1057_prefix5 :
    (∑ i∈Finset.Ico 0 12,shortPairRow 374 1057 4232 2076 172 i)=426982239148 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1057 4232 2076 172) (by decide : 0 ≤ 10)
      (by decide : 10 ≤ 12),charge1057_prefix4,charge1057_chunk5]

private theorem charge1057_chunk6 :
    (∑ i∈Finset.Ico 12 14,shortPairRow 374 1057 4232 2076 172 i)=17348697616 := by
  decide +kernel

private theorem charge1057_prefix6 :
    (∑ i∈Finset.Ico 0 14,shortPairRow 374 1057 4232 2076 172 i)=444330936764 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1057 4232 2076 172) (by decide : 0 ≤ 12)
      (by decide : 12 ≤ 14),charge1057_prefix5,charge1057_chunk6]

private theorem charge1057_chunk7 :
    (∑ i∈Finset.Ico 14 16,shortPairRow 374 1057 4232 2076 172 i)=8891075658 := by
  decide +kernel

private theorem charge1057_prefix7 :
    (∑ i∈Finset.Ico 0 16,shortPairRow 374 1057 4232 2076 172 i)=453222012422 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1057 4232 2076 172) (by decide : 0 ≤ 14)
      (by decide : 14 ≤ 16),charge1057_prefix6,charge1057_chunk7]

private theorem charge1057_chunk8 :
    (∑ i∈Finset.Ico 16 18,shortPairRow 374 1057 4232 2076 172 i)=3348370692 := by
  decide +kernel

private theorem charge1057_prefix8 :
    (∑ i∈Finset.Ico 0 18,shortPairRow 374 1057 4232 2076 172 i)=456570383114 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1057 4232 2076 172) (by decide : 0 ≤ 16)
      (by decide : 16 ≤ 18),charge1057_prefix7,charge1057_chunk8]

private theorem charge1057_chunk9 :
    (∑ i∈Finset.Ico 18 20,shortPairRow 374 1057 4232 2076 172 i)=527681990 := by
  decide +kernel

private theorem charge1057_prefix9 :
    (∑ i∈Finset.Ico 0 20,shortPairRow 374 1057 4232 2076 172 i)=457098065104 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1057 4232 2076 172) (by decide : 0 ≤ 18)
      (by decide : 18 ≤ 20),charge1057_prefix8,charge1057_chunk9]

private theorem charge1057_chunk10 :
    (∑ i∈Finset.Ico 20 22,shortPairRow 374 1057 4232 2076 172 i)=0 := by
  decide +kernel

private theorem charge1057_prefix10 :
    (∑ i∈Finset.Ico 0 22,shortPairRow 374 1057 4232 2076 172 i)=457098065104 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1057 4232 2076 172) (by decide : 0 ≤ 20)
      (by decide : 20 ≤ 22),charge1057_prefix9,charge1057_chunk10]

private theorem charge1057 :
    457098065104 ≤ ∑ i∈range 22,shortPairRow 374 1057 4232 2076 172 i := by
  rw [←Nat.Ico_zero_eq_range]
  exact charge1057_prefix10.ge

private theorem refund1057 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^4228≤((n+1)^2-1)^4) (enough : 4232≤J) :
    (457098065104:ℝ)*2076*halfTableVolume n 374 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 2076 m := by
  apply shortPair_refund_read (h:=1057) (J₀:=4232) (rows:=22) (cols:=172) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge1057
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

theorem scaled1049_endpoint :
    (((roughAt 1049*initialWord (4*1050) 2076/scale:ℕ):ℤ) -
      ((8814234811574+81383619063+markAt 1049:ℕ):ℤ)-((1:ℕ):ℤ)+((420499598464:ℕ):ℤ)) =
       12733849641 := by decide +kernel

theorem scaled1050_endpoint :
    (((roughAt 1050*initialWord (4*1051) 2076/scale:ℕ):ℤ) -
      ((8814234811574+62755349258+markAt 1050:ℕ):ℤ)-((1:ℕ):ℤ)+((420499598464:ℕ):ℤ)) =
       16697809542 := by decide +kernel

theorem scaled1051_endpoint :
    (((roughAt 1051*initialWord (4*1052) 2076/scale:ℕ):ℤ) -
      ((8814234811574+48390989582+markAt 1051:ℕ):ℤ)-((1:ℕ):ℤ)+((420499598464:ℕ):ℤ)) =
       16292594609 := by decide +kernel

theorem scaled1052_endpoint :
    (((roughAt 1052*initialWord (4*1053) 2076/scale:ℕ):ℤ) -
      ((8814234811574+37314554085+markAt 1052:ℕ):ℤ)-((1:ℕ):ℤ)+((420499598464:ℕ):ℤ)) =
       12502485099 := by decide +kernel

theorem scaled1053_endpoint :
    (((roughAt 1053*initialWord (4*1054) 2076/scale:ℕ):ℤ) -
      ((8814234811574+28773454721+markAt 1053:ℕ):ℤ)-((1:ℕ):ℤ)+((420499598464:ℕ):ℤ)) =
       6087086340 := by decide +kernel

theorem scaled1054_endpoint :
    (((roughAt 1054*initialWord (4*1056) 2076/scale:ℕ):ℤ) -
      ((8814234811574+22187366770+markAt 1054:ℕ):ℤ)-((1:ℕ):ℤ)+((444669931173:ℕ):ℤ)) =
       4856881562 := by decide +kernel

theorem scaled1056_endpoint :
    (((roughAt 1056*initialWord (4*1057) 2076/scale:ℕ):ℤ) -
      ((8814234811574+13192687377+markAt 1056:ℕ):ℤ)-((1:ℕ):ℤ)+((444669931173:ℕ):ℤ)) =
       470371744 := by decide +kernel

theorem scaled1057_endpoint :
    (((roughAt 1057*initialWord (4*1058) 2076/scale:ℕ):ℤ) -
      ((8814234811574+10172952738+markAt 1057:ℕ):ℤ)-((1:ℕ):ℤ)+((457098065104:ℕ):ℤ)) =
       645638322 := by decide +kernel

private theorem verified_scaled_cell {n h first past S F : ℕ} (anchorUsed : 1048≤first)
    (loHeight : first≤h) (to_ : h<past) (pastValid : past≤1058)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (paid : productWord (heightWord (first-1048)) 105541495776+405 ≤ S)
    (pairs : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*2076*halfTableVolume n 374 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (4*(h+1):ℕ) 2076 m)
    (positive : (0:ℤ)<((roughAt first*initialWord (4*past) 2076/scale:ℕ):ℤ) -
      ((8814234811574+S+markAt first:ℕ):ℤ)-((1:ℕ):ℤ)+(F:ℤ)) : HoldsAt n := by
  have square := square_debit_le_at_left (show 4*1048≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*1048) 374 scale≤1)
  refine verified_height_of_books (anchorUsed.trans loHeight) (to_.trans_le pastValid) lo hi
    (rough_bound loHeight (to_.trans_le pastValid)) (mark_bound anchorUsed loHeight (to_.trans_le pastValid))
    (runSpatialAt first) ((runSpatialAt_total first).trans paid) ?_ pairs
    (integer_margin_of_right to_ le_rfl le_rfl square positive)
  intro A i hn side inside lower
  exact runSpatialAt_sound hn side anchorUsed
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 loHeight)).trans lower) inside

theorem verified_after1049_height {n h : ℕ} (first : 1049≤h) (past : h<1058)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases before1050 : h<1050
  · refine verified_scaled_cell (first:=1049) (past:=1050) (S:=81383619063) (F:=420499598464)
      (by decide) first before1050 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1049_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4192≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1051 : h<1051
  · refine verified_scaled_cell (first:=1050) (past:=1051) (S:=62755349258) (F:=420499598464)
      (by decide) (le_of_not_gt before1050) before1051 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1050_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4192≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1052 : h<1052
  · refine verified_scaled_cell (first:=1051) (past:=1052) (S:=48390989582) (F:=420499598464)
      (by decide) (le_of_not_gt before1051) before1052 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1051_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4192≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1053 : h<1053
  · refine verified_scaled_cell (first:=1052) (past:=1053) (S:=37314554085) (F:=420499598464)
      (by decide) (le_of_not_gt before1052) before1053 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1052_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4192≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1054 : h<1054
  · refine verified_scaled_cell (first:=1053) (past:=1054) (S:=28773454721) (F:=420499598464)
      (by decide) (le_of_not_gt before1053) before1054 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1053_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4192≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1056 : h<1056
  · refine verified_scaled_cell (first:=1054) (past:=1056) (S:=22187366770) (F:=444669931173)
      (by decide) (le_of_not_gt before1054) before1056 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1054_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4216≤4*h by omega)).trans raw
    exact refund1054 large left rawAt (by omega)
  by_cases before1057 : h<1057
  · refine verified_scaled_cell (first:=1056) (past:=1057) (S:=13192687377) (F:=444669931173)
      (by decide) (le_of_not_gt before1056) before1057 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1056_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4216≤4*h by omega)).trans raw
    exact refund1054 large left rawAt (by omega)
  refine verified_scaled_cell (first:=1057) (past:=1058) (S:=10172952738) (F:=457098065104)
      (by decide) (le_of_not_gt before1057) past (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1057_endpoint]; decide)
  intro A large left raw
  have rawAt := (Nat.pow_le_pow_right (by decide) (show 4228≤4*h by omega)).trans raw
  exact refund1057 large left rawAt (by omega)

theorem verified_through1058 {n : ℕ} (lo : 2^1048≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^1058) : HoldsAt n := by
  by_cases earlier : (n+1)^2-1<2^1049
  · exact verified lo earlier
  exact of_binary_height_cells (fun _ => verified_after1049_height) (le_of_not_gt earlier) hi

#print axioms runSpatialAt_sound
#print axioms scaled1049_endpoint
#print axioms scaled1050_endpoint
#print axioms scaled1051_endpoint
#print axioms scaled1052_endpoint
#print axioms scaled1053_endpoint
#print axioms scaled1054_endpoint
#print axioms scaled1056_endpoint
#print axioms scaled1057_endpoint
#print axioms verified_through1058

end OppermannP2.D9Terminal.H1048Wide
