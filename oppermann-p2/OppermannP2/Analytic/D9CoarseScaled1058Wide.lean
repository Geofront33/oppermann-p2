import OppermannP2.Analytic.D9CoarseVerified1058Wide
import OppermannP2.Analytic.D9RunReceiptsHeight
import OppermannP2.Analytic.D9TerminalPairsBank374Deep

/-! Retime the checked 1058 run ledger and reuse the same aligned pair bank. -/

namespace OppermannP2.D9Terminal.H1058Wide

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

theorem verified_height_of_books {n h B T S F : ℕ} (first : 1058≤h) (last : h<1067)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (rough_bound : B ≤ scale-expandQuarter physical false (offset h))
    (top_bound : (∑ i∈Ico 500 521,markedBitWords (expandQuarter physical) (offset h) 374 2084 i) ≤ T)
    (space : ℕ→ℕ) (space_total : (∑ i∈Ico 93 500,space i) ≤ S)
    (space_sound : ∀ A i, 1999≤n → (A=n^2 ∨ A=n*(n+1)) → i∈Ico 93 500 →
      (2:ℕ)^(4*h) ≤ (n^2+2*n)^4 →
      |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 2084)| ≤
        value (space i)*halfTableVolume n 374)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*2084*halfTableVolume n 374 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (4*(h+1):ℕ) 2084 m)
    (margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 2084/scale:ℕ):ℤ) -
      ((8769829089369+S+T:ℕ):ℤ) - dyadicSquareDebit (4*h) 374 scale+F) :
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
    (J:=4*(h+1)) (z:=374) (Y:=2084) («width»:=28913) (offset:=offset h) (split:=500)
    (F:=F) (B:=B) (H:=8769829089369) (S:=S) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic space
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    rough_bound harmonic_exact.le space_total top_bound margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (374/4) ((2084-1)/4) := by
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

noncomputable def runSpatialAt (H i : ℕ) : ℕ := productWord (heightWord (H-1058)) (runSpatial i)

theorem runSpatialAt_sound {n A i H : ℕ} (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 1058≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 93 500) :
    |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 2084)| ≤
      value (runSpatialAt H i)*halfTableVolume n 374 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_height Registry1058Wide.checked Registry1058Wide.lookup physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))

theorem runSpatialAt_total (H : ℕ) :
    (∑ i∈Ico 93 500,runSpatialAt H i)≤productWord (heightWord (H-1058)) 93055344116+407 :=
  sum_height_words_le (Ico 93 500) runSpatial runSpatial_total.le

private def lowerTail : ℕ := packedLowerTail% physical,5088
private def upperTail : ℕ := packedUpperTail% physical,7089
private def roughAt (h : ℕ) : ℕ := roughRead lowerTail 5088 h
private def markAt (h : ℕ) : ℕ := topRead upperTail 7089 h 2084 500

private theorem rough_bound {first h : ℕ} (higher : first≤h) (past : h<1067) :
    roughAt first ≤ scale-expandQuarter physical false (offset h) := by
  have at_first := rough_eq (words:=physical) (tail:=lowerTail) (start:=5088) (h:=first)
    (by rfl) (by unfold offset; omega)
  apply at_first.ge.trans
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone higher) (by unfold offset; omega)) _

private theorem mark_bound {first h : ℕ} (known : 1058 ≤ first) (higher : first ≤ h) (past : h < 1067) :
    (∑ i∈Ico 500 521,markedBitWords (expandQuarter physical) (offset h) 374 2084 i) ≤ markAt first := by
  have concrete := top_le (words:=physical) (tail:=upperTail) (start:=7089) (h:=h) (z:=374) (Y:=2084) (split:=500)
    (by rfl) (by unfold offset; omega) (by decide)
  exact concrete.trans (topRead_le_at_left (words:=physical) (tail:=upperTail) (start:=7089)
    (first:=first) (h:=h) (Y:=2084) (split:=500) ordered_table (by rfl) higher
    (by unfold offset; omega) (by unfold offset; omega))

private theorem charge1063_chunk0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1063 4256 2084 173 i)=91793561420 := by
  decide +kernel

private theorem charge1063_prefix0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1063 4256 2084 173 i)=91793561420 :=
  charge1063_chunk0

private theorem charge1063_chunk1 :
    (∑ i∈Finset.Ico 2 4,shortPairRow 374 1063 4256 2084 173 i)=118571366290 := by
  decide +kernel

private theorem charge1063_prefix1 :
    (∑ i∈Finset.Ico 0 4,shortPairRow 374 1063 4256 2084 173 i)=210364927710 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1063 4256 2084 173) (by decide : 0 ≤ 2)
      (by decide : 2 ≤ 4),charge1063_prefix0,charge1063_chunk1]

private theorem charge1063_chunk2 :
    (∑ i∈Finset.Ico 4 6,shortPairRow 374 1063 4256 2084 173 i)=89729888075 := by
  decide +kernel

private theorem charge1063_prefix2 :
    (∑ i∈Finset.Ico 0 6,shortPairRow 374 1063 4256 2084 173 i)=300094815785 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1063 4256 2084 173) (by decide : 0 ≤ 4)
      (by decide : 4 ≤ 6),charge1063_prefix1,charge1063_chunk2]

private theorem charge1063_chunk3 :
    (∑ i∈Finset.Ico 6 8,shortPairRow 374 1063 4256 2084 173 i)=65908076843 := by
  decide +kernel

private theorem charge1063_prefix3 :
    (∑ i∈Finset.Ico 0 8,shortPairRow 374 1063 4256 2084 173 i)=366002892628 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1063 4256 2084 173) (by decide : 0 ≤ 6)
      (by decide : 6 ≤ 8),charge1063_prefix2,charge1063_chunk3]

private theorem charge1063_chunk4 :
    (∑ i∈Finset.Ico 8 10,shortPairRow 374 1063 4256 2084 173 i)=46488250429 := by
  decide +kernel

private theorem charge1063_prefix4 :
    (∑ i∈Finset.Ico 0 10,shortPairRow 374 1063 4256 2084 173 i)=412491143057 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1063 4256 2084 173) (by decide : 0 ≤ 8)
      (by decide : 8 ≤ 10),charge1063_prefix3,charge1063_chunk4]

private theorem charge1063_chunk5 :
    (∑ i∈Finset.Ico 10 12,shortPairRow 374 1063 4256 2084 173 i)=30967062055 := by
  decide +kernel

private theorem charge1063_prefix5 :
    (∑ i∈Finset.Ico 0 12,shortPairRow 374 1063 4256 2084 173 i)=443458205112 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1063 4256 2084 173) (by decide : 0 ≤ 10)
      (by decide : 10 ≤ 12),charge1063_prefix4,charge1063_chunk5]

private theorem charge1063_chunk6 :
    (∑ i∈Finset.Ico 12 14,shortPairRow 374 1063 4256 2084 173 i)=18936280647 := by
  decide +kernel

private theorem charge1063_prefix6 :
    (∑ i∈Finset.Ico 0 14,shortPairRow 374 1063 4256 2084 173 i)=462394485759 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1063 4256 2084 173) (by decide : 0 ≤ 12)
      (by decide : 12 ≤ 14),charge1063_prefix5,charge1063_chunk6]

private theorem charge1063_chunk7 :
    (∑ i∈Finset.Ico 14 16,shortPairRow 374 1063 4256 2084 173 i)=10067671514 := by
  decide +kernel

private theorem charge1063_prefix7 :
    (∑ i∈Finset.Ico 0 16,shortPairRow 374 1063 4256 2084 173 i)=472462157273 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1063 4256 2084 173) (by decide : 0 ≤ 14)
      (by decide : 14 ≤ 16),charge1063_prefix6,charge1063_chunk7]

private theorem charge1063_chunk8 :
    (∑ i∈Finset.Ico 16 18,shortPairRow 374 1063 4256 2084 173 i)=4101937775 := by
  decide +kernel

private theorem charge1063_prefix8 :
    (∑ i∈Finset.Ico 0 18,shortPairRow 374 1063 4256 2084 173 i)=476564095048 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1063 4256 2084 173) (by decide : 0 ≤ 16)
      (by decide : 16 ≤ 18),charge1063_prefix7,charge1063_chunk8]

private theorem charge1063_chunk9 :
    (∑ i∈Finset.Ico 18 20,shortPairRow 374 1063 4256 2084 173 i)=840728019 := by
  decide +kernel

private theorem charge1063_prefix9 :
    (∑ i∈Finset.Ico 0 20,shortPairRow 374 1063 4256 2084 173 i)=477404823067 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1063 4256 2084 173) (by decide : 0 ≤ 18)
      (by decide : 18 ≤ 20),charge1063_prefix8,charge1063_chunk9]

private theorem charge1063_chunk10 :
    (∑ i∈Finset.Ico 20 22,shortPairRow 374 1063 4256 2084 173 i)=2145827 := by
  decide +kernel

private theorem charge1063_prefix10 :
    (∑ i∈Finset.Ico 0 22,shortPairRow 374 1063 4256 2084 173 i)=477406968894 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1063 4256 2084 173) (by decide : 0 ≤ 20)
      (by decide : 20 ≤ 22),charge1063_prefix9,charge1063_chunk10]

private theorem charge1063 :
    477406968894 ≤ ∑ i∈range 22,shortPairRow 374 1063 4256 2084 173 i := by
  rw [←Nat.Ico_zero_eq_range]
  exact charge1063_prefix10.ge

private theorem refund1063 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^4252≤((n+1)^2-1)^4) (enough : 4256≤J) :
    (477406968894:ℝ)*2084*halfTableVolume n 374 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 2084 m := by
  apply shortPair_refund_read (h:=1063) (J₀:=4256) (rows:=22) (cols:=173) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge1063
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

private theorem charge1066_chunk0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1066 4268 2084 174 i)=93520068432 := by
  decide +kernel

private theorem charge1066_prefix0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1066 4268 2084 174 i)=93520068432 :=
  charge1066_chunk0

private theorem charge1066_chunk1 :
    (∑ i∈Finset.Ico 2 4,shortPairRow 374 1066 4268 2084 174 i)=121013397904 := by
  decide +kernel

private theorem charge1066_prefix1 :
    (∑ i∈Finset.Ico 0 4,shortPairRow 374 1066 4268 2084 174 i)=214533466336 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1066 4268 2084 174) (by decide : 0 ≤ 2)
      (by decide : 2 ≤ 4),charge1066_prefix0,charge1066_chunk1]

private theorem charge1066_chunk2 :
    (∑ i∈Finset.Ico 4 6,shortPairRow 374 1066 4268 2084 174 i)=91816520697 := by
  decide +kernel

private theorem charge1066_prefix2 :
    (∑ i∈Finset.Ico 0 6,shortPairRow 374 1066 4268 2084 174 i)=306349987033 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1066 4268 2084 174) (by decide : 0 ≤ 4)
      (by decide : 4 ≤ 6),charge1066_prefix1,charge1066_chunk2]

private theorem charge1066_chunk3 :
    (∑ i∈Finset.Ico 6 8,shortPairRow 374 1066 4268 2084 174 i)=67668881003 := by
  decide +kernel

private theorem charge1066_prefix3 :
    (∑ i∈Finset.Ico 0 8,shortPairRow 374 1066 4268 2084 174 i)=374018868036 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1066 4268 2084 174) (by decide : 0 ≤ 6)
      (by decide : 6 ≤ 8),charge1066_prefix2,charge1066_chunk3]

private theorem charge1066_chunk4 :
    (∑ i∈Finset.Ico 8 10,shortPairRow 374 1066 4268 2084 174 i)=47947974340 := by
  decide +kernel

private theorem charge1066_prefix4 :
    (∑ i∈Finset.Ico 0 10,shortPairRow 374 1066 4268 2084 174 i)=421966842376 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1066 4268 2084 174) (by decide : 0 ≤ 8)
      (by decide : 8 ≤ 10),charge1066_prefix3,charge1066_chunk4]

private theorem charge1066_chunk5 :
    (∑ i∈Finset.Ico 10 12,shortPairRow 374 1066 4268 2084 174 i)=32146190543 := by
  decide +kernel

private theorem charge1066_prefix5 :
    (∑ i∈Finset.Ico 0 12,shortPairRow 374 1066 4268 2084 174 i)=454113032919 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1066 4268 2084 174) (by decide : 0 ≤ 10)
      (by decide : 10 ≤ 12),charge1066_prefix4,charge1066_chunk5]

private theorem charge1066_chunk6 :
    (∑ i∈Finset.Ico 12 14,shortPairRow 374 1066 4268 2084 174 i)=19851450271 := by
  decide +kernel

private theorem charge1066_prefix6 :
    (∑ i∈Finset.Ico 0 14,shortPairRow 374 1066 4268 2084 174 i)=473964483190 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1066 4268 2084 174) (by decide : 0 ≤ 12)
      (by decide : 12 ≤ 14),charge1066_prefix5,charge1066_chunk6]

private theorem charge1066_chunk7 :
    (∑ i∈Finset.Ico 14 16,shortPairRow 374 1066 4268 2084 174 i)=10731995578 := by
  decide +kernel

private theorem charge1066_prefix7 :
    (∑ i∈Finset.Ico 0 16,shortPairRow 374 1066 4268 2084 174 i)=484696478768 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1066 4268 2084 174) (by decide : 0 ≤ 14)
      (by decide : 14 ≤ 16),charge1066_prefix6,charge1066_chunk7]

private theorem charge1066_chunk8 :
    (∑ i∈Finset.Ico 16 18,shortPairRow 374 1066 4268 2084 174 i)=4525327797 := by
  decide +kernel

private theorem charge1066_prefix8 :
    (∑ i∈Finset.Ico 0 18,shortPairRow 374 1066 4268 2084 174 i)=489221806565 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1066 4268 2084 174) (by decide : 0 ≤ 16)
      (by decide : 16 ≤ 18),charge1066_prefix7,charge1066_chunk8]

private theorem charge1066_chunk9 :
    (∑ i∈Finset.Ico 18 20,shortPairRow 374 1066 4268 2084 174 i)=1029393310 := by
  decide +kernel

private theorem charge1066_prefix9 :
    (∑ i∈Finset.Ico 0 20,shortPairRow 374 1066 4268 2084 174 i)=490251199875 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1066 4268 2084 174) (by decide : 0 ≤ 18)
      (by decide : 18 ≤ 20),charge1066_prefix8,charge1066_chunk9]

private theorem charge1066_chunk10 :
    (∑ i∈Finset.Ico 20 22,shortPairRow 374 1066 4268 2084 174 i)=9404130 := by
  decide +kernel

private theorem charge1066_prefix10 :
    (∑ i∈Finset.Ico 0 22,shortPairRow 374 1066 4268 2084 174 i)=490260604005 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1066 4268 2084 174) (by decide : 0 ≤ 20)
      (by decide : 20 ≤ 22),charge1066_prefix9,charge1066_chunk10]

private theorem charge1066 :
    490260604005 ≤ ∑ i∈range 22,shortPairRow 374 1066 4268 2084 174 i := by
  rw [←Nat.Ico_zero_eq_range]
  exact charge1066_prefix10.ge

private theorem refund1066 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^4264≤((n+1)^2-1)^4) (enough : 4268≤J) :
    (490260604005:ℝ)*2084*halfTableVolume n 374 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 2084 m := by
  apply shortPair_refund_read (h:=1066) (J₀:=4268) (rows:=22) (cols:=174) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge1066
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

theorem scaled1059_endpoint :
    (((roughAt 1059*initialWord (4*1060) 2084/scale:ℕ):ℤ) -
      ((8769829089369+71755479936+markAt 1059:ℕ):ℤ)-((1:ℕ):ℤ)+((456340679731:ℕ):ℤ)) =
       15187952007 := by decide +kernel

theorem scaled1060_endpoint :
    (((roughAt 1060*initialWord (4*1061) 2084/scale:ℕ):ℤ) -
      ((8769829089369+55331039063+markAt 1060:ℕ):ℤ)-((1:ℕ):ℤ)+((456340679731:ℕ):ℤ)) =
       16461211004 := by decide +kernel

theorem scaled1061_endpoint :
    (((roughAt 1061*initialWord (4*1062) 2084/scale:ℕ):ℤ) -
      ((8769829089369+42666063806+markAt 1061:ℕ):ℤ)-((1:ℕ):ℤ)+((456340679731:ℕ):ℤ)) =
       13903763197 := by decide +kernel

theorem scaled1062_endpoint :
    (((roughAt 1062*initialWord (4*1063) 2084/scale:ℕ):ℤ) -
      ((8769829089369+32900032833+markAt 1062:ℕ):ℤ)-((1:ℕ):ℤ)+((456340679731:ℕ):ℤ)) =
       8381972920 := by decide +kernel

theorem scaled1063_endpoint :
    (((roughAt 1063*initialWord (4*1065) 2084/scale:ℕ):ℤ) -
      ((8769829089369+25369393489+markAt 1063:ℕ):ℤ)-((1:ℕ):ℤ)+((477406968894:ℕ):ℤ)) =
       4751397861 := by decide +kernel

theorem scaled1065_endpoint :
    (((roughAt 1065*initialWord (4*1066) 2084/scale:ℕ):ℤ) -
      ((8769829089369+15084731785+markAt 1065:ℕ):ℤ)-((1:ℕ):ℤ)+((477406968894:ℕ):ℤ)) =
       1051906618 := by decide +kernel

theorem scaled1066_endpoint :
    (((roughAt 1066*initialWord (4*1067) 2084/scale:ℕ):ℤ) -
      ((8769829089369+11631918422+markAt 1066:ℕ):ℤ)-((1:ℕ):ℤ)+((490260604005:ℕ):ℤ)) =
       1849445128 := by decide +kernel

private theorem verified_scaled_cell {n h first past S F : ℕ} (anchorUsed : 1058≤first)
    (loHeight : first≤h) (to_ : h<past) (pastValid : past≤1067)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (paid : productWord (heightWord (first-1058)) 93055344116+407 ≤ S)
    (pairs : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*2084*halfTableVolume n 374 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (4*(h+1):ℕ) 2084 m)
    (positive : (0:ℤ)<((roughAt first*initialWord (4*past) 2084/scale:ℕ):ℤ) -
      ((8769829089369+S+markAt first:ℕ):ℤ)-((1:ℕ):ℤ)+(F:ℤ)) : HoldsAt n := by
  have square := square_debit_le_at_left (show 4*1058≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*1058) 374 scale≤1)
  refine verified_height_of_books (anchorUsed.trans loHeight) (to_.trans_le pastValid) lo hi
    (rough_bound loHeight (to_.trans_le pastValid)) (mark_bound anchorUsed loHeight (to_.trans_le pastValid))
    (runSpatialAt first) ((runSpatialAt_total first).trans paid) ?_ pairs
    (integer_margin_of_right to_ le_rfl le_rfl square positive)
  intro A i hn side inside lower
  exact runSpatialAt_sound hn side anchorUsed
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 loHeight)).trans lower) inside

theorem verified_after1059_height {n h : ℕ} (first : 1059≤h) (past : h<1067)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases before1060 : h<1060
  · refine verified_scaled_cell (first:=1059) (past:=1060) (S:=71755479936) (F:=456340679731)
      (by decide) first before1060 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1059_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4232≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1061 : h<1061
  · refine verified_scaled_cell (first:=1060) (past:=1061) (S:=55331039063) (F:=456340679731)
      (by decide) (le_of_not_gt before1060) before1061 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1060_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4232≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1062 : h<1062
  · refine verified_scaled_cell (first:=1061) (past:=1062) (S:=42666063806) (F:=456340679731)
      (by decide) (le_of_not_gt before1061) before1062 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1061_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4232≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1063 : h<1063
  · refine verified_scaled_cell (first:=1062) (past:=1063) (S:=32900032833) (F:=456340679731)
      (by decide) (le_of_not_gt before1062) before1063 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1062_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4232≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1065 : h<1065
  · refine verified_scaled_cell (first:=1063) (past:=1065) (S:=25369393489) (F:=477406968894)
      (by decide) (le_of_not_gt before1063) before1065 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1063_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4252≤4*h by omega)).trans raw
    exact refund1063 large left rawAt (by omega)
  by_cases before1066 : h<1066
  · refine verified_scaled_cell (first:=1065) (past:=1066) (S:=15084731785) (F:=477406968894)
      (by decide) (le_of_not_gt before1065) before1066 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1065_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4252≤4*h by omega)).trans raw
    exact refund1063 large left rawAt (by omega)
  refine verified_scaled_cell (first:=1066) (past:=1067) (S:=11631918422) (F:=490260604005)
      (by decide) (le_of_not_gt before1066) past (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1066_endpoint]; decide)
  intro A large left raw
  have rawAt := (Nat.pow_le_pow_right (by decide) (show 4264≤4*h by omega)).trans raw
  exact refund1066 large left rawAt (by omega)

theorem verified_through1067 {n : ℕ} (lo : 2^1058≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^1067) : HoldsAt n := by
  by_cases earlier : (n+1)^2-1<2^1059
  · exact verified lo earlier
  exact of_binary_height_cells (fun _ => verified_after1059_height) (le_of_not_gt earlier) hi

#print axioms runSpatialAt_sound
#print axioms scaled1059_endpoint
#print axioms scaled1060_endpoint
#print axioms scaled1061_endpoint
#print axioms scaled1062_endpoint
#print axioms scaled1063_endpoint
#print axioms scaled1065_endpoint
#print axioms scaled1066_endpoint
#print axioms verified_through1067

end OppermannP2.D9Terminal.H1058Wide
