import OppermannP2.Analytic.D9CoarseVerified987Wide
import OppermannP2.Analytic.D9RunReceiptsHeight
import OppermannP2.Analytic.D9TerminalPairsBank374Deep

/-! Retime the checked 987 run ledger and reuse the same aligned pair bank. -/

namespace OppermannP2.D9Terminal.H987Wide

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

theorem verified_height_of_books {n h B T S F : ℕ} (first : 987≤h) (last : h<1001)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (rough_bound : B ≤ scale-expandQuarter physical false (offset h))
    (top_bound : (∑ i∈Ico 466 487,markedBitWords (expandQuarter physical) (offset h) 374 1948 i) ≤ T)
    (space : ℕ→ℕ) (space_total : (∑ i∈Ico 93 466,space i) ≤ S)
    (space_sound : ∀ A i, 1999≤n → (A=n^2 ∨ A=n*(n+1)) → i∈Ico 93 466 →
      (2:ℕ)^(4*h) ≤ (n^2+2*n)^4 →
      |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 1948)| ≤
        value (space i)*halfTableVolume n 374)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1948*halfTableVolume n 374 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (4*(h+1):ℕ) 1948 m)
    (margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 1948/scale:ℕ):ℤ) -
      ((8515709566079+S+T:ℕ):ℤ) - dyadicSquareDebit (4*h) 374 scale+F) :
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
    (J:=4*(h+1)) (z:=374) (Y:=1948) («width»:=28913) (offset:=offset h) (split:=466)
    (F:=F) (B:=B) (H:=8515709566079) (S:=S) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic space
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    rough_bound harmonic_exact.le space_total top_bound margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (374/4) ((1948-1)/4) := by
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

noncomputable def runSpatialAt (H i : ℕ) : ℕ := productWord (heightWord (H-987)) (runSpatial i)

theorem runSpatialAt_sound {n A i H : ℕ} (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 987≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 93 466) :
    |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 1948)| ≤
      value (runSpatialAt H i)*halfTableVolume n 374 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_height Registry987Wide.checked Registry987Wide.lookup physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))

theorem runSpatialAt_total (H : ℕ) :
    (∑ i∈Ico 93 466,runSpatialAt H i)≤productWord (heightWord (H-987)) 172770572433+373 :=
  sum_height_words_le (Ico 93 466) runSpatial runSpatial_total.le

private def lowerTail : ℕ := packedLowerTail% physical,5220
private def upperTail : ℕ := packedUpperTail% physical,7085
private def roughAt (h : ℕ) : ℕ := roughRead lowerTail 5220 h
private def markAt (h : ℕ) : ℕ := topRead upperTail 7085 h 1948 466

private theorem rough_bound {first h : ℕ} (higher : first≤h) (past : h<1001) :
    roughAt first ≤ scale-expandQuarter physical false (offset h) := by
  have at_first := rough_eq (words:=physical) (tail:=lowerTail) (start:=5220) (h:=first)
    (by rfl) (by unfold offset; omega)
  apply at_first.ge.trans
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone higher) (by unfold offset; omega)) _

private theorem mark_bound {first h : ℕ} (known : 987 ≤ first) (higher : first ≤ h) (past : h < 1001) :
    (∑ i∈Ico 466 487,markedBitWords (expandQuarter physical) (offset h) 374 1948 i) ≤ markAt first := by
  have concrete := top_le (words:=physical) (tail:=upperTail) (start:=7085) (h:=h) (z:=374) (Y:=1948) (split:=466)
    (by rfl) (by unfold offset; omega) (by decide)
  exact concrete.trans (topRead_le_at_left (words:=physical) (tail:=upperTail) (start:=7085)
    (first:=first) (h:=h) (Y:=1948) (split:=466) ordered_table (by rfl) higher
    (by unfold offset; omega) (by unfold offset; omega))

private theorem charge996_chunk0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 996 3988 1948 157 i)=68887498578 := by
  decide +kernel

private theorem charge996_prefix0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 996 3988 1948 157 i)=68887498578 :=
  charge996_chunk0

private theorem charge996_chunk1 :
    (∑ i∈Finset.Ico 2 4,shortPairRow 374 996 3988 1948 157 i)=84588375668 := by
  decide +kernel

private theorem charge996_prefix1 :
    (∑ i∈Finset.Ico 0 4,shortPairRow 374 996 3988 1948 157 i)=153475874246 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 996 3988 1948 157) (by decide : 0 ≤ 2)
      (by decide : 2 ≤ 4),charge996_prefix0,charge996_chunk1]

private theorem charge996_chunk2 :
    (∑ i∈Finset.Ico 4 6,shortPairRow 374 996 3988 1948 157 i)=59199569798 := by
  decide +kernel

private theorem charge996_prefix2 :
    (∑ i∈Finset.Ico 0 6,shortPairRow 374 996 3988 1948 157 i)=212675444044 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 996 3988 1948 157) (by decide : 0 ≤ 4)
      (by decide : 4 ≤ 6),charge996_prefix1,charge996_chunk2]

private theorem charge996_chunk3 :
    (∑ i∈Finset.Ico 6 8,shortPairRow 374 996 3988 1948 157 i)=39068427859 := by
  decide +kernel

private theorem charge996_prefix3 :
    (∑ i∈Finset.Ico 0 8,shortPairRow 374 996 3988 1948 157 i)=251743871903 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 996 3988 1948 157) (by decide : 0 ≤ 6)
      (by decide : 6 ≤ 8),charge996_prefix2,charge996_chunk3]

private theorem charge996_chunk4 :
    (∑ i∈Finset.Ico 8 10,shortPairRow 374 996 3988 1948 157 i)=23595969817 := by
  decide +kernel

private theorem charge996_prefix4 :
    (∑ i∈Finset.Ico 0 10,shortPairRow 374 996 3988 1948 157 i)=275339841720 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 996 3988 1948 157) (by decide : 0 ≤ 8)
      (by decide : 8 ≤ 10),charge996_prefix3,charge996_chunk4]

private theorem charge996_chunk5 :
    (∑ i∈Finset.Ico 10 12,shortPairRow 374 996 3988 1948 157 i)=12306090361 := by
  decide +kernel

private theorem charge996_prefix5 :
    (∑ i∈Finset.Ico 0 12,shortPairRow 374 996 3988 1948 157 i)=287645932081 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 996 3988 1948 157) (by decide : 0 ≤ 10)
      (by decide : 10 ≤ 12),charge996_prefix4,charge996_chunk5]

private theorem charge996_chunk6 :
    (∑ i∈Finset.Ico 12 14,shortPairRow 374 996 3988 1948 157 i)=4827245138 := by
  decide +kernel

private theorem charge996_prefix6 :
    (∑ i∈Finset.Ico 0 14,shortPairRow 374 996 3988 1948 157 i)=292473177219 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 996 3988 1948 157) (by decide : 0 ≤ 12)
      (by decide : 12 ≤ 14),charge996_prefix5,charge996_chunk6]

private theorem charge996_chunk7 :
    (∑ i∈Finset.Ico 14 16,shortPairRow 374 996 3988 1948 157 i)=879213432 := by
  decide +kernel

private theorem charge996_prefix7 :
    (∑ i∈Finset.Ico 0 16,shortPairRow 374 996 3988 1948 157 i)=293352390651 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 996 3988 1948 157) (by decide : 0 ≤ 14)
      (by decide : 14 ≤ 16),charge996_prefix6,charge996_chunk7]

private theorem charge996_chunk8 :
    (∑ i∈Finset.Ico 16 18,shortPairRow 374 996 3988 1948 157 i)=0 := by
  decide +kernel

private theorem charge996_prefix8 :
    (∑ i∈Finset.Ico 0 18,shortPairRow 374 996 3988 1948 157 i)=293352390651 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 996 3988 1948 157) (by decide : 0 ≤ 16)
      (by decide : 16 ≤ 18),charge996_prefix7,charge996_chunk8]

private theorem charge996_chunk9 :
    (∑ i∈Finset.Ico 18 20,shortPairRow 374 996 3988 1948 157 i)=0 := by
  decide +kernel

private theorem charge996_prefix9 :
    (∑ i∈Finset.Ico 0 20,shortPairRow 374 996 3988 1948 157 i)=293352390651 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 996 3988 1948 157) (by decide : 0 ≤ 18)
      (by decide : 18 ≤ 20),charge996_prefix8,charge996_chunk9]

private theorem charge996_chunk10 :
    (∑ i∈Finset.Ico 20 22,shortPairRow 374 996 3988 1948 157 i)=0 := by
  decide +kernel

private theorem charge996_prefix10 :
    (∑ i∈Finset.Ico 0 22,shortPairRow 374 996 3988 1948 157 i)=293352390651 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 996 3988 1948 157) (by decide : 0 ≤ 20)
      (by decide : 20 ≤ 22),charge996_prefix9,charge996_chunk10]

private theorem charge996 :
    293352390651 ≤ ∑ i∈range 22,shortPairRow 374 996 3988 1948 157 i := by
  rw [←Nat.Ico_zero_eq_range]
  exact charge996_prefix10.ge

private theorem refund996 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^3984≤((n+1)^2-1)^4) (enough : 3988≤J) :
    (293352390651:ℝ)*1948*halfTableVolume n 374 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 1948 m := by
  apply shortPair_refund_read (h:=996) (J₀:=3988) (rows:=22) (cols:=157) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge996
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

private theorem charge1000_chunk0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1000 4004 1948 158 i)=71100065320 := by
  decide +kernel

private theorem charge1000_prefix0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1000 4004 1948 158 i)=71100065320 :=
  charge1000_chunk0

private theorem charge1000_chunk1 :
    (∑ i∈Finset.Ico 2 4,shortPairRow 374 1000 4004 1948 158 i)=87648496077 := by
  decide +kernel

private theorem charge1000_prefix1 :
    (∑ i∈Finset.Ico 0 4,shortPairRow 374 1000 4004 1948 158 i)=158748561397 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1000 4004 1948 158) (by decide : 0 ≤ 2)
      (by decide : 2 ≤ 4),charge1000_prefix0,charge1000_chunk1]

private theorem charge1000_chunk2 :
    (∑ i∈Finset.Ico 4 6,shortPairRow 374 1000 4004 1948 158 i)=61724633882 := by
  decide +kernel

private theorem charge1000_prefix2 :
    (∑ i∈Finset.Ico 0 6,shortPairRow 374 1000 4004 1948 158 i)=220473195279 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1000 4004 1948 158) (by decide : 0 ≤ 4)
      (by decide : 4 ≤ 6),charge1000_prefix1,charge1000_chunk2]

private theorem charge1000_chunk3 :
    (∑ i∈Finset.Ico 6 8,shortPairRow 374 1000 4004 1948 158 i)=41098428440 := by
  decide +kernel

private theorem charge1000_prefix3 :
    (∑ i∈Finset.Ico 0 8,shortPairRow 374 1000 4004 1948 158 i)=261571623719 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1000 4004 1948 158) (by decide : 0 ≤ 6)
      (by decide : 6 ≤ 8),charge1000_prefix2,charge1000_chunk3]

private theorem charge1000_chunk4 :
    (∑ i∈Finset.Ico 8 10,shortPairRow 374 1000 4004 1948 158 i)=25163143854 := by
  decide +kernel

private theorem charge1000_prefix4 :
    (∑ i∈Finset.Ico 0 10,shortPairRow 374 1000 4004 1948 158 i)=286734767573 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1000 4004 1948 158) (by decide : 0 ≤ 8)
      (by decide : 8 ≤ 10),charge1000_prefix3,charge1000_chunk4]

private theorem charge1000_chunk5 :
    (∑ i∈Finset.Ico 10 12,shortPairRow 374 1000 4004 1948 158 i)=13435542201 := by
  decide +kernel

private theorem charge1000_prefix5 :
    (∑ i∈Finset.Ico 0 12,shortPairRow 374 1000 4004 1948 158 i)=300170309774 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1000 4004 1948 158) (by decide : 0 ≤ 10)
      (by decide : 10 ≤ 12),charge1000_prefix4,charge1000_chunk5]

private theorem charge1000_chunk6 :
    (∑ i∈Finset.Ico 12 14,shortPairRow 374 1000 4004 1948 158 i)=5537283963 := by
  decide +kernel

private theorem charge1000_prefix6 :
    (∑ i∈Finset.Ico 0 14,shortPairRow 374 1000 4004 1948 158 i)=305707593737 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1000 4004 1948 158) (by decide : 0 ≤ 12)
      (by decide : 12 ≤ 14),charge1000_prefix5,charge1000_chunk6]

private theorem charge1000_chunk7 :
    (∑ i∈Finset.Ico 14 16,shortPairRow 374 1000 4004 1948 158 i)=1181367278 := by
  decide +kernel

private theorem charge1000_prefix7 :
    (∑ i∈Finset.Ico 0 16,shortPairRow 374 1000 4004 1948 158 i)=306888961015 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1000 4004 1948 158) (by decide : 0 ≤ 14)
      (by decide : 14 ≤ 16),charge1000_prefix6,charge1000_chunk7]

private theorem charge1000_chunk8 :
    (∑ i∈Finset.Ico 16 18,shortPairRow 374 1000 4004 1948 158 i)=6182674 := by
  decide +kernel

private theorem charge1000_prefix8 :
    (∑ i∈Finset.Ico 0 18,shortPairRow 374 1000 4004 1948 158 i)=306895143689 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1000 4004 1948 158) (by decide : 0 ≤ 16)
      (by decide : 16 ≤ 18),charge1000_prefix7,charge1000_chunk8]

private theorem charge1000_chunk9 :
    (∑ i∈Finset.Ico 18 20,shortPairRow 374 1000 4004 1948 158 i)=0 := by
  decide +kernel

private theorem charge1000_prefix9 :
    (∑ i∈Finset.Ico 0 20,shortPairRow 374 1000 4004 1948 158 i)=306895143689 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1000 4004 1948 158) (by decide : 0 ≤ 18)
      (by decide : 18 ≤ 20),charge1000_prefix8,charge1000_chunk9]

private theorem charge1000_chunk10 :
    (∑ i∈Finset.Ico 20 22,shortPairRow 374 1000 4004 1948 158 i)=0 := by
  decide +kernel

private theorem charge1000_prefix10 :
    (∑ i∈Finset.Ico 0 22,shortPairRow 374 1000 4004 1948 158 i)=306895143689 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1000 4004 1948 158) (by decide : 0 ≤ 20)
      (by decide : 20 ≤ 22),charge1000_prefix9,charge1000_chunk10]

private theorem charge1000 :
    306895143689 ≤ ∑ i∈range 22,shortPairRow 374 1000 4004 1948 158 i := by
  rw [←Nat.Ico_zero_eq_range]
  exact charge1000_prefix10.ge

private theorem refund1000 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^4000≤((n+1)^2-1)^4) (enough : 4004≤J) :
    (306895143689:ℝ)*1948*halfTableVolume n 374 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 1948 m := by
  apply shortPair_refund_read (h:=1000) (J₀:=4004) (rows:=22) (cols:=158) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge1000
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

theorem scaled988_endpoint :
    (((roughAt 988*initialWord (4*990) 1948/scale:ℕ):ℤ) -
      ((8515709566079+133224323933+markAt 988:ℕ):ℤ)-((1:ℕ):ℤ)+((264189872808:ℕ):ℤ)) =
       7085176511 := by decide +kernel

theorem scaled990_endpoint :
    (((roughAt 990*initialWord (4*993) 1948/scale:ℕ):ℤ) -
      ((8515709566079+79215657107+markAt 990:ℕ):ℤ)-((1:ℕ):ℤ)+((264189872808:ℕ):ℤ)) =
       11466053582 := by decide +kernel

theorem scaled993_endpoint :
    (((roughAt 993*initialWord (4*996) 1948/scale:ℕ):ℤ) -
      ((8515709566079+36320539129+markAt 993:ℕ):ℤ)-((1:ℕ):ℤ)+((264189872808:ℕ):ℤ)) =
       6305931712 := by decide +kernel

theorem scaled996_endpoint :
    (((roughAt 996*initialWord (4*999) 1948/scale:ℕ):ℤ) -
      ((8515709566079+16653040818+markAt 996:ℕ):ℤ)-((1:ℕ):ℤ)+((293352390651:ℕ):ℤ)) =
       6394058227 := by decide +kernel

theorem scaled999_endpoint :
    (((roughAt 999*initialWord (4*1000) 1948/scale:ℕ):ℤ) -
      ((8515709566079+7635453083+markAt 999:ℕ):ℤ)-((1:ℕ):ℤ)+((293352390651:ℕ):ℤ)) =
       2210468106 := by decide +kernel

theorem scaled1000_endpoint :
    (((roughAt 1000*initialWord (4*1001) 1948/scale:ℕ):ℤ) -
      ((8515709566079+5887739286+markAt 1000:ℕ):ℤ)-((1:ℕ):ℤ)+((306895143689:ℕ):ℤ)) =
       957945752 := by decide +kernel

private theorem verified_scaled_cell {n h first past S F : ℕ} (anchorUsed : 987≤first)
    (loHeight : first≤h) (to_ : h<past) (pastValid : past≤1001)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (paid : productWord (heightWord (first-987)) 172770572433+373 ≤ S)
    (pairs : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1948*halfTableVolume n 374 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (4*(h+1):ℕ) 1948 m)
    (positive : (0:ℤ)<((roughAt first*initialWord (4*past) 1948/scale:ℕ):ℤ) -
      ((8515709566079+S+markAt first:ℕ):ℤ)-((1:ℕ):ℤ)+(F:ℤ)) : HoldsAt n := by
  have square := square_debit_le_at_left (show 4*987≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*987) 374 scale≤1)
  refine verified_height_of_books (anchorUsed.trans loHeight) (to_.trans_le pastValid) lo hi
    (rough_bound loHeight (to_.trans_le pastValid)) (mark_bound anchorUsed loHeight (to_.trans_le pastValid))
    (runSpatialAt first) ((runSpatialAt_total first).trans paid) ?_ pairs
    (integer_margin_of_right to_ le_rfl le_rfl square positive)
  intro A i hn side inside lower
  exact runSpatialAt_sound hn side anchorUsed
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 loHeight)).trans lower) inside

theorem verified_after988_height {n h : ℕ} (first : 988≤h) (past : h<1001)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases before990 : h<990
  · refine verified_scaled_cell (first:=988) (past:=990) (S:=133224323933) (F:=264189872808)
      (by decide) first before990 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled988_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3948≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before993 : h<993
  · refine verified_scaled_cell (first:=990) (past:=993) (S:=79215657107) (F:=264189872808)
      (by decide) (le_of_not_gt before990) before993 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled990_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3948≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before996 : h<996
  · refine verified_scaled_cell (first:=993) (past:=996) (S:=36320539129) (F:=264189872808)
      (by decide) (le_of_not_gt before993) before996 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled993_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3948≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before999 : h<999
  · refine verified_scaled_cell (first:=996) (past:=999) (S:=16653040818) (F:=293352390651)
      (by decide) (le_of_not_gt before996) before999 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled996_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3984≤4*h by omega)).trans raw
    exact refund996 large left rawAt (by omega)
  by_cases before1000 : h<1000
  · refine verified_scaled_cell (first:=999) (past:=1000) (S:=7635453083) (F:=293352390651)
      (by decide) (le_of_not_gt before999) before1000 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled999_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 3984≤4*h by omega)).trans raw
    exact refund996 large left rawAt (by omega)
  refine verified_scaled_cell (first:=1000) (past:=1001) (S:=5887739286) (F:=306895143689)
      (by decide) (le_of_not_gt before1000) past (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1000_endpoint]; decide)
  intro A large left raw
  have rawAt := (Nat.pow_le_pow_right (by decide) (show 4000≤4*h by omega)).trans raw
  exact refund1000 large left rawAt (by omega)

theorem verified_through1001 {n : ℕ} (lo : 2^987≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^1001) : HoldsAt n := by
  by_cases earlier : (n+1)^2-1<2^988
  · exact verified lo earlier
  exact of_binary_height_cells (fun _ => verified_after988_height) (le_of_not_gt earlier) hi

#print axioms runSpatialAt_sound
#print axioms scaled988_endpoint
#print axioms scaled990_endpoint
#print axioms scaled993_endpoint
#print axioms scaled996_endpoint
#print axioms scaled999_endpoint
#print axioms scaled1000_endpoint
#print axioms verified_through1001

end OppermannP2.D9Terminal.H987Wide
