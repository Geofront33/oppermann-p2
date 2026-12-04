import OppermannP2.Analytic.D9CoarseVerified1001Wide
import OppermannP2.Analytic.D9RunReceiptsHeight
import OppermannP2.Analytic.D9TerminalPairsBank374Deep

/-! Retime the checked 1001 run ledger and reuse the same aligned pair bank. -/

namespace OppermannP2.D9Terminal.H1001Wide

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

theorem verified_height_of_books {n h B T S F : ℕ} (first : 1001≤h) (last : h<1014)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (rough_bound : B ≤ scale-expandQuarter physical false (offset h))
    (top_bound : (∑ i∈Ico 473 494,markedBitWords (expandQuarter physical) (offset h) 374 1976 i) ≤ T)
    (space : ℕ→ℕ) (space_total : (∑ i∈Ico 93 473,space i) ≤ S)
    (space_sound : ∀ A i, 1999≤n → (A=n^2 ∨ A=n*(n+1)) → i∈Ico 93 473 →
      (2:ℕ)^(4*h) ≤ (n^2+2*n)^4 →
      |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 1976)| ≤
        value (space i)*halfTableVolume n 374)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1976*halfTableVolume n 374 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (4*(h+1):ℕ) 1976 m)
    (margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 1976/scale:ℕ):ℤ) -
      ((8569978375812+S+T:ℕ):ℤ) - dyadicSquareDebit (4*h) 374 scale+F) :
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
    (J:=4*(h+1)) (z:=374) (Y:=1976) («width»:=28913) (offset:=offset h) (split:=473)
    (F:=F) (B:=B) (H:=8569978375812) (S:=S) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic space
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    rough_bound harmonic_exact.le space_total top_bound margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (374/4) ((1976-1)/4) := by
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

noncomputable def runSpatialAt (H i : ℕ) : ℕ := productWord (heightWord (H-1001)) (runSpatial i)

theorem runSpatialAt_sound {n A i H : ℕ} (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 1001≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 93 473) :
    |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 1976)| ≤
      value (runSpatialAt H i)*halfTableVolume n 374 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_height Registry1001Wide.checked Registry1001Wide.lookup physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))

theorem runSpatialAt_total (H : ℕ) :
    (∑ i∈Ico 93 473,runSpatialAt H i)≤productWord (heightWord (H-1001)) 155777674172+380 :=
  sum_height_words_le (Ico 93 473) runSpatial runSpatial_total.le

private def lowerTail : ℕ := packedLowerTail% physical,5194
private def upperTail : ℕ := packedUpperTail% physical,7087
private def roughAt (h : ℕ) : ℕ := roughRead lowerTail 5194 h
private def markAt (h : ℕ) : ℕ := topRead upperTail 7087 h 1976 473

private theorem rough_bound {first h : ℕ} (higher : first≤h) (past : h<1014) :
    roughAt first ≤ scale-expandQuarter physical false (offset h) := by
  have at_first := rough_eq (words:=physical) (tail:=lowerTail) (start:=5194) (h:=first)
    (by rfl) (by unfold offset; omega)
  apply at_first.ge.trans
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone higher) (by unfold offset; omega)) _

private theorem mark_bound {first h : ℕ} (known : 1001 ≤ first) (higher : first ≤ h) (past : h < 1014) :
    (∑ i∈Ico 473 494,markedBitWords (expandQuarter physical) (offset h) 374 1976 i) ≤ markAt first := by
  have concrete := top_le (words:=physical) (tail:=upperTail) (start:=7087) (h:=h) (z:=374) (Y:=1976) (split:=473)
    (by rfl) (by unfold offset; omega) (by decide)
  exact concrete.trans (topRead_le_at_left (words:=physical) (tail:=upperTail) (start:=7087)
    (first:=first) (h:=h) (Y:=1976) (split:=473) ordered_table (by rfl) higher
    (by unfold offset; omega) (by unfold offset; omega))

private theorem charge1009_chunk0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1009 4040 1976 160 i)=73280162301 := by
  decide +kernel

private theorem charge1009_prefix0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1009 4040 1976 160 i)=73280162301 :=
  charge1009_chunk0

private theorem charge1009_chunk1 :
    (∑ i∈Finset.Ico 2 4,shortPairRow 374 1009 4040 1976 160 i)=91075617525 := by
  decide +kernel

private theorem charge1009_prefix1 :
    (∑ i∈Finset.Ico 0 4,shortPairRow 374 1009 4040 1976 160 i)=164355779826 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1009 4040 1976 160) (by decide : 0 ≤ 2)
      (by decide : 2 ≤ 4),charge1009_prefix0,charge1009_chunk1]

private theorem charge1009_chunk2 :
    (∑ i∈Finset.Ico 4 6,shortPairRow 374 1009 4040 1976 160 i)=64970733175 := by
  decide +kernel

private theorem charge1009_prefix2 :
    (∑ i∈Finset.Ico 0 6,shortPairRow 374 1009 4040 1976 160 i)=229326513001 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1009 4040 1976 160) (by decide : 0 ≤ 4)
      (by decide : 4 ≤ 6),charge1009_prefix1,charge1009_chunk2]

private theorem charge1009_chunk3 :
    (∑ i∈Finset.Ico 6 8,shortPairRow 374 1009 4040 1976 160 i)=44057383207 := by
  decide +kernel

private theorem charge1009_prefix3 :
    (∑ i∈Finset.Ico 0 8,shortPairRow 374 1009 4040 1976 160 i)=273383896208 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1009 4040 1976 160) (by decide : 0 ≤ 6)
      (by decide : 6 ≤ 8),charge1009_prefix2,charge1009_chunk3]

private theorem charge1009_chunk4 :
    (∑ i∈Finset.Ico 8 10,shortPairRow 374 1009 4040 1976 160 i)=27732394424 := by
  decide +kernel

private theorem charge1009_prefix4 :
    (∑ i∈Finset.Ico 0 10,shortPairRow 374 1009 4040 1976 160 i)=301116290632 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1009 4040 1976 160) (by decide : 0 ≤ 8)
      (by decide : 8 ≤ 10),charge1009_prefix3,charge1009_chunk4]

private theorem charge1009_chunk5 :
    (∑ i∈Finset.Ico 10 12,shortPairRow 374 1009 4040 1976 160 i)=15513109949 := by
  decide +kernel

private theorem charge1009_prefix5 :
    (∑ i∈Finset.Ico 0 12,shortPairRow 374 1009 4040 1976 160 i)=316629400581 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1009 4040 1976 160) (by decide : 0 ≤ 10)
      (by decide : 10 ≤ 12),charge1009_prefix4,charge1009_chunk5]

private theorem charge1009_chunk6 :
    (∑ i∈Finset.Ico 12 14,shortPairRow 374 1009 4040 1976 160 i)=7018796291 := by
  decide +kernel

private theorem charge1009_prefix6 :
    (∑ i∈Finset.Ico 0 14,shortPairRow 374 1009 4040 1976 160 i)=323648196872 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1009 4040 1976 160) (by decide : 0 ≤ 12)
      (by decide : 12 ≤ 14),charge1009_prefix5,charge1009_chunk6]

private theorem charge1009_chunk7 :
    (∑ i∈Finset.Ico 14 16,shortPairRow 374 1009 4040 1976 160 i)=1956846213 := by
  decide +kernel

private theorem charge1009_prefix7 :
    (∑ i∈Finset.Ico 0 16,shortPairRow 374 1009 4040 1976 160 i)=325605043085 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1009 4040 1976 160) (by decide : 0 ≤ 14)
      (by decide : 14 ≤ 16),charge1009_prefix6,charge1009_chunk7]

private theorem charge1009_chunk8 :
    (∑ i∈Finset.Ico 16 18,shortPairRow 374 1009 4040 1976 160 i)=92359337 := by
  decide +kernel

private theorem charge1009_prefix8 :
    (∑ i∈Finset.Ico 0 18,shortPairRow 374 1009 4040 1976 160 i)=325697402422 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1009 4040 1976 160) (by decide : 0 ≤ 16)
      (by decide : 16 ≤ 18),charge1009_prefix7,charge1009_chunk8]

private theorem charge1009_chunk9 :
    (∑ i∈Finset.Ico 18 20,shortPairRow 374 1009 4040 1976 160 i)=0 := by
  decide +kernel

private theorem charge1009_prefix9 :
    (∑ i∈Finset.Ico 0 20,shortPairRow 374 1009 4040 1976 160 i)=325697402422 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1009 4040 1976 160) (by decide : 0 ≤ 18)
      (by decide : 18 ≤ 20),charge1009_prefix8,charge1009_chunk9]

private theorem charge1009_chunk10 :
    (∑ i∈Finset.Ico 20 22,shortPairRow 374 1009 4040 1976 160 i)=0 := by
  decide +kernel

private theorem charge1009_prefix10 :
    (∑ i∈Finset.Ico 0 22,shortPairRow 374 1009 4040 1976 160 i)=325697402422 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1009 4040 1976 160) (by decide : 0 ≤ 20)
      (by decide : 20 ≤ 22),charge1009_prefix9,charge1009_chunk10]

private theorem charge1009 :
    325697402422 ≤ ∑ i∈range 22,shortPairRow 374 1009 4040 1976 160 i := by
  rw [←Nat.Ico_zero_eq_range]
  exact charge1009_prefix10.ge

private theorem refund1009 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^4036≤((n+1)^2-1)^4) (enough : 4040≤J) :
    (325697402422:ℝ)*1976*halfTableVolume n 374 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 1976 m := by
  apply shortPair_refund_read (h:=1009) (J₀:=4040) (rows:=22) (cols:=160) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge1009
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

private theorem charge1013_chunk0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1013 4056 1976 161 i)=75514283512 := by
  decide +kernel

private theorem charge1013_prefix0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1013 4056 1976 161 i)=75514283512 :=
  charge1013_chunk0

private theorem charge1013_chunk1 :
    (∑ i∈Finset.Ico 2 4,shortPairRow 374 1013 4056 1976 161 i)=94182289400 := by
  decide +kernel

private theorem charge1013_prefix1 :
    (∑ i∈Finset.Ico 0 4,shortPairRow 374 1013 4056 1976 161 i)=169696572912 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1013 4056 1976 161) (by decide : 0 ≤ 2)
      (by decide : 2 ≤ 4),charge1013_prefix0,charge1013_chunk1]

private theorem charge1013_chunk2 :
    (∑ i∈Finset.Ico 4 6,shortPairRow 374 1013 4056 1976 161 i)=67556471097 := by
  decide +kernel

private theorem charge1013_prefix2 :
    (∑ i∈Finset.Ico 0 6,shortPairRow 374 1013 4056 1976 161 i)=237253044009 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1013 4056 1976 161) (by decide : 0 ≤ 4)
      (by decide : 4 ≤ 6),charge1013_prefix1,charge1013_chunk2]

private theorem charge1013_chunk3 :
    (∑ i∈Finset.Ico 6 8,shortPairRow 374 1013 4056 1976 161 i)=46162235559 := by
  decide +kernel

private theorem charge1013_prefix3 :
    (∑ i∈Finset.Ico 0 8,shortPairRow 374 1013 4056 1976 161 i)=283415279568 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1013 4056 1976 161) (by decide : 0 ≤ 6)
      (by decide : 6 ≤ 8),charge1013_prefix2,charge1013_chunk3]

private theorem charge1013_chunk4 :
    (∑ i∈Finset.Ico 8 10,shortPairRow 374 1013 4056 1976 161 i)=29388985221 := by
  decide +kernel

private theorem charge1013_prefix4 :
    (∑ i∈Finset.Ico 0 10,shortPairRow 374 1013 4056 1976 161 i)=312804264789 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1013 4056 1976 161) (by decide : 0 ≤ 8)
      (by decide : 8 ≤ 10),charge1013_prefix3,charge1013_chunk4]

private theorem charge1013_chunk5 :
    (∑ i∈Finset.Ico 10 12,shortPairRow 374 1013 4056 1976 161 i)=16747304876 := by
  decide +kernel

private theorem charge1013_prefix5 :
    (∑ i∈Finset.Ico 0 12,shortPairRow 374 1013 4056 1976 161 i)=329551569665 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1013 4056 1976 161) (by decide : 0 ≤ 10)
      (by decide : 10 ≤ 12),charge1013_prefix4,charge1013_chunk5]

private theorem charge1013_chunk6 :
    (∑ i∈Finset.Ico 12 14,shortPairRow 374 1013 4056 1976 161 i)=7850108631 := by
  decide +kernel

private theorem charge1013_prefix6 :
    (∑ i∈Finset.Ico 0 14,shortPairRow 374 1013 4056 1976 161 i)=337401678296 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1013 4056 1976 161) (by decide : 0 ≤ 12)
      (by decide : 12 ≤ 14),charge1013_prefix5,charge1013_chunk6]

private theorem charge1013_chunk7 :
    (∑ i∈Finset.Ico 14 16,shortPairRow 374 1013 4056 1976 161 i)=2398562639 := by
  decide +kernel

private theorem charge1013_prefix7 :
    (∑ i∈Finset.Ico 0 16,shortPairRow 374 1013 4056 1976 161 i)=339800240935 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1013 4056 1976 161) (by decide : 0 ≤ 14)
      (by decide : 14 ≤ 16),charge1013_prefix6,charge1013_chunk7]

private theorem charge1013_chunk8 :
    (∑ i∈Finset.Ico 16 18,shortPairRow 374 1013 4056 1976 161 i)=169530550 := by
  decide +kernel

private theorem charge1013_prefix8 :
    (∑ i∈Finset.Ico 0 18,shortPairRow 374 1013 4056 1976 161 i)=339969771485 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1013 4056 1976 161) (by decide : 0 ≤ 16)
      (by decide : 16 ≤ 18),charge1013_prefix7,charge1013_chunk8]

private theorem charge1013_chunk9 :
    (∑ i∈Finset.Ico 18 20,shortPairRow 374 1013 4056 1976 161 i)=0 := by
  decide +kernel

private theorem charge1013_prefix9 :
    (∑ i∈Finset.Ico 0 20,shortPairRow 374 1013 4056 1976 161 i)=339969771485 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1013 4056 1976 161) (by decide : 0 ≤ 18)
      (by decide : 18 ≤ 20),charge1013_prefix8,charge1013_chunk9]

private theorem charge1013_chunk10 :
    (∑ i∈Finset.Ico 20 22,shortPairRow 374 1013 4056 1976 161 i)=0 := by
  decide +kernel

private theorem charge1013_prefix10 :
    (∑ i∈Finset.Ico 0 22,shortPairRow 374 1013 4056 1976 161 i)=339969771485 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1013 4056 1976 161) (by decide : 0 ≤ 20)
      (by decide : 20 ≤ 22),charge1013_prefix9,charge1013_chunk10]

private theorem charge1013 :
    339969771485 ≤ ∑ i∈range 22,shortPairRow 374 1013 4056 1976 161 i := by
  rw [←Nat.Ico_zero_eq_range]
  exact charge1013_prefix10.ge

private theorem refund1013 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^4052≤((n+1)^2-1)^4) (enough : 4056≤J) :
    (339969771485:ℝ)*1976*halfTableVolume n 374 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 1976 m := by
  apply shortPair_refund_read (h:=1013) (J₀:=4056) (rows:=22) (cols:=161) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge1013
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

theorem scaled1002_endpoint :
    (((roughAt 1002*initialWord (4*1004) 1976/scale:ℕ):ℤ) -
      ((8569978375812+120121008113+markAt 1002:ℕ):ℤ)-((1:ℕ):ℤ)+((298230344711:ℕ):ℤ)) =
       8307412936 := by decide +kernel

theorem scaled1004_endpoint :
    (((roughAt 1004*initialWord (4*1007) 1976/scale:ℕ):ℤ) -
      ((8569978375812+71424378909+markAt 1004:ℕ):ℤ)-((1:ℕ):ℤ)+((298230344711:ℕ):ℤ)) =
       7980802082 := by decide +kernel

theorem scaled1007_endpoint :
    (((roughAt 1007*initialWord (4*1009) 1976/scale:ℕ):ℤ) -
      ((8569978375812+32748222327+markAt 1007:ℕ):ℤ)-((1:ℕ):ℤ)+((298230344711:ℕ):ℤ)) =
       16946118210 := by decide +kernel

theorem scaled1009_endpoint :
    (((roughAt 1009*initialWord (4*1012) 1976/scale:ℕ):ℤ) -
      ((8569978375812+19472209652+markAt 1009:ℕ):ℤ)-((1:ℕ):ℤ)+((325697402422:ℕ):ℤ)) =
       7843185708 := by decide +kernel

theorem scaled1012_endpoint :
    (((roughAt 1012*initialWord (4*1013) 1976/scale:ℕ):ℤ) -
      ((8569978375812+8928047697+markAt 1012:ℕ):ℤ)-((1:ℕ):ℤ)+((325697402422:ℕ):ℤ)) =
       5436734589 := by decide +kernel

theorem scaled1013_endpoint :
    (((roughAt 1013*initialWord (4*1014) 1976/scale:ℕ):ℤ) -
      ((8569978375812+6884465991+markAt 1013:ℕ):ℤ)-((1:ℕ):ℤ)+((339969771485:ℕ):ℤ)) =
       5459635966 := by decide +kernel

private theorem verified_scaled_cell {n h first past S F : ℕ} (anchorUsed : 1001≤first)
    (loHeight : first≤h) (to_ : h<past) (pastValid : past≤1014)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (paid : productWord (heightWord (first-1001)) 155777674172+380 ≤ S)
    (pairs : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1976*halfTableVolume n 374 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (4*(h+1):ℕ) 1976 m)
    (positive : (0:ℤ)<((roughAt first*initialWord (4*past) 1976/scale:ℕ):ℤ) -
      ((8569978375812+S+markAt first:ℕ):ℤ)-((1:ℕ):ℤ)+(F:ℤ)) : HoldsAt n := by
  have square := square_debit_le_at_left (show 4*1001≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*1001) 374 scale≤1)
  refine verified_height_of_books (anchorUsed.trans loHeight) (to_.trans_le pastValid) lo hi
    (rough_bound loHeight (to_.trans_le pastValid)) (mark_bound anchorUsed loHeight (to_.trans_le pastValid))
    (runSpatialAt first) ((runSpatialAt_total first).trans paid) ?_ pairs
    (integer_margin_of_right to_ le_rfl le_rfl square positive)
  intro A i hn side inside lower
  exact runSpatialAt_sound hn side anchorUsed
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 loHeight)).trans lower) inside

theorem verified_after1002_height {n h : ℕ} (first : 1002≤h) (past : h<1014)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases before1004 : h<1004
  · refine verified_scaled_cell (first:=1002) (past:=1004) (S:=120121008113) (F:=298230344711)
      (by decide) first before1004 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1002_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4004≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1007 : h<1007
  · refine verified_scaled_cell (first:=1004) (past:=1007) (S:=71424378909) (F:=298230344711)
      (by decide) (le_of_not_gt before1004) before1007 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1004_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4004≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1009 : h<1009
  · refine verified_scaled_cell (first:=1007) (past:=1009) (S:=32748222327) (F:=298230344711)
      (by decide) (le_of_not_gt before1007) before1009 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1007_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4004≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1012 : h<1012
  · refine verified_scaled_cell (first:=1009) (past:=1012) (S:=19472209652) (F:=325697402422)
      (by decide) (le_of_not_gt before1009) before1012 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1009_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4036≤4*h by omega)).trans raw
    exact refund1009 large left rawAt (by omega)
  by_cases before1013 : h<1013
  · refine verified_scaled_cell (first:=1012) (past:=1013) (S:=8928047697) (F:=325697402422)
      (by decide) (le_of_not_gt before1012) before1013 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1012_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4036≤4*h by omega)).trans raw
    exact refund1009 large left rawAt (by omega)
  refine verified_scaled_cell (first:=1013) (past:=1014) (S:=6884465991) (F:=339969771485)
      (by decide) (le_of_not_gt before1013) past (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1013_endpoint]; decide)
  intro A large left raw
  have rawAt := (Nat.pow_le_pow_right (by decide) (show 4052≤4*h by omega)).trans raw
  exact refund1013 large left rawAt (by omega)

theorem verified_through1014 {n : ℕ} (lo : 2^1001≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^1014) : HoldsAt n := by
  by_cases earlier : (n+1)^2-1<2^1002
  · exact verified lo earlier
  exact of_binary_height_cells (fun _ => verified_after1002_height) (le_of_not_gt earlier) hi

#print axioms runSpatialAt_sound
#print axioms scaled1002_endpoint
#print axioms scaled1004_endpoint
#print axioms scaled1007_endpoint
#print axioms scaled1009_endpoint
#print axioms scaled1012_endpoint
#print axioms scaled1013_endpoint
#print axioms verified_through1014

end OppermannP2.D9Terminal.H1001Wide
