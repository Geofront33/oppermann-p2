import OppermannP2.Analytic.D9CoarseVerified1067Wide
import OppermannP2.Analytic.D9RunReceiptsHeight
import OppermannP2.Analytic.D9TerminalPairsBank374Deep

/-! Retime the checked 1067 run ledger and reuse the same aligned pair bank. -/

namespace OppermannP2.D9Terminal.H1067Wide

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

theorem verified_height_of_books {n h B T S F : ℕ} (first : 1067≤h) (last : h<1075)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (rough_bound : B ≤ scale-expandQuarter physical false (offset h))
    (top_bound : (∑ i∈Ico 506 527,markedBitWords (expandQuarter physical) (offset h) 374 2108 i) ≤ T)
    (space : ℕ→ℕ) (space_total : (∑ i∈Ico 93 506,space i) ≤ S)
    (space_sound : ∀ A i, 1999≤n → (A=n^2 ∨ A=n*(n+1)) → i∈Ico 93 506 →
      (2:ℕ)^(4*h) ≤ (n^2+2*n)^4 →
      |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 2108)| ≤
        value (space i)*halfTableVolume n 374)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*2108*halfTableVolume n 374 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (4*(h+1):ℕ) 2108 m)
    (margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 2108/scale:ℕ):ℤ) -
      ((8852861164863+S+T:ℕ):ℤ) - dyadicSquareDebit (4*h) 374 scale+F) :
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
    (J:=4*(h+1)) (z:=374) (Y:=2108) («width»:=28913) (offset:=offset h) (split:=506)
    (F:=F) (B:=B) (H:=8852861164863) (S:=S) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic space
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    rough_bound harmonic_exact.le space_total top_bound margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (374/4) ((2108-1)/4) := by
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

noncomputable def runSpatialAt (H i : ℕ) : ℕ := productWord (heightWord (H-1067)) (runSpatial i)

theorem runSpatialAt_sound {n A i H : ℕ} (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 1067≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 93 506) :
    |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 2108)| ≤
      value (runSpatialAt H i)*halfTableVolume n 374 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_height Registry1067Wide.checked Registry1067Wide.lookup physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))

theorem runSpatialAt_total (H : ℕ) :
    (∑ i∈Ico 93 506,runSpatialAt H i)≤productWord (heightWord (H-1067)) 85255075854+413 :=
  sum_height_words_le (Ico 93 506) runSpatial runSpatial_total.le

private def lowerTail : ℕ := packedLowerTail% physical,5072
private def upperTail : ℕ := packedUpperTail% physical,7097
private def roughAt (h : ℕ) : ℕ := roughRead lowerTail 5072 h
private def markAt (h : ℕ) : ℕ := topRead upperTail 7097 h 2108 506

private theorem rough_bound {first h : ℕ} (higher : first≤h) (past : h<1075) :
    roughAt first ≤ scale-expandQuarter physical false (offset h) := by
  have at_first := rough_eq (words:=physical) (tail:=lowerTail) (start:=5072) (h:=first)
    (by rfl) (by unfold offset; omega)
  apply at_first.ge.trans
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone higher) (by unfold offset; omega)) _

private theorem mark_bound {first h : ℕ} (known : 1067 ≤ first) (higher : first ≤ h) (past : h < 1075) :
    (∑ i∈Ico 506 527,markedBitWords (expandQuarter physical) (offset h) 374 2108 i) ≤ markAt first := by
  have concrete := top_le (words:=physical) (tail:=upperTail) (start:=7097) (h:=h) (z:=374) (Y:=2108) (split:=506)
    (by rfl) (by unfold offset; omega) (by decide)
  exact concrete.trans (topRead_le_at_left (words:=physical) (tail:=upperTail) (start:=7097)
    (first:=first) (h:=h) (Y:=2108) (split:=506) ordered_table (by rfl) higher
    (by unfold offset; omega) (by unfold offset; omega))

private theorem charge1071_chunk0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1071 4288 2108 175 i)=93467726531 := by
  decide +kernel

private theorem charge1071_prefix0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1071 4288 2108 175 i)=93467726531 :=
  charge1071_chunk0

private theorem charge1071_chunk1 :
    (∑ i∈Finset.Ico 2 4,shortPairRow 374 1071 4288 2108 175 i)=121274470268 := by
  decide +kernel

private theorem charge1071_prefix1 :
    (∑ i∈Finset.Ico 0 4,shortPairRow 374 1071 4288 2108 175 i)=214742196799 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1071 4288 2108 175) (by decide : 0 ≤ 2)
      (by decide : 2 ≤ 4),charge1071_prefix0,charge1071_chunk1]

private theorem charge1071_chunk2 :
    (∑ i∈Finset.Ico 4 6,shortPairRow 374 1071 4288 2108 175 i)=92388116657 := by
  decide +kernel

private theorem charge1071_prefix2 :
    (∑ i∈Finset.Ico 0 6,shortPairRow 374 1071 4288 2108 175 i)=307130313456 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1071 4288 2108 175) (by decide : 0 ≤ 4)
      (by decide : 4 ≤ 6),charge1071_prefix1,charge1071_chunk2]

private theorem charge1071_chunk3 :
    (∑ i∈Finset.Ico 6 8,shortPairRow 374 1071 4288 2108 175 i)=68451311014 := by
  decide +kernel

private theorem charge1071_prefix3 :
    (∑ i∈Finset.Ico 0 8,shortPairRow 374 1071 4288 2108 175 i)=375581624470 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1071 4288 2108 175) (by decide : 0 ≤ 6)
      (by decide : 6 ≤ 8),charge1071_prefix2,charge1071_chunk3]

private theorem charge1071_chunk4 :
    (∑ i∈Finset.Ico 8 10,shortPairRow 374 1071 4288 2108 175 i)=48850866660 := by
  decide +kernel

private theorem charge1071_prefix4 :
    (∑ i∈Finset.Ico 0 10,shortPairRow 374 1071 4288 2108 175 i)=424432491130 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1071 4288 2108 175) (by decide : 0 ≤ 8)
      (by decide : 8 ≤ 10),charge1071_prefix3,charge1071_chunk4]

private theorem charge1071_chunk5 :
    (∑ i∈Finset.Ico 10 12,shortPairRow 374 1071 4288 2108 175 i)=33086142419 := by
  decide +kernel

private theorem charge1071_prefix5 :
    (∑ i∈Finset.Ico 0 12,shortPairRow 374 1071 4288 2108 175 i)=457518633549 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1071 4288 2108 175) (by decide : 0 ≤ 10)
      (by decide : 10 ≤ 12),charge1071_prefix4,charge1071_chunk5]

private theorem charge1071_chunk6 :
    (∑ i∈Finset.Ico 12 14,shortPairRow 374 1071 4288 2108 175 i)=20749974842 := by
  decide +kernel

private theorem charge1071_prefix6 :
    (∑ i∈Finset.Ico 0 14,shortPairRow 374 1071 4288 2108 175 i)=478268608391 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1071 4288 2108 175) (by decide : 0 ≤ 12)
      (by decide : 12 ≤ 14),charge1071_prefix5,charge1071_chunk6]

private theorem charge1071_chunk7 :
    (∑ i∈Finset.Ico 14 16,shortPairRow 374 1071 4288 2108 175 i)=11513594129 := by
  decide +kernel

private theorem charge1071_prefix7 :
    (∑ i∈Finset.Ico 0 16,shortPairRow 374 1071 4288 2108 175 i)=489782202520 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1071 4288 2108 175) (by decide : 0 ≤ 14)
      (by decide : 14 ≤ 16),charge1071_prefix6,charge1071_chunk7]

private theorem charge1071_chunk8 :
    (∑ i∈Finset.Ico 16 18,shortPairRow 374 1071 4288 2108 175 i)=5115514603 := by
  decide +kernel

private theorem charge1071_prefix8 :
    (∑ i∈Finset.Ico 0 18,shortPairRow 374 1071 4288 2108 175 i)=494897717123 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1071 4288 2108 175) (by decide : 0 ≤ 16)
      (by decide : 16 ≤ 18),charge1071_prefix7,charge1071_chunk8]

private theorem charge1071_chunk9 :
    (∑ i∈Finset.Ico 18 20,shortPairRow 374 1071 4288 2108 175 i)=1353380367 := by
  decide +kernel

private theorem charge1071_prefix9 :
    (∑ i∈Finset.Ico 0 20,shortPairRow 374 1071 4288 2108 175 i)=496251097490 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1071 4288 2108 175) (by decide : 0 ≤ 18)
      (by decide : 18 ≤ 20),charge1071_prefix8,charge1071_chunk9]

private theorem charge1071_chunk10 :
    (∑ i∈Finset.Ico 20 22,shortPairRow 374 1071 4288 2108 175 i)=47585789 := by
  decide +kernel

private theorem charge1071_prefix10 :
    (∑ i∈Finset.Ico 0 22,shortPairRow 374 1071 4288 2108 175 i)=496298683279 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1071 4288 2108 175) (by decide : 0 ≤ 20)
      (by decide : 20 ≤ 22),charge1071_prefix9,charge1071_chunk10]

private theorem charge1071 :
    496298683279 ≤ ∑ i∈range 22,shortPairRow 374 1071 4288 2108 175 i := by
  rw [←Nat.Ico_zero_eq_range]
  exact charge1071_prefix10.ge

private theorem refund1071 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^4284≤((n+1)^2-1)^4) (enough : 4288≤J) :
    (496298683279:ℝ)*2108*halfTableVolume n 374 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 2108 m := by
  apply shortPair_refund_read (h:=1071) (J₀:=4288) (rows:=22) (cols:=175) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge1071
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

private theorem charge1074_chunk0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1074 4300 2108 176 i)=95186587946 := by
  decide +kernel

private theorem charge1074_prefix0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1074 4300 2108 176 i)=95186587946 :=
  charge1074_chunk0

private theorem charge1074_chunk1 :
    (∑ i∈Finset.Ico 2 4,shortPairRow 374 1074 4300 2108 176 i)=123710003528 := by
  decide +kernel

private theorem charge1074_prefix1 :
    (∑ i∈Finset.Ico 0 4,shortPairRow 374 1074 4300 2108 176 i)=218896591474 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1074 4300 2108 176) (by decide : 0 ≤ 2)
      (by decide : 2 ≤ 4),charge1074_prefix0,charge1074_chunk1]

private theorem charge1074_chunk2 :
    (∑ i∈Finset.Ico 4 6,shortPairRow 374 1074 4300 2108 176 i)=94474866719 := by
  decide +kernel

private theorem charge1074_prefix2 :
    (∑ i∈Finset.Ico 0 6,shortPairRow 374 1074 4300 2108 176 i)=313371458193 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1074 4300 2108 176) (by decide : 0 ≤ 4)
      (by decide : 4 ≤ 6),charge1074_prefix1,charge1074_chunk2]

private theorem charge1074_chunk3 :
    (∑ i∈Finset.Ico 6 8,shortPairRow 374 1074 4300 2108 176 i)=70218680145 := by
  decide +kernel

private theorem charge1074_prefix3 :
    (∑ i∈Finset.Ico 0 8,shortPairRow 374 1074 4300 2108 176 i)=383590138338 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1074 4300 2108 176) (by decide : 0 ≤ 6)
      (by decide : 6 ≤ 8),charge1074_prefix2,charge1074_chunk3]

private theorem charge1074_chunk4 :
    (∑ i∈Finset.Ico 8 10,shortPairRow 374 1074 4300 2108 176 i)=50323545859 := by
  decide +kernel

private theorem charge1074_prefix4 :
    (∑ i∈Finset.Ico 0 10,shortPairRow 374 1074 4300 2108 176 i)=433913684197 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1074 4300 2108 176) (by decide : 0 ≤ 8)
      (by decide : 8 ≤ 10),charge1074_prefix3,charge1074_chunk4]

private theorem charge1074_chunk5 :
    (∑ i∈Finset.Ico 10 12,shortPairRow 374 1074 4300 2108 176 i)=34284672972 := by
  decide +kernel

private theorem charge1074_prefix5 :
    (∑ i∈Finset.Ico 0 12,shortPairRow 374 1074 4300 2108 176 i)=468198357169 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1074 4300 2108 176) (by decide : 0 ≤ 10)
      (by decide : 10 ≤ 12),charge1074_prefix4,charge1074_chunk5]

private theorem charge1074_chunk6 :
    (∑ i∈Finset.Ico 12 14,shortPairRow 374 1074 4300 2108 176 i)=21691171504 := by
  decide +kernel

private theorem charge1074_prefix6 :
    (∑ i∈Finset.Ico 0 14,shortPairRow 374 1074 4300 2108 176 i)=489889528673 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1074 4300 2108 176) (by decide : 0 ≤ 12)
      (by decide : 12 ≤ 14),charge1074_prefix5,charge1074_chunk6]

private theorem charge1074_chunk7 :
    (∑ i∈Finset.Ico 14 16,shortPairRow 374 1074 4300 2108 176 i)=12210883480 := by
  decide +kernel

private theorem charge1074_prefix7 :
    (∑ i∈Finset.Ico 0 16,shortPairRow 374 1074 4300 2108 176 i)=502100412153 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1074 4300 2108 176) (by decide : 0 ≤ 14)
      (by decide : 14 ≤ 16),charge1074_prefix6,charge1074_chunk7]

private theorem charge1074_chunk8 :
    (∑ i∈Finset.Ico 16 18,shortPairRow 374 1074 4300 2108 176 i)=5579271778 := by
  decide +kernel

private theorem charge1074_prefix8 :
    (∑ i∈Finset.Ico 0 18,shortPairRow 374 1074 4300 2108 176 i)=507679683931 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1074 4300 2108 176) (by decide : 0 ≤ 16)
      (by decide : 16 ≤ 18),charge1074_prefix7,charge1074_chunk8]

private theorem charge1074_chunk9 :
    (∑ i∈Finset.Ico 18 20,shortPairRow 374 1074 4300 2108 176 i)=1590485130 := by
  decide +kernel

private theorem charge1074_prefix9 :
    (∑ i∈Finset.Ico 0 20,shortPairRow 374 1074 4300 2108 176 i)=509270169061 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1074 4300 2108 176) (by decide : 0 ≤ 18)
      (by decide : 18 ≤ 20),charge1074_prefix8,charge1074_chunk9]

private theorem charge1074_chunk10 :
    (∑ i∈Finset.Ico 20 22,shortPairRow 374 1074 4300 2108 176 i)=82367737 := by
  decide +kernel

private theorem charge1074_prefix10 :
    (∑ i∈Finset.Ico 0 22,shortPairRow 374 1074 4300 2108 176 i)=509352536798 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1074 4300 2108 176) (by decide : 0 ≤ 20)
      (by decide : 20 ≤ 22),charge1074_prefix9,charge1074_chunk10]

private theorem charge1074 :
    509352536798 ≤ ∑ i∈range 22,shortPairRow 374 1074 4300 2108 176 i := by
  rw [←Nat.Ico_zero_eq_range]
  exact charge1074_prefix10.ge

private theorem refund1074 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^4296≤((n+1)^2-1)^4) (enough : 4300≤J) :
    (509352536798:ℝ)*2108*halfTableVolume n 374 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 2108 m := by
  apply shortPair_refund_read (h:=1074) (J₀:=4300) (rows:=22) (cols:=176) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge1074
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

theorem scaled1068_endpoint :
    (((roughAt 1068*initialWord (4*1069) 2108/scale:ℕ):ℤ) -
      ((8852861164863+65740650865+markAt 1068:ℕ):ℤ)-((1:ℕ):ℤ)+((479156807955:ℕ):ℤ)) =
       11398396404 := by decide +kernel

theorem scaled1069_endpoint :
    (((roughAt 1069*initialWord (4*1070) 2108/scale:ℕ):ℤ) -
      ((8852861164863+50692971811+markAt 1069:ℕ):ℤ)-((1:ℕ):ℤ)+((479156807955:ℕ):ℤ)) =
       11678839817 := by decide +kernel

theorem scaled1070_endpoint :
    (((roughAt 1070*initialWord (4*1071) 2108/scale:ℕ):ℤ) -
      ((8852861164863+39089625044+markAt 1070:ℕ):ℤ)-((1:ℕ):ℤ)+((479156807955:ℕ):ℤ)) =
       8431285975 := by decide +kernel

theorem scaled1071_endpoint :
    (((roughAt 1071*initialWord (4*1073) 2108/scale:ℕ):ℤ) -
      ((8852861164863+30142221547+markAt 1071:ℕ):ℤ)-((1:ℕ):ℤ)+((496298683279:ℕ):ℤ)) =
       2903522209 := by decide +kernel

theorem scaled1073_endpoint :
    (((roughAt 1073*initialWord (4*1074) 2108/scale:ℕ):ℤ) -
      ((8852861164863+17922672330+markAt 1073:ℕ):ℤ)-((1:ℕ):ℤ)+((496298683279:ℕ):ℤ)) =
       1733597484 := by decide +kernel

theorem scaled1074_endpoint :
    (((roughAt 1074*initialWord (4*1075) 2108/scale:ℕ):ℤ) -
      ((8852861164863+13820269739+markAt 1074:ℕ):ℤ)-((1:ℕ):ℤ)+((509352536798:ℕ):ℤ)) =
       3752775371 := by decide +kernel

private theorem verified_scaled_cell {n h first past S F : ℕ} (anchorUsed : 1067≤first)
    (loHeight : first≤h) (to_ : h<past) (pastValid : past≤1075)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (paid : productWord (heightWord (first-1067)) 85255075854+413 ≤ S)
    (pairs : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*2108*halfTableVolume n 374 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (4*(h+1):ℕ) 2108 m)
    (positive : (0:ℤ)<((roughAt first*initialWord (4*past) 2108/scale:ℕ):ℤ) -
      ((8852861164863+S+markAt first:ℕ):ℤ)-((1:ℕ):ℤ)+(F:ℤ)) : HoldsAt n := by
  have square := square_debit_le_at_left (show 4*1067≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*1067) 374 scale≤1)
  refine verified_height_of_books (anchorUsed.trans loHeight) (to_.trans_le pastValid) lo hi
    (rough_bound loHeight (to_.trans_le pastValid)) (mark_bound anchorUsed loHeight (to_.trans_le pastValid))
    (runSpatialAt first) ((runSpatialAt_total first).trans paid) ?_ pairs
    (integer_margin_of_right to_ le_rfl le_rfl square positive)
  intro A i hn side inside lower
  exact runSpatialAt_sound hn side anchorUsed
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 loHeight)).trans lower) inside

theorem verified_after1068_height {n h : ℕ} (first : 1068≤h) (past : h<1075)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases before1069 : h<1069
  · refine verified_scaled_cell (first:=1068) (past:=1069) (S:=65740650865) (F:=479156807955)
      (by decide) first before1069 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1068_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4268≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1070 : h<1070
  · refine verified_scaled_cell (first:=1069) (past:=1070) (S:=50692971811) (F:=479156807955)
      (by decide) (le_of_not_gt before1069) before1070 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1069_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4268≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1071 : h<1071
  · refine verified_scaled_cell (first:=1070) (past:=1071) (S:=39089625044) (F:=479156807955)
      (by decide) (le_of_not_gt before1070) before1071 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1070_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4268≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1073 : h<1073
  · refine verified_scaled_cell (first:=1071) (past:=1073) (S:=30142221547) (F:=496298683279)
      (by decide) (le_of_not_gt before1071) before1073 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1071_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4284≤4*h by omega)).trans raw
    exact refund1071 large left rawAt (by omega)
  by_cases before1074 : h<1074
  · refine verified_scaled_cell (first:=1073) (past:=1074) (S:=17922672330) (F:=496298683279)
      (by decide) (le_of_not_gt before1073) before1074 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1073_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4284≤4*h by omega)).trans raw
    exact refund1071 large left rawAt (by omega)
  refine verified_scaled_cell (first:=1074) (past:=1075) (S:=13820269739) (F:=509352536798)
      (by decide) (le_of_not_gt before1074) past (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1074_endpoint]; decide)
  intro A large left raw
  have rawAt := (Nat.pow_le_pow_right (by decide) (show 4296≤4*h by omega)).trans raw
  exact refund1074 large left rawAt (by omega)

theorem verified_through1075 {n : ℕ} (lo : 2^1067≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^1075) : HoldsAt n := by
  by_cases earlier : (n+1)^2-1<2^1068
  · exact verified lo earlier
  exact of_binary_height_cells (fun _ => verified_after1068_height) (le_of_not_gt earlier) hi

#print axioms runSpatialAt_sound
#print axioms scaled1068_endpoint
#print axioms scaled1069_endpoint
#print axioms scaled1070_endpoint
#print axioms scaled1071_endpoint
#print axioms scaled1073_endpoint
#print axioms scaled1074_endpoint
#print axioms verified_through1075

end OppermannP2.D9Terminal.H1067Wide
