import OppermannP2.Analytic.D9CoarseVerified1037Wide
import OppermannP2.Analytic.D9RunReceiptsHeight
import OppermannP2.Analytic.D9TerminalPairsBank374Deep

/-! Retime the checked 1037 run ledger and reuse the same aligned pair bank. -/

namespace OppermannP2.D9Terminal.H1037Wide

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

theorem verified_height_of_books {n h B T S F : ℕ} (first : 1037≤h) (last : h<1048)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (rough_bound : B ≤ scale-expandQuarter physical false (offset h))
    (top_bound : (∑ i∈Ico 490 511,markedBitWords (expandQuarter physical) (offset h) 374 2042 i) ≤ T)
    (space : ℕ→ℕ) (space_total : (∑ i∈Ico 93 490,space i) ≤ S)
    (space_sound : ∀ A i, 1999≤n → (A=n^2 ∨ A=n*(n+1)) → i∈Ico 93 490 →
      (2:ℕ)^(4*h) ≤ (n^2+2*n)^4 →
      |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 2042)| ≤
        value (space i)*halfTableVolume n 374)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*2042*halfTableVolume n 374 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (4*(h+1):ℕ) 2042 m)
    (margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 2042/scale:ℕ):ℤ) -
      ((8678339272671+S+T:ℕ):ℤ) - dyadicSquareDebit (4*h) 374 scale+F) :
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
    (J:=4*(h+1)) (z:=374) (Y:=2042) («width»:=28913) (offset:=offset h) (split:=490)
    (F:=F) (B:=B) (H:=8678339272671) (S:=S) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic space
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    rough_bound harmonic_exact.le space_total top_bound margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (374/4) ((2042-1)/4) := by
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

noncomputable def runSpatialAt (H i : ℕ) : ℕ := productWord (heightWord (H-1037)) (runSpatial i)

theorem runSpatialAt_sound {n A i H : ℕ} (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 1037≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 93 490) :
    |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 2042)| ≤
      value (runSpatialAt H i)*halfTableVolume n 374 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_height Registry1037Wide.checked Registry1037Wide.lookup physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))

theorem runSpatialAt_total (H : ℕ) :
    (∑ i∈Ico 93 490,runSpatialAt H i)≤productWord (heightWord (H-1037)) 124852443734+397 :=
  sum_height_words_le (Ico 93 490) runSpatial runSpatial_total.le

private def lowerTail : ℕ := packedLowerTail% physical,5126
private def upperTail : ℕ := packedUpperTail% physical,7087
private def roughAt (h : ℕ) : ℕ := roughRead lowerTail 5126 h
private def markAt (h : ℕ) : ℕ := topRead upperTail 7087 h 2042 490

private theorem rough_bound {first h : ℕ} (higher : first≤h) (past : h<1048) :
    roughAt first ≤ scale-expandQuarter physical false (offset h) := by
  have at_first := rough_eq (words:=physical) (tail:=lowerTail) (start:=5126) (h:=first)
    (by rfl) (by unfold offset; omega)
  apply at_first.ge.trans
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone higher) (by unfold offset; omega)) _

private theorem mark_bound {first h : ℕ} (known : 1037 ≤ first) (higher : first ≤ h) (past : h < 1048) :
    (∑ i∈Ico 490 511,markedBitWords (expandQuarter physical) (offset h) 374 2042 i) ≤ markAt first := by
  have concrete := top_le (words:=physical) (tail:=upperTail) (start:=7087) (h:=h) (z:=374) (Y:=2042) (split:=490)
    (by rfl) (by unfold offset; omega) (by decide)
  exact concrete.trans (topRead_le_at_left (words:=physical) (tail:=upperTail) (start:=7087)
    (first:=first) (h:=h) (Y:=2042) (split:=490) ordered_table (by rfl) higher
    (by unfold offset; omega) (by unfold offset; omega))

private theorem charge1044_chunk0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1044 4180 2042 169 i)=85852316122 := by
  decide +kernel

private theorem charge1044_prefix0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1044 4180 2042 169 i)=85852316122 :=
  charge1044_chunk0

private theorem charge1044_chunk1 :
    (∑ i∈Finset.Ico 2 4,shortPairRow 374 1044 4180 2042 169 i)=109598649855 := by
  decide +kernel

private theorem charge1044_prefix1 :
    (∑ i∈Finset.Ico 0 4,shortPairRow 374 1044 4180 2042 169 i)=195450965977 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1044 4180 2042 169) (by decide : 0 ≤ 2)
      (by decide : 2 ≤ 4),charge1044_prefix0,charge1044_chunk1]

private theorem charge1044_chunk2 :
    (∑ i∈Finset.Ico 4 6,shortPairRow 374 1044 4180 2042 169 i)=81483851147 := by
  decide +kernel

private theorem charge1044_prefix2 :
    (∑ i∈Finset.Ico 0 6,shortPairRow 374 1044 4180 2042 169 i)=276934817124 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1044 4180 2042 169) (by decide : 0 ≤ 4)
      (by decide : 4 ≤ 6),charge1044_prefix1,charge1044_chunk2]

private theorem charge1044_chunk3 :
    (∑ i∈Finset.Ico 6 8,shortPairRow 374 1044 4180 2042 169 i)=58468364085 := by
  decide +kernel

private theorem charge1044_prefix3 :
    (∑ i∈Finset.Ico 0 8,shortPairRow 374 1044 4180 2042 169 i)=335403181209 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1044 4180 2042 169) (by decide : 0 ≤ 6)
      (by decide : 6 ≤ 8),charge1044_prefix2,charge1044_chunk3]

private theorem charge1044_chunk4 :
    (∑ i∈Finset.Ico 8 10,shortPairRow 374 1044 4180 2042 169 i)=39935337773 := by
  decide +kernel

private theorem charge1044_prefix4 :
    (∑ i∈Finset.Ico 0 10,shortPairRow 374 1044 4180 2042 169 i)=375338518982 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1044 4180 2042 169) (by decide : 0 ≤ 8)
      (by decide : 8 ≤ 10),charge1044_prefix3,charge1044_chunk4]

private theorem charge1044_chunk5 :
    (∑ i∈Finset.Ico 10 12,shortPairRow 374 1044 4180 2042 169 i)=25384685699 := by
  decide +kernel

private theorem charge1044_prefix5 :
    (∑ i∈Finset.Ico 0 12,shortPairRow 374 1044 4180 2042 169 i)=400723204681 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1044 4180 2042 169) (by decide : 0 ≤ 10)
      (by decide : 10 ≤ 12),charge1044_prefix4,charge1044_chunk5]

private theorem charge1044_chunk6 :
    (∑ i∈Finset.Ico 12 14,shortPairRow 374 1044 4180 2042 169 i)=14413888553 := by
  decide +kernel

private theorem charge1044_prefix6 :
    (∑ i∈Finset.Ico 0 14,shortPairRow 374 1044 4180 2042 169 i)=415137093234 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1044 4180 2042 169) (by decide : 0 ≤ 12)
      (by decide : 12 ≤ 14),charge1044_prefix5,charge1044_chunk6]

private theorem charge1044_chunk7 :
    (∑ i∈Finset.Ico 14 16,shortPairRow 374 1044 4180 2042 169 i)=6703135165 := by
  decide +kernel

private theorem charge1044_prefix7 :
    (∑ i∈Finset.Ico 0 16,shortPairRow 374 1044 4180 2042 169 i)=421840228399 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1044 4180 2042 169) (by decide : 0 ≤ 14)
      (by decide : 14 ≤ 16),charge1044_prefix6,charge1044_chunk7]

private theorem charge1044_chunk8 :
    (∑ i∈Finset.Ico 16 18,shortPairRow 374 1044 4180 2042 169 i)=2004671704 := by
  decide +kernel

private theorem charge1044_prefix8 :
    (∑ i∈Finset.Ico 0 18,shortPairRow 374 1044 4180 2042 169 i)=423844900103 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1044 4180 2042 169) (by decide : 0 ≤ 16)
      (by decide : 16 ≤ 18),charge1044_prefix7,charge1044_chunk8]

private theorem charge1044_chunk9 :
    (∑ i∈Finset.Ico 18 20,shortPairRow 374 1044 4180 2042 169 i)=130040861 := by
  decide +kernel

private theorem charge1044_prefix9 :
    (∑ i∈Finset.Ico 0 20,shortPairRow 374 1044 4180 2042 169 i)=423974940964 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1044 4180 2042 169) (by decide : 0 ≤ 18)
      (by decide : 18 ≤ 20),charge1044_prefix8,charge1044_chunk9]

private theorem charge1044_chunk10 :
    (∑ i∈Finset.Ico 20 22,shortPairRow 374 1044 4180 2042 169 i)=0 := by
  decide +kernel

private theorem charge1044_prefix10 :
    (∑ i∈Finset.Ico 0 22,shortPairRow 374 1044 4180 2042 169 i)=423974940964 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1044 4180 2042 169) (by decide : 0 ≤ 20)
      (by decide : 20 ≤ 22),charge1044_prefix9,charge1044_chunk10]

private theorem charge1044 :
    423974940964 ≤ ∑ i∈range 22,shortPairRow 374 1044 4180 2042 169 i := by
  rw [←Nat.Ico_zero_eq_range]
  exact charge1044_prefix10.ge

private theorem refund1044 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^4176≤((n+1)^2-1)^4) (enough : 4180≤J) :
    (423974940964:ℝ)*2042*halfTableVolume n 374 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 2042 m := by
  apply shortPair_refund_read (h:=1044) (J₀:=4180) (rows:=22) (cols:=169) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge1044
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

private theorem charge1047_chunk0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1047 4192 2042 169 i)=87572104202 := by
  decide +kernel

private theorem charge1047_prefix0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1047 4192 2042 169 i)=87572104202 :=
  charge1047_chunk0

private theorem charge1047_chunk1 :
    (∑ i∈Finset.Ico 2 4,shortPairRow 374 1047 4192 2042 169 i)=112018846686 := by
  decide +kernel

private theorem charge1047_prefix1 :
    (∑ i∈Finset.Ico 0 4,shortPairRow 374 1047 4192 2042 169 i)=199590950888 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1047 4192 2042 169) (by decide : 0 ≤ 2)
      (by decide : 2 ≤ 4),charge1047_prefix0,charge1047_chunk1]

private theorem charge1047_chunk2 :
    (∑ i∈Finset.Ico 4 6,shortPairRow 374 1047 4192 2042 169 i)=83535900181 := by
  decide +kernel

private theorem charge1047_prefix2 :
    (∑ i∈Finset.Ico 0 6,shortPairRow 374 1047 4192 2042 169 i)=283126851069 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1047 4192 2042 169) (by decide : 0 ≤ 4)
      (by decide : 4 ≤ 6),charge1047_prefix1,charge1047_chunk2]

private theorem charge1047_chunk3 :
    (∑ i∈Finset.Ico 6 8,shortPairRow 374 1047 4192 2042 169 i)=60182118607 := by
  decide +kernel

private theorem charge1047_prefix3 :
    (∑ i∈Finset.Ico 0 8,shortPairRow 374 1047 4192 2042 169 i)=343308969676 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1047 4192 2042 169) (by decide : 0 ≤ 6)
      (by decide : 6 ≤ 8),charge1047_prefix2,charge1047_chunk3]

private theorem charge1047_chunk4 :
    (∑ i∈Finset.Ico 8 10,shortPairRow 374 1047 4192 2042 169 i)=41335584427 := by
  decide +kernel

private theorem charge1047_prefix4 :
    (∑ i∈Finset.Ico 0 10,shortPairRow 374 1047 4192 2042 169 i)=384644554103 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1047 4192 2042 169) (by decide : 0 ≤ 8)
      (by decide : 8 ≤ 10),charge1047_prefix3,charge1047_chunk4]

private theorem charge1047_chunk5 :
    (∑ i∈Finset.Ico 10 12,shortPairRow 374 1047 4192 2042 169 i)=26491692576 := by
  decide +kernel

private theorem charge1047_prefix5 :
    (∑ i∈Finset.Ico 0 12,shortPairRow 374 1047 4192 2042 169 i)=411136246679 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1047 4192 2042 169) (by decide : 0 ≤ 10)
      (by decide : 10 ≤ 12),charge1047_prefix4,charge1047_chunk5]

private theorem charge1047_chunk6 :
    (∑ i∈Finset.Ico 12 14,shortPairRow 374 1047 4192 2042 169 i)=15243794407 := by
  decide +kernel

private theorem charge1047_prefix6 :
    (∑ i∈Finset.Ico 0 14,shortPairRow 374 1047 4192 2042 169 i)=426380041086 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1047 4192 2042 169) (by decide : 0 ≤ 12)
      (by decide : 12 ≤ 14),charge1047_prefix5,charge1047_chunk6]

private theorem charge1047_chunk7 :
    (∑ i∈Finset.Ico 14 16,shortPairRow 374 1047 4192 2042 169 i)=7268174810 := by
  decide +kernel

private theorem charge1047_prefix7 :
    (∑ i∈Finset.Ico 0 16,shortPairRow 374 1047 4192 2042 169 i)=433648215896 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1047 4192 2042 169) (by decide : 0 ≤ 14)
      (by decide : 14 ≤ 16),charge1047_prefix6,charge1047_chunk7]

private theorem charge1047_chunk8 :
    (∑ i∈Finset.Ico 16 18,shortPairRow 374 1047 4192 2042 169 i)=2313246274 := by
  decide +kernel

private theorem charge1047_prefix8 :
    (∑ i∈Finset.Ico 0 18,shortPairRow 374 1047 4192 2042 169 i)=435961462170 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1047 4192 2042 169) (by decide : 0 ≤ 16)
      (by decide : 16 ≤ 18),charge1047_prefix7,charge1047_chunk8]

private theorem charge1047_chunk9 :
    (∑ i∈Finset.Ico 18 20,shortPairRow 374 1047 4192 2042 169 i)=192071551 := by
  decide +kernel

private theorem charge1047_prefix9 :
    (∑ i∈Finset.Ico 0 20,shortPairRow 374 1047 4192 2042 169 i)=436153533721 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1047 4192 2042 169) (by decide : 0 ≤ 18)
      (by decide : 18 ≤ 20),charge1047_prefix8,charge1047_chunk9]

private theorem charge1047_chunk10 :
    (∑ i∈Finset.Ico 20 22,shortPairRow 374 1047 4192 2042 169 i)=0 := by
  decide +kernel

private theorem charge1047_prefix10 :
    (∑ i∈Finset.Ico 0 22,shortPairRow 374 1047 4192 2042 169 i)=436153533721 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1047 4192 2042 169) (by decide : 0 ≤ 20)
      (by decide : 20 ≤ 22),charge1047_prefix9,charge1047_chunk10]

private theorem charge1047 :
    436153533721 ≤ ∑ i∈range 22,shortPairRow 374 1047 4192 2042 169 i := by
  rw [←Nat.Ico_zero_eq_range]
  exact charge1047_prefix10.ge

private theorem refund1047 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^4188≤((n+1)^2-1)^4) (enough : 4192≤J) :
    (436153533721:ℝ)*2042*halfTableVolume n 374 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 2042 m := by
  apply shortPair_refund_read (h:=1047) (J₀:=4192) (rows:=22) (cols:=169) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge1047
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

theorem scaled1038_endpoint :
    (((roughAt 1038*initialWord (4*1039) 2042/scale:ℕ):ℤ) -
      ((8678339272671+96274395550+markAt 1038:ℕ):ℤ)-((1:ℕ):ℤ)+((396296776717:ℕ):ℤ)) =
       14787906077 := by decide +kernel

theorem scaled1039_endpoint :
    (((roughAt 1039*initialWord (4*1041) 2042/scale:ℕ):ℤ) -
      ((8678339272671+74237707604+markAt 1039:ℕ):ℤ)-((1:ℕ):ℤ)+((396296776717:ℕ):ℤ)) =
       4137158154 := by decide +kernel

theorem scaled1041_endpoint :
    (((roughAt 1041*initialWord (4*1043) 2042/scale:ℕ):ℤ) -
      ((8678339272671+44142005204+markAt 1041:ℕ):ℤ)-((1:ℕ):ℤ)+((396296776717:ℕ):ℤ)) =
       3093622916 := by decide +kernel

theorem scaled1043_endpoint :
    (((roughAt 1043*initialWord (4*1044) 2042/scale:ℕ):ℤ) -
      ((8678339272671+26246993490+markAt 1043:ℕ):ℤ)-((1:ℕ):ℤ)+((396296776717:ℕ):ℤ)) =
       6825480112 := by decide +kernel

theorem scaled1044_endpoint :
    (((roughAt 1044*initialWord (4*1046) 2042/scale:ℕ):ℤ) -
      ((8678339272671+20239198839+markAt 1044:ℕ):ℤ)-((1:ℕ):ℤ)+((423974940964:ℕ):ℤ)) =
       7508572393 := by decide +kernel

theorem scaled1046_endpoint :
    (((roughAt 1046*initialWord (4*1047) 2042/scale:ℕ):ℤ) -
      ((8678339272671+12034299792+markAt 1046:ℕ):ℤ)-((1:ℕ):ℤ)+((423974940964:ℕ):ℤ)) =
       1230653257 := by decide +kernel

theorem scaled1047_endpoint :
    (((roughAt 1047*initialWord (4*1048) 2042/scale:ℕ):ℤ) -
      ((8678339272671+9279713798+markAt 1047:ℕ):ℤ)-((1:ℕ):ℤ)+((436153533721:ℕ):ℤ)) =
       239409605 := by decide +kernel

private theorem verified_scaled_cell {n h first past S F : ℕ} (anchorUsed : 1037≤first)
    (loHeight : first≤h) (to_ : h<past) (pastValid : past≤1048)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (paid : productWord (heightWord (first-1037)) 124852443734+397 ≤ S)
    (pairs : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*2042*halfTableVolume n 374 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (4*(h+1):ℕ) 2042 m)
    (positive : (0:ℤ)<((roughAt first*initialWord (4*past) 2042/scale:ℕ):ℤ) -
      ((8678339272671+S+markAt first:ℕ):ℤ)-((1:ℕ):ℤ)+(F:ℤ)) : HoldsAt n := by
  have square := square_debit_le_at_left (show 4*1037≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*1037) 374 scale≤1)
  refine verified_height_of_books (anchorUsed.trans loHeight) (to_.trans_le pastValid) lo hi
    (rough_bound loHeight (to_.trans_le pastValid)) (mark_bound anchorUsed loHeight (to_.trans_le pastValid))
    (runSpatialAt first) ((runSpatialAt_total first).trans paid) ?_ pairs
    (integer_margin_of_right to_ le_rfl le_rfl square positive)
  intro A i hn side inside lower
  exact runSpatialAt_sound hn side anchorUsed
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 loHeight)).trans lower) inside

theorem verified_after1038_height {n h : ℕ} (first : 1038≤h) (past : h<1048)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases before1039 : h<1039
  · refine verified_scaled_cell (first:=1038) (past:=1039) (S:=96274395550) (F:=396296776717)
      (by decide) first before1039 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1038_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4148≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1041 : h<1041
  · refine verified_scaled_cell (first:=1039) (past:=1041) (S:=74237707604) (F:=396296776717)
      (by decide) (le_of_not_gt before1039) before1041 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1039_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4148≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1043 : h<1043
  · refine verified_scaled_cell (first:=1041) (past:=1043) (S:=44142005204) (F:=396296776717)
      (by decide) (le_of_not_gt before1041) before1043 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1041_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4148≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1044 : h<1044
  · refine verified_scaled_cell (first:=1043) (past:=1044) (S:=26246993490) (F:=396296776717)
      (by decide) (le_of_not_gt before1043) before1044 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1043_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4148≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1046 : h<1046
  · refine verified_scaled_cell (first:=1044) (past:=1046) (S:=20239198839) (F:=423974940964)
      (by decide) (le_of_not_gt before1044) before1046 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1044_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4176≤4*h by omega)).trans raw
    exact refund1044 large left rawAt (by omega)
  by_cases before1047 : h<1047
  · refine verified_scaled_cell (first:=1046) (past:=1047) (S:=12034299792) (F:=423974940964)
      (by decide) (le_of_not_gt before1046) before1047 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1046_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4176≤4*h by omega)).trans raw
    exact refund1044 large left rawAt (by omega)
  refine verified_scaled_cell (first:=1047) (past:=1048) (S:=9279713798) (F:=436153533721)
      (by decide) (le_of_not_gt before1047) past (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1047_endpoint]; decide)
  intro A large left raw
  have rawAt := (Nat.pow_le_pow_right (by decide) (show 4188≤4*h by omega)).trans raw
  exact refund1047 large left rawAt (by omega)

theorem verified_through1048 {n : ℕ} (lo : 2^1037≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^1048) : HoldsAt n := by
  by_cases earlier : (n+1)^2-1<2^1038
  · exact verified lo earlier
  exact of_binary_height_cells (fun _ => verified_after1038_height) (le_of_not_gt earlier) hi

#print axioms runSpatialAt_sound
#print axioms scaled1038_endpoint
#print axioms scaled1039_endpoint
#print axioms scaled1041_endpoint
#print axioms scaled1043_endpoint
#print axioms scaled1044_endpoint
#print axioms scaled1046_endpoint
#print axioms scaled1047_endpoint
#print axioms verified_through1048

end OppermannP2.D9Terminal.H1037Wide
