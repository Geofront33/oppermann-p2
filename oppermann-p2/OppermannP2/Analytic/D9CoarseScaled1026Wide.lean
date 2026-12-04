import OppermannP2.Analytic.D9CoarseVerified1026Wide
import OppermannP2.Analytic.D9RunReceiptsHeight
import OppermannP2.Analytic.D9TerminalPairsBank374Deep

/-! Retime the checked 1026 run ledger and reuse the same aligned pair bank. -/

namespace OppermannP2.D9Terminal.H1026Wide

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

theorem verified_height_of_books {n h B T S F : ℕ} (first : 1026≤h) (last : h<1037)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (rough_bound : B ≤ scale-expandQuarter physical false (offset h))
    (top_bound : (∑ i∈Ico 486 507,markedBitWords (expandQuarter physical) (offset h) 374 2026 i) ≤ T)
    (space : ℕ→ℕ) (space_total : (∑ i∈Ico 93 486,space i) ≤ S)
    (space_sound : ∀ A i, 1999≤n → (A=n^2 ∨ A=n*(n+1)) → i∈Ico 93 486 →
      (2:ℕ)^(4*h) ≤ (n^2+2*n)^4 →
      |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 2026)| ≤
        value (space i)*halfTableVolume n 374)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*2026*halfTableVolume n 374 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (4*(h+1):ℕ) 2026 m)
    (margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 2026/scale:ℕ):ℤ) -
      ((8681565178701+S+T:ℕ):ℤ) - dyadicSquareDebit (4*h) 374 scale+F) :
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
    (J:=4*(h+1)) (z:=374) (Y:=2026) («width»:=28913) (offset:=offset h) (split:=486)
    (F:=F) (B:=B) (H:=8681565178701) (S:=S) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic space
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    rough_bound harmonic_exact.le space_total top_bound margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (374/4) ((2026-1)/4) := by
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

noncomputable def runSpatialAt (H i : ℕ) : ℕ := productWord (heightWord (H-1026)) (runSpatial i)

theorem runSpatialAt_sound {n A i H : ℕ} (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 1026≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 93 486) :
    |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 2026)| ≤
      value (runSpatialAt H i)*halfTableVolume n 374 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_height Registry1026Wide.checked Registry1026Wide.lookup physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))

theorem runSpatialAt_total (H : ℕ) :
    (∑ i∈Ico 93 486,runSpatialAt H i)≤productWord (heightWord (H-1026)) 122373918165+393 :=
  sum_height_words_le (Ico 93 486) runSpatial runSpatial_total.le

private def lowerTail : ℕ := packedLowerTail% physical,5148
private def upperTail : ℕ := packedUpperTail% physical,7093
private def roughAt (h : ℕ) : ℕ := roughRead lowerTail 5148 h
private def markAt (h : ℕ) : ℕ := topRead upperTail 7093 h 2026 486

private theorem rough_bound {first h : ℕ} (higher : first≤h) (past : h<1037) :
    roughAt first ≤ scale-expandQuarter physical false (offset h) := by
  have at_first := rough_eq (words:=physical) (tail:=lowerTail) (start:=5148) (h:=first)
    (by rfl) (by unfold offset; omega)
  apply at_first.ge.trans
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone higher) (by unfold offset; omega)) _

private theorem mark_bound {first h : ℕ} (known : 1026 ≤ first) (higher : first ≤ h) (past : h < 1037) :
    (∑ i∈Ico 486 507,markedBitWords (expandQuarter physical) (offset h) 374 2026 i) ≤ markAt first := by
  have concrete := top_le (words:=physical) (tail:=upperTail) (start:=7093) (h:=h) (z:=374) (Y:=2026) (split:=486)
    (by rfl) (by unfold offset; omega) (by decide)
  exact concrete.trans (topRead_le_at_left (words:=physical) (tail:=upperTail) (start:=7093)
    (first:=first) (h:=h) (Y:=2026) (split:=486) ordered_table (by rfl) higher
    (by unfold offset; omega) (by unfold offset; omega))

private theorem charge1033_chunk0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1033 4136 2026 166 i)=81407171672 := by
  decide +kernel

private theorem charge1033_prefix0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1033 4136 2026 166 i)=81407171672 :=
  charge1033_chunk0

private theorem charge1033_chunk1 :
    (∑ i∈Finset.Ico 2 4,shortPairRow 374 1033 4136 2026 166 i)=103129901109 := by
  decide +kernel

private theorem charge1033_prefix1 :
    (∑ i∈Finset.Ico 0 4,shortPairRow 374 1033 4136 2026 166 i)=184537072781 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1033 4136 2026 166) (by decide : 0 ≤ 2)
      (by decide : 2 ≤ 4),charge1033_prefix0,charge1033_chunk1]

private theorem charge1033_chunk2 :
    (∑ i∈Finset.Ico 4 6,shortPairRow 374 1033 4136 2026 166 i)=75784680278 := by
  decide +kernel

private theorem charge1033_prefix2 :
    (∑ i∈Finset.Ico 0 6,shortPairRow 374 1033 4136 2026 166 i)=260321753059 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1033 4136 2026 166) (by decide : 0 ≤ 4)
      (by decide : 4 ≤ 6),charge1033_prefix1,charge1033_chunk2]

private theorem charge1033_chunk3 :
    (∑ i∈Finset.Ico 6 8,shortPairRow 374 1033 4136 2026 166 i)=53533800256 := by
  decide +kernel

private theorem charge1033_prefix3 :
    (∑ i∈Finset.Ico 0 8,shortPairRow 374 1033 4136 2026 166 i)=313855553315 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1033 4136 2026 166) (by decide : 0 ≤ 6)
      (by decide : 6 ≤ 8),charge1033_prefix2,charge1033_chunk3]

private theorem charge1033_chunk4 :
    (∑ i∈Finset.Ico 8 10,shortPairRow 374 1033 4136 2026 166 i)=35767567703 := by
  decide +kernel

private theorem charge1033_prefix4 :
    (∑ i∈Finset.Ico 0 10,shortPairRow 374 1033 4136 2026 166 i)=349623121018 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1033 4136 2026 166) (by decide : 0 ≤ 8)
      (by decide : 8 ≤ 10),charge1033_prefix3,charge1033_chunk4]

private theorem charge1033_chunk5 :
    (∑ i∈Finset.Ico 10 12,shortPairRow 374 1033 4136 2026 166 i)=21993394953 := by
  decide +kernel

private theorem charge1033_prefix5 :
    (∑ i∈Finset.Ico 0 12,shortPairRow 374 1033 4136 2026 166 i)=371616515971 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1033 4136 2026 166) (by decide : 0 ≤ 10)
      (by decide : 10 ≤ 12),charge1033_prefix4,charge1033_chunk5]

private theorem charge1033_chunk6 :
    (∑ i∈Finset.Ico 12 14,shortPairRow 374 1033 4136 2026 166 i)=11816850699 := by
  decide +kernel

private theorem charge1033_prefix6 :
    (∑ i∈Finset.Ico 0 14,shortPairRow 374 1033 4136 2026 166 i)=383433366670 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1033 4136 2026 166) (by decide : 0 ≤ 12)
      (by decide : 12 ≤ 14),charge1033_prefix5,charge1033_chunk6]

private theorem charge1033_chunk7 :
    (∑ i∈Finset.Ico 14 16,shortPairRow 374 1033 4136 2026 166 i)=4927149732 := by
  decide +kernel

private theorem charge1033_prefix7 :
    (∑ i∈Finset.Ico 0 16,shortPairRow 374 1033 4136 2026 166 i)=388360516402 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1033 4136 2026 166) (by decide : 0 ≤ 14)
      (by decide : 14 ≤ 16),charge1033_prefix6,charge1033_chunk7]

private theorem charge1033_chunk8 :
    (∑ i∈Finset.Ico 16 18,shortPairRow 374 1033 4136 2026 166 i)=1086925671 := by
  decide +kernel

private theorem charge1033_prefix8 :
    (∑ i∈Finset.Ico 0 18,shortPairRow 374 1033 4136 2026 166 i)=389447442073 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1033 4136 2026 166) (by decide : 0 ≤ 16)
      (by decide : 16 ≤ 18),charge1033_prefix7,charge1033_chunk8]

private theorem charge1033_chunk9 :
    (∑ i∈Finset.Ico 18 20,shortPairRow 374 1033 4136 2026 166 i)=7937884 := by
  decide +kernel

private theorem charge1033_prefix9 :
    (∑ i∈Finset.Ico 0 20,shortPairRow 374 1033 4136 2026 166 i)=389455379957 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1033 4136 2026 166) (by decide : 0 ≤ 18)
      (by decide : 18 ≤ 20),charge1033_prefix8,charge1033_chunk9]

private theorem charge1033_chunk10 :
    (∑ i∈Finset.Ico 20 22,shortPairRow 374 1033 4136 2026 166 i)=0 := by
  decide +kernel

private theorem charge1033_prefix10 :
    (∑ i∈Finset.Ico 0 22,shortPairRow 374 1033 4136 2026 166 i)=389455379957 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1033 4136 2026 166) (by decide : 0 ≤ 20)
      (by decide : 20 ≤ 22),charge1033_prefix9,charge1033_chunk10]

private theorem charge1033 :
    389455379957 ≤ ∑ i∈range 22,shortPairRow 374 1033 4136 2026 166 i := by
  rw [←Nat.Ico_zero_eq_range]
  exact charge1033_prefix10.ge

private theorem refund1033 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^4132≤((n+1)^2-1)^4) (enough : 4136≤J) :
    (389455379957:ℝ)*2026*halfTableVolume n 374 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 2026 m := by
  apply shortPair_refund_read (h:=1033) (J₀:=4136) (rows:=22) (cols:=166) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge1033
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

private theorem charge1036_chunk0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1036 4148 2026 167 i)=83107882957 := by
  decide +kernel

private theorem charge1036_prefix0 :
    (∑ i∈Finset.Ico 0 2,shortPairRow 374 1036 4148 2026 167 i)=83107882957 :=
  charge1036_chunk0

private theorem charge1036_chunk1 :
    (∑ i∈Finset.Ico 2 4,shortPairRow 374 1036 4148 2026 167 i)=105514799266 := by
  decide +kernel

private theorem charge1036_prefix1 :
    (∑ i∈Finset.Ico 0 4,shortPairRow 374 1036 4148 2026 167 i)=188622682223 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1036 4148 2026 167) (by decide : 0 ≤ 2)
      (by decide : 2 ≤ 4),charge1036_prefix0,charge1036_chunk1]

private theorem charge1036_chunk2 :
    (∑ i∈Finset.Ico 4 6,shortPairRow 374 1036 4148 2026 167 i)=77795977866 := by
  decide +kernel

private theorem charge1036_prefix2 :
    (∑ i∈Finset.Ico 0 6,shortPairRow 374 1036 4148 2026 167 i)=266418660089 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1036 4148 2026 167) (by decide : 0 ≤ 4)
      (by decide : 4 ≤ 6),charge1036_prefix1,charge1036_chunk2]

private theorem charge1036_chunk3 :
    (∑ i∈Finset.Ico 6 8,shortPairRow 374 1036 4148 2026 167 i)=55201451920 := by
  decide +kernel

private theorem charge1036_prefix3 :
    (∑ i∈Finset.Ico 0 8,shortPairRow 374 1036 4148 2026 167 i)=321620112009 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1036 4148 2026 167) (by decide : 0 ≤ 6)
      (by decide : 6 ≤ 8),charge1036_prefix2,charge1036_chunk3]

private theorem charge1036_chunk4 :
    (∑ i∈Finset.Ico 8 10,shortPairRow 374 1036 4148 2026 167 i)=37116333786 := by
  decide +kernel

private theorem charge1036_prefix4 :
    (∑ i∈Finset.Ico 0 10,shortPairRow 374 1036 4148 2026 167 i)=358736445795 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1036 4148 2026 167) (by decide : 0 ≤ 8)
      (by decide : 8 ≤ 10),charge1036_prefix3,charge1036_chunk4]

private theorem charge1036_chunk5 :
    (∑ i∈Finset.Ico 10 12,shortPairRow 374 1036 4148 2026 167 i)=23043379883 := by
  decide +kernel

private theorem charge1036_prefix5 :
    (∑ i∈Finset.Ico 0 12,shortPairRow 374 1036 4148 2026 167 i)=381779825678 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1036 4148 2026 167) (by decide : 0 ≤ 10)
      (by decide : 10 ≤ 12),charge1036_prefix4,charge1036_chunk5]

private theorem charge1036_chunk6 :
    (∑ i∈Finset.Ico 12 14,shortPairRow 374 1036 4148 2026 167 i)=12583872242 := by
  decide +kernel

private theorem charge1036_prefix6 :
    (∑ i∈Finset.Ico 0 14,shortPairRow 374 1036 4148 2026 167 i)=394363697920 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1036 4148 2026 167) (by decide : 0 ≤ 12)
      (by decide : 12 ≤ 14),charge1036_prefix5,charge1036_chunk6]

private theorem charge1036_chunk7 :
    (∑ i∈Finset.Ico 14 16,shortPairRow 374 1036 4148 2026 167 i)=5422935110 := by
  decide +kernel

private theorem charge1036_prefix7 :
    (∑ i∈Finset.Ico 0 16,shortPairRow 374 1036 4148 2026 167 i)=399786633030 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1036 4148 2026 167) (by decide : 0 ≤ 14)
      (by decide : 14 ≤ 16),charge1036_prefix6,charge1036_chunk7]

private theorem charge1036_chunk8 :
    (∑ i∈Finset.Ico 16 18,shortPairRow 374 1036 4148 2026 167 i)=1319134390 := by
  decide +kernel

private theorem charge1036_prefix8 :
    (∑ i∈Finset.Ico 0 18,shortPairRow 374 1036 4148 2026 167 i)=401105767420 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1036 4148 2026 167) (by decide : 0 ≤ 16)
      (by decide : 16 ≤ 18),charge1036_prefix7,charge1036_chunk8]

private theorem charge1036_chunk9 :
    (∑ i∈Finset.Ico 18 20,shortPairRow 374 1036 4148 2026 167 i)=26441771 := by
  decide +kernel

private theorem charge1036_prefix9 :
    (∑ i∈Finset.Ico 0 20,shortPairRow 374 1036 4148 2026 167 i)=401132209191 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1036 4148 2026 167) (by decide : 0 ≤ 18)
      (by decide : 18 ≤ 20),charge1036_prefix8,charge1036_chunk9]

private theorem charge1036_chunk10 :
    (∑ i∈Finset.Ico 20 22,shortPairRow 374 1036 4148 2026 167 i)=0 := by
  decide +kernel

private theorem charge1036_prefix10 :
    (∑ i∈Finset.Ico 0 22,shortPairRow 374 1036 4148 2026 167 i)=401132209191 :=
  by rw [←sum_Ico_consecutive (shortPairRow 374 1036 4148 2026 167) (by decide : 0 ≤ 20)
      (by decide : 20 ≤ 22),charge1036_prefix9,charge1036_chunk10]

private theorem charge1036 :
    401132209191 ≤ ∑ i∈range 22,shortPairRow 374 1036 4148 2026 167 i := by
  rw [←Nat.Ico_zero_eq_range]
  exact charge1036_prefix10.ge

private theorem refund1036 {n A J : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^4144≤((n+1)^2-1)^4) (enough : 4148≤J) :
    (401132209191:ℝ)*2026*halfTableVolume n 374 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 2026 m := by
  apply shortPair_refund_read (h:=1036) (J₀:=4148) (rows:=22) (cols:=167) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge1036
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

theorem scaled1027_endpoint :
    (((roughAt 1027*initialWord (4*1029) 2026/scale:ℕ):ℤ) -
      ((8681565178701+94363191064+markAt 1027:ℕ):ℤ)-((1:ℕ):ℤ)+((363008329307:ℕ):ℤ)) =
       4762461622 := by decide +kernel

theorem scaled1029_endpoint :
    (((roughAt 1029*initialWord (4*1031) 2026/scale:ℕ):ℤ) -
      ((8681565178701+56108689264+markAt 1029:ℕ):ℤ)-((1:ℕ):ℤ)+((363008329307:ℕ):ℤ)) =
       12303111413 := by decide +kernel

theorem scaled1031_endpoint :
    (((roughAt 1031*initialWord (4*1033) 2026/scale:ℕ):ℤ) -
      ((8681565178701+33362426402+markAt 1031:ℕ):ℤ)-((1:ℕ):ℤ)+((363008329307:ℕ):ℤ)) =
       3998322409 := by decide +kernel

theorem scaled1033_endpoint :
    (((roughAt 1033*initialWord (4*1035) 2026/scale:ℕ):ℤ) -
      ((8681565178701+19837417585+markAt 1033:ℕ):ℤ)-((1:ℕ):ℤ)+((389455379957:ℕ):ℤ)) =
       12622800402 := by decide +kernel

theorem scaled1035_endpoint :
    (((roughAt 1035*initialWord (4*1036) 2026/scale:ℕ):ℤ) -
      ((8681565178701+11795399227+markAt 1035:ℕ):ℤ)-((1:ℕ):ℤ)+((389455379957:ℕ):ℤ)) =
       6424333320 := by decide +kernel

theorem scaled1036_endpoint :
    (((roughAt 1036*initialWord (4*1037) 2026/scale:ℕ):ℤ) -
      ((8681565178701+9095496279+markAt 1036:ℕ):ℤ)-((1:ℕ):ℤ)+((401132209191:ℕ):ℤ)) =
       4915499820 := by decide +kernel

private theorem verified_scaled_cell {n h first past S F : ℕ} (anchorUsed : 1026≤first)
    (loHeight : first≤h) (to_ : h<past) (pastValid : past≤1037)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (paid : productWord (heightWord (first-1026)) 122373918165+393 ≤ S)
    (pairs : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*2026*halfTableVolume n 374 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (4*(h+1):ℕ) 2026 m)
    (positive : (0:ℤ)<((roughAt first*initialWord (4*past) 2026/scale:ℕ):ℤ) -
      ((8681565178701+S+markAt first:ℕ):ℤ)-((1:ℕ):ℤ)+(F:ℤ)) : HoldsAt n := by
  have square := square_debit_le_at_left (show 4*1026≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*1026) 374 scale≤1)
  refine verified_height_of_books (anchorUsed.trans loHeight) (to_.trans_le pastValid) lo hi
    (rough_bound loHeight (to_.trans_le pastValid)) (mark_bound anchorUsed loHeight (to_.trans_le pastValid))
    (runSpatialAt first) ((runSpatialAt_total first).trans paid) ?_ pairs
    (integer_margin_of_right to_ le_rfl le_rfl square positive)
  intro A i hn side inside lower
  exact runSpatialAt_sound hn side anchorUsed
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 loHeight)).trans lower) inside

theorem verified_after1027_height {n h : ℕ} (first : 1027≤h) (past : h<1037)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases before1029 : h<1029
  · refine verified_scaled_cell (first:=1027) (past:=1029) (S:=94363191064) (F:=363008329307)
      (by decide) first before1029 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1027_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4104≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1031 : h<1031
  · refine verified_scaled_cell (first:=1029) (past:=1031) (S:=56108689264) (F:=363008329307)
      (by decide) (le_of_not_gt before1029) before1031 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1029_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4104≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1033 : h<1033
  · refine verified_scaled_cell (first:=1031) (past:=1033) (S:=33362426402) (F:=363008329307)
      (by decide) (le_of_not_gt before1031) before1033 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1031_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4104≤4*h by omega)).trans raw
    exact refund_read large left rawAt (by omega)
  by_cases before1035 : h<1035
  · refine verified_scaled_cell (first:=1033) (past:=1035) (S:=19837417585) (F:=389455379957)
      (by decide) (le_of_not_gt before1033) before1035 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1033_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4132≤4*h by omega)).trans raw
    exact refund1033 large left rawAt (by omega)
  by_cases before1036 : h<1036
  · refine verified_scaled_cell (first:=1035) (past:=1036) (S:=11795399227) (F:=389455379957)
      (by decide) (le_of_not_gt before1035) before1036 (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1035_endpoint]; decide)
    intro A large left raw
    have rawAt := (Nat.pow_le_pow_right (by decide) (show 4132≤4*h by omega)).trans raw
    exact refund1033 large left rawAt (by omega)
  refine verified_scaled_cell (first:=1036) (past:=1037) (S:=9095496279) (F:=401132209191)
      (by decide) (le_of_not_gt before1036) past (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled1036_endpoint]; decide)
  intro A large left raw
  have rawAt := (Nat.pow_le_pow_right (by decide) (show 4144≤4*h by omega)).trans raw
  exact refund1036 large left rawAt (by omega)

theorem verified_through1037 {n : ℕ} (lo : 2^1026≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^1037) : HoldsAt n := by
  by_cases earlier : (n+1)^2-1<2^1027
  · exact verified lo earlier
  exact of_binary_height_cells (fun _ => verified_after1027_height) (le_of_not_gt earlier) hi

#print axioms runSpatialAt_sound
#print axioms scaled1027_endpoint
#print axioms scaled1029_endpoint
#print axioms scaled1031_endpoint
#print axioms scaled1033_endpoint
#print axioms scaled1035_endpoint
#print axioms scaled1036_endpoint
#print axioms verified_through1037

end OppermannP2.D9Terminal.H1026Wide
