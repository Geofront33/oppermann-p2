import OppermannP2.Analytic.D9RunTable810
import OppermannP2.Analytic.D9RunReceiptsHeight
import OppermannP2.Analytic.D9TerminalNumbers810
import OppermannP2.Analytic.D9TerminalPairs810
import OppermannP2.Analytic.D9HeightEnvelope
import OppermannP2.HalfTableHighD3Monotone

/-! A common marked ledger and one physical refund cover binary heights 810 through 816. -/

namespace OppermannP2.D9Terminal.H810

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.HighReadout
open HalfTable.Packed.TerminalCutoff333 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers810
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=245) (runQuarter4_join 7229 88 192 53 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first h : ℕ} (earlier : first≤h) (last : h<817) :
    rough first ≤ scale-expandQuarter physical false (offset h) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone earlier) (by unfold offset; omega)) _

private theorem marked_bound {first h : ℕ} (known : 810≤first) (earlier : first≤h)
    (last : h<817) :
    (∑ i∈Ico 379 400,markedBitWords (expandQuarter physical) (offset h) 333 1599 i) ≤ top first := by
  exact (top_checked last).trans
    (topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7105) (first:=first) (h:=h)
      (Y:=1599) (split:=379) ordered_table (by rfl) earlier (by unfold offset; omega)
      (by unfold offset; omega))

private noncomputable def spatialAt (H i : ℕ) : ℕ :=
  productWord (heightWord (H-810)) (runSpatial i)

private theorem spatialAt_sound {n A i H : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 810≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 83 379) :
    |halfTentRectangle n A (upperModuli 333 (level i)) (primesInBit anchor i) sieveSign (weight 1599)| ≤
      value (spatialAt H i)*halfTableVolume n 333 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_height Registry810.checked Registry810.lookup physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (H : ℕ) :
    (∑ i∈Ico 83 379,spatialAt H i) ≤ productWord (heightWord (H-810)) 130650000000+296 := by
  refine sum_height_words_le (Ico 83 379) runSpatial (runSpatial_total.le.trans ?_)
  decide

theorem endpoint810 :
    (((rough 810*initialWord (4*812) 1599/scale:ℕ):ℤ) -
      ((8321766932293+130650000296+top 810:ℕ):ℤ)-((1:ℕ):ℤ)+((111929807584:ℕ):ℤ)) =
      8317983361 := by decide +kernel

theorem endpoint812 :
    (((rough 812*initialWord (4*815) 1599/scale:ℕ):ℤ) -
      ((8321766932293+77684955084+top 812:ℕ):ℤ)-((1:ℕ):ℤ)+((111929807584:ℕ):ℤ)) =
      2674688004 := by decide +kernel

theorem endpoint815 :
    (((rough 815*initialWord (4*817) 1599/scale:ℕ):ℤ) -
      ((8321766932293+35618709115+top 815:ℕ):ℤ)-((1:ℕ):ℤ)+((111929807584:ℕ):ℤ)) =
      10578369472 := by decide +kernel

private theorem verified_segment {n h first past S : ℕ}
    (anchorUsed : 810≤first) (loHeight : first≤h) (endHeight : h<past) (pastValid : past≤817)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (paid : productWord (heightWord (first-810)) 130650000000+296 ≤ S)
    (positive : (0:ℤ)<((rough first*initialWord (4*past) 1599/scale:ℕ):ℤ) -
      ((8321766932293+S+top first:ℕ):ℤ)-((1:ℕ):ℤ)+((111929807584:ℕ):ℤ)) : HoldsAt n := by
  have last : h<817 := endHeight.trans_le pastValid
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n h).mp lo))
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have raw : 2^(4*h)≤((n+1)^2-1)^4 := (quarter_score_le_iff _ h).mpr lo
  have lower : 2^(4*h)≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(4*(h+1)) := by
    rw [←window_x,Nat.mul_comm 4 (h+1),pow_mul]
    exact Nat.pow_le_pow_left hi.le 4
  have square := square_debit_le_at_left (show 4*810≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*810) 333 scale≤1)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=4*h)
    (J:=4*(h+1)) (z:=333) (Y:=1599) («width»:=28913) (offset:=offset h) (split:=379)
    (F:=111929807584) (B:=rough first) (H:=8321766932293) (S:=S) (T:=top first)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic (spatialAt first)
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    (rough_bound loHeight last) harmonic_exact.le ((spatialAt_total first).trans paid)
    (marked_bound anchorUsed loHeight last)
    (integer_margin_of_right endHeight le_rfl le_rfl square positive)
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (333/4) ((1599-1)/4) := by
      obtain ⟨l,r⟩ := mem_Ico.mp inside
      exact mem_Icc.mpr ⟨l,by omega⟩
    have atFirst :=
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 loHeight)).trans lower
    exact D9Terminal.one_mark theta (by decide) (by decide) (by decide) inAll (level_fit i)
      snapshot_checked (spatialAt_sound hn side anchorUsed atFirst inside)
  · intro A hA
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have npos : 0<n := by omega
    have left : 1≤A := by
      rcases side with rfl|rfl
      · exact show 0<n^2 by positivity
      · exact show 0<n*(n+1) by positivity
    have height := (Nat.pow_le_pow_right (by decide) (show 3240≤4*h by omega)).trans raw
    exact refund_read large left height (by omega)

private theorem verified_height {n h : ℕ} (first : 810≤h) (last : h<817)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases before812 : h<812
  · exact verified_segment (first:=810) (past:=812) (S:=130650000296)
      le_rfl first before812 (by decide) lo hi (by decide +kernel) (by rw [endpoint810]; decide)
  by_cases before815 : h<815
  · exact verified_segment (first:=812) (past:=815) (S:=77684955084)
      (by decide) (le_of_not_gt before812) before815 (by decide) lo hi (by decide +kernel)
      (by rw [endpoint812]; decide)
  exact verified_segment (first:=815) (past:=817) (S:=35618709115)
    (by decide) (le_of_not_gt before815) last le_rfl lo hi (by decide +kernel)
    (by rw [endpoint815]; decide)

theorem verified {n : ℕ} (lo : 2^810≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^817) : HoldsAt n :=
  of_binary_height_cells (fun _ => verified_height) lo hi

#print axioms endpoint810
#print axioms endpoint812
#print axioms endpoint815
#print axioms verified

end OppermannP2.D9Terminal.H810
