import OppermannP2.Analytic.D9RunTable789
import OppermannP2.Analytic.D9RunReceiptsHeight
import OppermannP2.Analytic.D9TerminalNumbers789
import OppermannP2.Analytic.D9TerminalPairs789
import OppermannP2.Analytic.D9HeightEnvelope
import OppermannP2.HalfTableHighD3Monotone

/-! One marked ledger and two refund readouts cover binary heights 789 through 798. -/

namespace OppermannP2.D9Terminal.H789

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.HighReadout
open HalfTable.Packed.TerminalCutoff333 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers789
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=245) (runQuarter4_join 7229 88 192 53 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first h : ℕ} (earlier : first≤h) (last : h<799) :
    rough first ≤ scale-expandQuarter physical false (offset h) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone earlier) (by unfold offset; omega)) _

private theorem marked_bound {first h : ℕ} (known : 789≤first) (earlier : first≤h)
    (last : h<799) :
    (∑ i∈Ico 367 388,markedBitWords (expandQuarter physical) (offset h) 333 1551 i) ≤ top first := by
  exact (top_checked last).trans
    (topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7093) (first:=first) (h:=h)
      (Y:=1551) (split:=367) ordered_table (by rfl) earlier (by unfold offset; omega)
      (by unfold offset; omega))

private noncomputable def spatialAt (H i : ℕ) : ℕ :=
  productWord (heightWord (H-789)) (runSpatial i)

private theorem spatialAt_sound {n A i H : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 789≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 83 367) :
    |halfTentRectangle n A (upperModuli 333 (level i)) (primesInBit anchor i) sieveSign (weight 1551)| ≤
      value (spatialAt H i)*halfTableVolume n 333 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_height Registry789.checked Registry789.lookup physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (H : ℕ) :
    (∑ i∈Ico 83 367,spatialAt H i) ≤ productWord (heightWord (H-789)) 158500000000+284 := by
  refine sum_height_words_le (Ico 83 367) runSpatial (runSpatial_total.le.trans ?_)
  decide

theorem endpoint789 :
    (((rough 789*initialWord (4*790) 1551/scale:ℕ):ℤ) -
      ((8189219062761+158500000284+top 789:ℕ):ℤ)-((1:ℕ):ℤ)+((78290662862:ℕ):ℤ)) =
      19084915531 := by decide +kernel

theorem endpoint790 :
    (((rough 790*initialWord (4*792) 1551/scale:ℕ):ℤ) -
      ((8189219062761+122220208198+top 790:ℕ):ℤ)-((1:ℕ):ℤ)+((78290662862:ℕ):ℤ)) =
      13686873570 := by decide +kernel

theorem endpoint792 :
    (((rough 792*initialWord (4*795) 1551/scale:ℕ):ℤ) -
      ((8189219062761+72672570708+top 792:ℕ):ℤ)-((1:ℕ):ℤ)+((78290662862:ℕ):ℤ)) =
      2057954827 := by decide +kernel

theorem endpoint795 :
    (((rough 795*initialWord (4*797) 1551/scale:ℕ):ℤ) -
      ((8189219062761+33320520739+top 795:ℕ):ℤ)-((1:ℕ):ℤ)+((78290662862:ℕ):ℤ)) =
      5223111989 := by decide +kernel

theorem endpoint797 :
    (((rough 797*initialWord (4*798) 1551/scale:ℕ):ℤ) -
      ((8189219062761+19812500284+top 797:ℕ):ℤ)-((1:ℕ):ℤ)+((78290662862:ℕ):ℤ)) =
      1600196145 := by decide +kernel

theorem endpoint798 :
    (((rough 798*initialWord (4*799) 1551/scale:ℕ):ℤ) -
      ((8189219062761+15277526274+top 798:ℕ):ℤ)-((1:ℕ):ℤ)+((95480582183:ℕ):ℤ)) =
      3303922003 := by decide +kernel

private theorem verified_segment {n h first past S F : ℕ}
    (anchorUsed : 789≤first) (loHeight : first≤h) (endHeight : h<past) (pastValid : past≤799)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (paid : productWord (heightWord (first-789)) 158500000000+284 ≤ S)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1551*halfTableVolume n 333 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 333),
          halfTent n A m*refund (4*(h+1):ℕ) 1551 m)
    (positive : (0:ℤ)<((rough first*initialWord (4*past) 1551/scale:ℕ):ℤ) -
      ((8189219062761+S+top first:ℕ):ℤ)-((1:ℕ):ℤ)+(F:ℤ)) : HoldsAt n := by
  have last : h<799 := endHeight.trans_le pastValid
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
  have square := square_debit_le_at_left (show 4*789≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*789) 333 scale≤1)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=4*h)
    (J:=4*(h+1)) (z:=333) (Y:=1551) («width»:=28913) (offset:=offset h) (split:=367)
    (F:=F) (B:=rough first) (H:=8189219062761) (S:=S) (T:=top first)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic (spatialAt first)
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    (rough_bound loHeight last) harmonic_exact.le ((spatialAt_total first).trans paid)
    (marked_bound anchorUsed loHeight last)
    (integer_margin_of_right endHeight le_rfl le_rfl square positive)
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (333/4) ((1551-1)/4) := by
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
    exact credit A large left raw

private theorem first_refund {n A h : ℕ} (earlier : 789≤h) (hn : 2^48≤n) (hA : 1≤A)
    (raw : (2:ℕ)^(4*h)≤((n+1)^2-1)^4) :
    (78290662862:ℝ)*1551*halfTableVolume n 333 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 333),
        halfTent n A m*refund (4*(h+1):ℕ) 1551 m :=
  refund789 hn hA ((Nat.pow_le_pow_right (by decide) (show 3156≤4*h by omega)).trans raw)
    (by omega)

private theorem later_refund {n A h : ℕ} (earlier : 798≤h) (hn : 2^48≤n) (hA : 1≤A)
    (raw : (2:ℕ)^(4*h)≤((n+1)^2-1)^4) :
    (95480582183:ℝ)*1551*halfTableVolume n 333 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 333),
        halfTent n A m*refund (4*(h+1):ℕ) 1551 m :=
  refund798 hn hA ((Nat.pow_le_pow_right (by decide) (show 3192≤4*h by omega)).trans raw)
    (by omega)

private theorem verified_height {n h : ℕ} (first : 789≤h) (last : h<799)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases before790 : h<790
  · exact verified_segment (first:=789) (past:=790) (S:=158500000284) (F:=78290662862)
      (by decide) (by omega) (by omega) (by decide) lo hi (by decide +kernel)
      (fun _ large left raw => first_refund first large left raw) (by rw [endpoint789]; decide)
  by_cases before792 : h<792
  · exact verified_segment (first:=790) (past:=792) (S:=122220208198) (F:=78290662862)
      (by decide) (by omega) (by omega) (by decide) lo hi (by decide +kernel)
      (fun _ large left raw => first_refund first large left raw) (by rw [endpoint790]; decide)
  by_cases before795 : h<795
  · exact verified_segment (first:=792) (past:=795) (S:=72672570708) (F:=78290662862)
      (by decide) (by omega) (by omega) (by decide) lo hi (by decide +kernel)
      (fun _ large left raw => first_refund first large left raw) (by rw [endpoint792]; decide)
  by_cases before797 : h<797
  · exact verified_segment (first:=795) (past:=797) (S:=33320520739) (F:=78290662862)
      (by decide) (by omega) (by omega) (by decide) lo hi (by decide +kernel)
      (fun _ large left raw => first_refund first large left raw) (by rw [endpoint795]; decide)
  by_cases before798 : h<798
  · exact verified_segment (first:=797) (past:=798) (S:=19812500284) (F:=78290662862)
      (by decide) (by omega) (by omega) (by decide) lo hi (by decide +kernel)
      (fun _ large left raw => first_refund first large left raw) (by rw [endpoint797]; decide)
  exact verified_segment (first:=798) (past:=799) (S:=15277526274) (F:=95480582183)
    (by decide) (by omega) (by omega) (by decide) lo hi (by decide +kernel)
    (fun _ large left raw => later_refund (by omega) large left raw) (by rw [endpoint798]; decide)

theorem verified {n : ℕ} (lo : 2^789≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^799) : HoldsAt n :=
  of_binary_height_cells (fun _ => verified_height) lo hi

#print axioms endpoint789
#print axioms endpoint790
#print axioms endpoint792
#print axioms endpoint795
#print axioms endpoint797
#print axioms endpoint798
#print axioms verified

end OppermannP2.D9Terminal.H789
