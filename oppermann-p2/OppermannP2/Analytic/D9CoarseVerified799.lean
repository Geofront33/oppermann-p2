import OppermannP2.Analytic.D9RunTable799
import OppermannP2.Analytic.D9RunReceiptsHeight
import OppermannP2.Analytic.D9TerminalNumbers799
import OppermannP2.Analytic.D9TerminalPairs799
import OppermannP2.Analytic.D9HeightEnvelope
import OppermannP2.HalfTableHighD3Monotone

/-! One marked ledger and two refund readouts cover binary heights 799 through 808. -/

namespace OppermannP2.D9Terminal.H799

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.HighReadout
open HalfTable.Packed.TerminalCutoff333 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers799
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=245) (runQuarter4_join 7229 88 192 53 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first h : ℕ} (earlier : first≤h) (last : h<809) :
    rough first ≤ scale-expandQuarter physical false (offset h) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone earlier) (by unfold offset; omega)) _

private theorem marked_bound {first h : ℕ} (known : 799≤first) (earlier : first≤h)
    (last : h<809) :
    (∑ i∈Ico 371 392,markedBitWords (expandQuarter physical) (offset h) 333 1567 i) ≤ top first := by
  exact (top_checked last).trans
    (topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7089) (first:=first) (h:=h)
      (Y:=1567) (split:=371) ordered_table (by rfl) earlier (by unfold offset; omega)
      (by unfold offset; omega))

private noncomputable def spatialAt (H i : ℕ) : ℕ :=
  productWord (heightWord (H-799)) (runSpatial i)

private theorem spatialAt_sound {n A i H : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 799≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 83 371) :
    |halfTentRectangle n A (upperModuli 333 (level i)) (primesInBit anchor i) sieveSign (weight 1567)| ≤
      value (spatialAt H i)*halfTableVolume n 333 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_height Registry799.checked Registry799.lookup physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (H : ℕ) :
    (∑ i∈Ico 83 371,spatialAt H i) ≤ productWord (heightWord (H-799)) 178300000000+288 := by
  refine sum_height_words_le (Ico 83 371) runSpatial (runSpatial_total.le.trans ?_)
  decide

theorem endpoint799 :
    (((rough 799*initialWord (4*800) 1567/scale:ℕ):ℤ) -
      ((8168632947829+178300000288+top 799:ℕ):ℤ)-((1:ℕ):ℤ)+((93035870044:ℕ):ℤ)) =
      6074769823 := by decide +kernel

theorem endpoint800 :
    (((rough 800*initialWord (4*802) 1567/scale:ℕ):ℤ) -
      ((8168632947829+137488095374+top 800:ℕ):ℤ)-((1:ℕ):ℤ)+((93035870044:ℕ):ℤ)) =
      5264248507 := by decide +kernel

theorem endpoint802 :
    (((rough 802*initialWord (4*804) 1567/scale:ℕ):ℤ) -
      ((8168632947829+81750910740+top 802:ℕ):ℤ)-((1:ℕ):ℤ)+((93035870044:ℕ):ℤ)) =
      22169462966 := by decide +kernel

theorem endpoint804 :
    (((rough 804*initialWord (4*806) 1567/scale:ℕ):ℤ) -
      ((8168632947829+48609382472+top 804:ℕ):ℤ)-((1:ℕ):ℤ)+((93035870044:ℕ):ℤ)) =
      16027539385 := by decide +kernel

theorem endpoint806 :
    (((rough 806*initialWord (4*808) 1567/scale:ℕ):ℤ) -
      ((8168632947829+28903311863+top 806:ℕ):ℤ)-((1:ℕ):ℤ)+((107539215220:ℕ):ℤ)) =
      10563547997 := by decide +kernel

theorem endpoint808 :
    (((rough 808*initialWord (4*809) 1567/scale:ℕ):ℤ) -
      ((8168632947829+17186012174+top 808:ℕ):ℤ)-((1:ℕ):ℤ)+((107539215220:ℕ):ℤ)) =
      4663453310 := by decide +kernel

private theorem verified_segment {n h first past S F : ℕ}
    (anchorUsed : 799≤first) (loHeight : first≤h) (endHeight : h<past) (pastValid : past≤809)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (paid : productWord (heightWord (first-799)) 178300000000+288 ≤ S)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1567*halfTableVolume n 333 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 333),
          halfTent n A m*refund (4*(h+1):ℕ) 1567 m)
    (positive : (0:ℤ)<((rough first*initialWord (4*past) 1567/scale:ℕ):ℤ) -
      ((8168632947829+S+top first:ℕ):ℤ)-((1:ℕ):ℤ)+(F:ℤ)) : HoldsAt n := by
  have last : h<809 := endHeight.trans_le pastValid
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
  have square := square_debit_le_at_left (show 4*799≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*799) 333 scale≤1)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=4*h)
    (J:=4*(h+1)) (z:=333) (Y:=1567) («width»:=28913) (offset:=offset h) (split:=371)
    (F:=F) (B:=rough first) (H:=8168632947829) (S:=S) (T:=top first)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic (spatialAt first)
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    (rough_bound loHeight last) harmonic_exact.le ((spatialAt_total first).trans paid)
    (marked_bound anchorUsed loHeight last)
    (integer_margin_of_right endHeight le_rfl le_rfl square positive)
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (333/4) ((1567-1)/4) := by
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

private theorem first_refund {n A h : ℕ} (earlier : 799≤h) (hn : 2^48≤n) (hA : 1≤A)
    (raw : (2:ℕ)^(4*h)≤((n+1)^2-1)^4) :
    (93035870044:ℝ)*1567*halfTableVolume n 333 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 333),
        halfTent n A m*refund (4*(h+1):ℕ) 1567 m :=
  refund799 hn hA ((Nat.pow_le_pow_right (by decide) (show 3196≤4*h by omega)).trans raw)
    (by omega)

private theorem later_refund {n A h : ℕ} (earlier : 806≤h) (hn : 2^48≤n) (hA : 1≤A)
    (raw : (2:ℕ)^(4*h)≤((n+1)^2-1)^4) :
    (107539215220:ℝ)*1567*halfTableVolume n 333 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 333),
        halfTent n A m*refund (4*(h+1):ℕ) 1567 m :=
  refund806 hn hA ((Nat.pow_le_pow_right (by decide) (show 3224≤4*h by omega)).trans raw)
    (by omega)

private theorem verified_height {n h : ℕ} (first : 799≤h) (last : h<809)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases before800 : h<800
  · exact verified_segment (first:=799) (past:=800) (S:=178300000288) (F:=93035870044)
      le_rfl first before800 (by decide) lo hi (by decide +kernel)
      (fun _ large left raw => first_refund first large left raw)
      (by rw [endpoint799]; decide)
  by_cases before802 : h<802
  · exact verified_segment (first:=800) (past:=802) (S:=137488095374) (F:=93035870044)
      (by decide) (le_of_not_gt before800) before802 (by decide) lo hi (by decide +kernel)
      (fun _ large left raw => first_refund first large left raw)
      (by rw [endpoint800]; decide)
  by_cases before804 : h<804
  · exact verified_segment (first:=802) (past:=804) (S:=81750910740) (F:=93035870044)
      (by decide) (le_of_not_gt before802) before804 (by decide) lo hi (by decide +kernel)
      (fun _ large left raw => first_refund first large left raw)
      (by rw [endpoint802]; decide)
  by_cases before806 : h<806
  · exact verified_segment (first:=804) (past:=806) (S:=48609382472) (F:=93035870044)
      (by decide) (le_of_not_gt before804) before806 (by decide) lo hi (by decide +kernel)
      (fun _ large left raw => first_refund first large left raw)
      (by rw [endpoint804]; decide)
  by_cases before808 : h<808
  · exact verified_segment (first:=806) (past:=808) (S:=28903311863) (F:=107539215220)
      (by decide) (le_of_not_gt before806) before808 (by decide) lo hi (by decide +kernel)
      (fun _ large left raw => later_refund (le_of_not_gt before806) large left raw)
      (by rw [endpoint806]; decide)
  exact verified_segment (first:=808) (past:=809) (S:=17186012174) (F:=107539215220)
    (by decide) (le_of_not_gt before808) last le_rfl lo hi (by decide +kernel)
    (fun _ large left raw => later_refund (le_of_not_gt before806) large left raw)
    (by rw [endpoint808]; decide)

theorem verified {n : ℕ} (lo : 2^799≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^809) : HoldsAt n :=
  of_binary_height_cells (fun _ => verified_height) lo hi

#print axioms endpoint799
#print axioms endpoint800
#print axioms endpoint802
#print axioms endpoint804
#print axioms endpoint806
#print axioms endpoint808
#print axioms verified

end OppermannP2.D9Terminal.H799
