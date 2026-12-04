import OppermannP2.Analytic.D9WeightedLedgerHeight612Sharp
import OppermannP2.Analytic.D9WeightedPairs612Sharp
import OppermannP2.HalfTableHighD3Monotone

/-! The same weighted ledger on physical endpoint panels. -/

namespace OppermannP2.D9Terminal.H612Sharp

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff256 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers612Sharp
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000
attribute [local irreducible] weightedSpatialAt

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=168) replay_checked

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2458) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2448≤first) (earlier : first≤a)
    (last : a<2458) :
    (∑ i∈Ico 279 300,markedBitWords (expandQuarter physical) (scoreOffset a) 256 1197 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7109) (first:=first) (h:=a)
      (Y:=1197) (split:=279) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private theorem rough2448_eq : rough 2448 = 8773645415968 := by decide +kernel
private theorem top2448_eq : top 2448 = 192186790301 := by decide +kernel

private theorem margin2448_left :
    150000000 < quarterEnvelopeMargin 8773645415968 1197 2448 8169948331581
      192186790301 1 106897429165 114399275680 0 430 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2448_right :
    150000000 < quarterEnvelopeMargin 8773645415968 1197 2448 8169948331581
      192186790301 1 106897429165 114399275680 0 430 (1:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2450_eq : rough 2450 = 8773872616203 := by decide +kernel
private theorem top2450_eq : top 2450 = 190158707759 := by decide +kernel

private theorem margin2450_left :
    150000000 < quarterEnvelopeMargin 8773872616203 1197 2448 8169948331581
      190158707759 1 108313439647 114399275680 0 430 (2:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2450_right :
    150000000 < quarterEnvelopeMargin 8773872616203 1197 2448 8169948331581
      190158707759 1 108313439647 114399275680 0 430 (3:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2452_eq : rough 2452 = 8774097637225 := by decide +kernel
private theorem top2452_eq : top 2452 = 188175991394 := by decide +kernel

private theorem margin2452_left :
    150000000 < quarterEnvelopeMargin 8774097637225 1197 2448 8169948331581
      188175991394 1 109741105317 114399275680 0 430 (4:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2452_right :
    150000000 < quarterEnvelopeMargin 8774097637225 1197 2448 8169948331581
      188175991394 1 109741105317 114399275680 0 430 (5:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2454_eq : rough 2454 = 8774320498844 := by decide +kernel
private theorem top2454_eq : top 2454 = 186237684875 := by decide +kernel

private theorem margin2454_left :
    150000000 < quarterEnvelopeMargin 8774320498844 1197 2448 8169948331581
      186237684875 1 111180426148 114399275680 0 430 (6:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2454_right :
    150000000 < quarterEnvelopeMargin 8774320498844 1197 2448 8169948331581
      186237684875 1 111180426148 114399275680 0 430 (7:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2456_eq : rough 2456 = 8774541220713 := by decide +kernel
private theorem top2456_eq : top 2456 = 184343162835 := by decide +kernel

private theorem margin2456_left :
    150000000 < quarterEnvelopeMargin 8774541220713 1197 2448 8169948331581
      184343162835 1 112631490485 114399275680 0 430 (8:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2456_right :
    150000000 < quarterEnvelopeMargin 8774541220713 1197 2448 8169948331581
      184343162835 1 112631490485 114399275680 0 430 (8:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2457_eq : rough 2457 = 8774541220713 := by decide +kernel
private theorem top2457_eq : top 2457 = 184343162835 := by decide +kernel

private theorem margin2457_left :
    150000000 < quarterEnvelopeMargin 8774541220713 1197 2448 8169948331581
      184343162835 1 112801294096 114399275680 0 430 (9:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2457_right :
    150000000 < quarterEnvelopeMargin 8774541220713 1197 2448 8169948331581
      184343162835 1 112801294096 114399275680 0 430 (9:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2448≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2458)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1197*halfTableVolume n 256 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 256),
          halfTent n A m*refund (a+1:ℕ) 1197 m)
    (leftMargin : (150000000:ℝ) < quarterEnvelopeMargin B 1197 2448 8169948331581
      T 1 F 114399275680 0 430 (first-2448:ℕ))
    (rightMargin : (150000000:ℝ) < quarterEnvelopeMargin B 1197 2448 8169948331581
      T 1 F 114399275680 0 430 (past-1-2448:ℕ)) : HoldsAt n := by
  have last : a<2458 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2448≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2448 256 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1197) (anchor:=2448)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8169948331581) (late:=T) (squares:=1)
    (refund:=F) (slow:=114399275680) (fast:=0) (rounding:=430) (reserve:=150000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal
    (by simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_mul,add_zero] using weightedSpatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<150000000).trans margin
  have square_cast : (dyadicSquareDebit a 256 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1197/scale:ℕ):ℤ) -
      ((8169948331581+(∑ i∈Ico 64 279,weightedSpatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 256 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=256) (Y:=1197) («width»:=28913) (offset:=scoreOffset a) (split:=279)
    (F:=F) (B:=B) (H:=8169948331581) (S:=∑ i∈Ico 64 279,weightedSpatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (weightedSpatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (256/4) ((1197-1)/4) := by
      obtain ⟨l,r⟩ := mem_Ico.mp inside
      exact mem_Icc.mpr ⟨l,by omega⟩
    exact D9Terminal.one_mark theta (by decide) (by decide) (by decide) inAll (level_fit i)
      snapshot_checked (weightedSpatialAt_sound hn side (anchorUsed.trans loHeight) lower inside)
  · intro A hA
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have npos : 0<n := by omega
    have left : 1≤A := by
      rcases side with rfl|rfl
      · exact show 0<n^2 by positivity
      · exact show 0<n*(n+1) by positivity
    exact credit A large left

private theorem verified_score_cell {n a : ℕ} (first : 2448≤a) (last : a<2458)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2450 : a<2450
  · refine verified_panel (first:=2448) (past:=2450) (B:=8773645415968) (T:=192186790301) (F:=106897429165)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2448_eq top2448_eq ?_ margin2448_left margin2448_right
    intro A large one
    exact refund2448 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2448≤a)).trans lo) (by omega)
  by_cases before2452 : a<2452
  · refine verified_panel (first:=2450) (past:=2452) (B:=8773872616203) (T:=190158707759) (F:=108313439647)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2450_eq top2450_eq ?_ margin2450_left margin2450_right
    intro A large one
    exact refund2450 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2450≤a)).trans lo) (by omega)
  by_cases before2454 : a<2454
  · refine verified_panel (first:=2452) (past:=2454) (B:=8774097637225) (T:=188175991394) (F:=109741105317)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2452_eq top2452_eq ?_ margin2452_left margin2452_right
    intro A large one
    exact refund2452 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2452≤a)).trans lo) (by omega)
  by_cases before2456 : a<2456
  · refine verified_panel (first:=2454) (past:=2456) (B:=8774320498844) (T:=186237684875) (F:=111180426148)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2454_eq top2454_eq ?_ margin2454_left margin2454_right
    intro A large one
    exact refund2454 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2454≤a)).trans lo) (by omega)
  by_cases before2457 : a<2457
  · refine verified_panel (first:=2456) (past:=2457) (B:=8774541220713) (T:=184343162835) (F:=112631490485)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2456_eq top2456_eq ?_ margin2456_left margin2456_right
    intro A large one
    exact refund2456 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2456≤a)).trans lo) (by omega)
  refine verified_panel (first:=2457) (past:=2458) (B:=8774541220713) (T:=184343162835) (F:=112801294096)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2457_eq top2457_eq ?_ margin2457_left margin2457_right
  intro A large one
  exact refund2457 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2457≤a)).trans lo) (by omega)

theorem weighted_verified_band {n : ℕ} (lo : 2^2448≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2458) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms weighted_verified_band

end OppermannP2.D9Terminal.H612Sharp
