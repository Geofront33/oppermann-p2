import OppermannP2.Analytic.D9WeightedLedgerHeight628Sharp
import OppermannP2.Analytic.D9WeightedPairs628Sharp
import OppermannP2.HalfTableHighD3Monotone

/-! The same weighted ledger on physical endpoint panels. -/

namespace OppermannP2.D9Terminal.H628Sharp

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff264 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers628Sharp
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000
attribute [local irreducible] weightedSpatialAt

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=176) replay_checked

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2531) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2515≤first) (earlier : first≤a)
    (last : a<2531) :
    (∑ i∈Ico 287 308,markedBitWords (expandQuarter physical) (scoreOffset a) 264 1232 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7104) (first:=first) (h:=a)
      (Y:=1232) (split:=287) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private theorem rough2515_eq : rough 2515 = 8772285327610 := by decide +kernel
private theorem top2515_eq : top 2515 = 202045337886 := by decide +kernel

private theorem margin2515_left :
    1351000000 < quarterEnvelopeMargin 8772285327610 1232 2515 8177700895238
      202045337886 1 99902384411 112182761390 0 442 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2515_right :
    1351000000 < quarterEnvelopeMargin 8772285327610 1232 2515 8177700895238
      202045337886 1 99902384411 112182761390 0 442 (6:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2522_eq : rough 2522 = 8773204452459 := by decide +kernel
private theorem top2522_eq : top 2522 = 193734842684 := by decide +kernel

private theorem margin2522_left :
    1351000000 < quarterEnvelopeMargin 8773204452459 1232 2515 8177700895238
      193734842684 1 105088229637 112182761390 0 442 (7:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2522_right :
    1351000000 < quarterEnvelopeMargin 8773204452459 1232 2515 8177700895238
      193734842684 1 105088229637 112182761390 0 442 (11:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2527_eq : rough 2527 = 8773651310019 := by decide +kernel
private theorem top2527_eq : top 2527 = 189850772066 := by decide +kernel

private theorem margin2527_left :
    1351000000 < quarterEnvelopeMargin 8773651310019 1232 2515 8177700895238
      189850772066 1 107979208646 112182761390 0 442 (12:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2527_right :
    1351000000 < quarterEnvelopeMargin 8773651310019 1232 2515 8177700895238
      189850772066 1 107979208646 112182761390 0 442 (13:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2529_eq : rough 2529 = 8773871627596 := by decide +kernel
private theorem top2529_eq : top 2529 = 187973113556 := by decide +kernel

private theorem margin2529_left :
    1351000000 < quarterEnvelopeMargin 8773871627596 1232 2515 8177700895238
      187973113556 1 109363672015 112182761390 0 442 (14:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2529_right :
    1351000000 < quarterEnvelopeMargin 8773871627596 1232 2515 8177700895238
      187973113556 1 109363672015 112182761390 0 442 (14:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2530_eq : rough 2530 = 8774089895439 := by decide +kernel
private theorem top2530_eq : top 2530 = 186136191778 := by decide +kernel

private theorem margin2530_left :
    1351000000 < quarterEnvelopeMargin 8774089895439 1232 2515 8177700895238
      186136191778 1 110597630368 112182761390 0 442 (15:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2530_right :
    1351000000 < quarterEnvelopeMargin 8774089895439 1232 2515 8177700895238
      186136191778 1 110597630368 112182761390 0 442 (15:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2515≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2531)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1232*halfTableVolume n 264 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 264),
          halfTent n A m*refund (a+1:ℕ) 1232 m)
    (leftMargin : (1351000000:ℝ) < quarterEnvelopeMargin B 1232 2515 8177700895238
      T 1 F 112182761390 0 442 (first-2515:ℕ))
    (rightMargin : (1351000000:ℝ) < quarterEnvelopeMargin B 1232 2515 8177700895238
      T 1 F 112182761390 0 442 (past-1-2515:ℕ)) : HoldsAt n := by
  have last : a<2531 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2515≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2515 264 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1232) (anchor:=2515)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8177700895238) (late:=T) (squares:=1)
    (refund:=F) (slow:=112182761390) (fast:=0) (rounding:=442) (reserve:=1351000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal
    (by simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_mul,add_zero] using weightedSpatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<1351000000).trans margin
  have square_cast : (dyadicSquareDebit a 264 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1232/scale:ℕ):ℤ) -
      ((8177700895238+(∑ i∈Ico 66 287,weightedSpatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 264 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=264) (Y:=1232) («width»:=28913) (offset:=scoreOffset a) (split:=287)
    (F:=F) (B:=B) (H:=8177700895238) (S:=∑ i∈Ico 66 287,weightedSpatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (weightedSpatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (264/4) ((1232-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2515≤a) (last : a<2531)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2522 : a<2522
  · refine verified_panel (first:=2515) (past:=2522) (B:=8772285327610) (T:=202045337886) (F:=99902384411)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2515_eq top2515_eq ?_ margin2515_left margin2515_right
    intro A large one
    exact refund2515 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2515≤a)).trans lo) (by omega)
  by_cases before2527 : a<2527
  · refine verified_panel (first:=2522) (past:=2527) (B:=8773204452459) (T:=193734842684) (F:=105088229637)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2522_eq top2522_eq ?_ margin2522_left margin2522_right
    intro A large one
    exact refund2522 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2522≤a)).trans lo) (by omega)
  by_cases before2529 : a<2529
  · refine verified_panel (first:=2527) (past:=2529) (B:=8773651310019) (T:=189850772066) (F:=107979208646)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2527_eq top2527_eq ?_ margin2527_left margin2527_right
    intro A large one
    exact refund2527 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2527≤a)).trans lo) (by omega)
  by_cases before2530 : a<2530
  · refine verified_panel (first:=2529) (past:=2530) (B:=8773871627596) (T:=187973113556) (F:=109363672015)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2529_eq top2529_eq ?_ margin2529_left margin2529_right
    intro A large one
    exact refund2529 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2529≤a)).trans lo) (by omega)
  refine verified_panel (first:=2530) (past:=2531) (B:=8774089895439) (T:=186136191778) (F:=110597630368)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2530_eq top2530_eq ?_ margin2530_left margin2530_right
  intro A large one
  exact refund2530 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2530≤a)).trans lo) (by omega)

theorem weighted_verified_band {n : ℕ} (lo : 2^2515≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2531) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms weighted_verified_band

end OppermannP2.D9Terminal.H628Sharp
