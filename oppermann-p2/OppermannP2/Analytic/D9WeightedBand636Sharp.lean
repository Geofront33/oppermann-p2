import OppermannP2.Analytic.D9WeightedLedgerHeight636Sharp
import OppermannP2.Analytic.D9WeightedPairs636Sharp
import OppermannP2.HalfTableHighD3Monotone

/-! The same weighted ledger on physical endpoint panels. -/

namespace OppermannP2.D9Terminal.H636Sharp

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff264 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers636Sharp
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000
attribute [local irreducible] weightedSpatialAt

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=176) replay_checked

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2555) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2546≤first) (earlier : first≤a)
    (last : a<2555) :
    (∑ i∈Ico 290 311,markedBitWords (expandQuarter physical) (scoreOffset a) 264 1243 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7104) (first:=first) (h:=a)
      (Y:=1243) (split:=290) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private theorem rough2546_eq : rough 2546 = 8775764383652 := by decide +kernel
private theorem top2546_eq : top 2546 = 184801864698 := by decide +kernel

private theorem margin2546_left :
    1130000000 < quarterEnvelopeMargin 8775764383652 1243 2546 8175464671671
      184801864698 1 119158612251 100658007870 0 448 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2546_right :
    1130000000 < quarterEnvelopeMargin 8775764383652 1243 2546 8175464671671
      184801864698 1 119158612251 100658007870 0 448 (1:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2548_eq : rough 2548 = 8775964998727 := by decide +kernel
private theorem top2548_eq : top 2548 = 182941608660 := by decide +kernel

private theorem margin2548_left :
    1130000000 < quarterEnvelopeMargin 8775964998727 1243 2546 8175464671671
      182941608660 1 120620948917 100658007870 0 448 (2:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2548_right :
    1130000000 < quarterEnvelopeMargin 8775964998727 1243 2546 8175464671671
      182941608660 1 120620948917 100658007870 0 448 (3:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2550_eq : rough 2550 = 8776163737973 := by decide +kernel
private theorem top2550_eq : top 2550 = 181122778838 := by decide +kernel

private theorem margin2550_left :
    1130000000 < quarterEnvelopeMargin 8776163737973 1243 2546 8175464671671
      181122778838 1 122094366514 100658007870 0 448 (4:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2550_right :
    1130000000 < quarterEnvelopeMargin 8776163737973 1243 2546 8175464671671
      181122778838 1 122094366514 100658007870 0 448 (5:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2552_eq : rough 2552 = 8776360617957 := by decide +kernel
private theorem top2552_eq : top 2552 = 179343663872 := by decide +kernel

private theorem margin2552_left :
    1130000000 < quarterEnvelopeMargin 8776360617957 1243 2546 8175464671671
      179343663872 1 123578942779 100658007870 0 448 (6:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2552_right :
    1130000000 < quarterEnvelopeMargin 8776360617957 1243 2546 8175464671671
      179343663872 1 123578942779 100658007870 0 448 (7:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2554_eq : rough 2554 = 8776555655193 := by decide +kernel
private theorem top2554_eq : top 2554 = 177602981580 := by decide +kernel

private theorem margin2554_left :
    1130000000 < quarterEnvelopeMargin 8776555655193 1243 2546 8175464671671
      177602981580 1 125074743157 100658007870 0 448 (8:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2554_right :
    1130000000 < quarterEnvelopeMargin 8776555655193 1243 2546 8175464671671
      177602981580 1 125074743157 100658007870 0 448 (8:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2546≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2555)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1243*halfTableVolume n 264 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 264),
          halfTent n A m*refund (a+1:ℕ) 1243 m)
    (leftMargin : (1130000000:ℝ) < quarterEnvelopeMargin B 1243 2546 8175464671671
      T 1 F 100658007870 0 448 (first-2546:ℕ))
    (rightMargin : (1130000000:ℝ) < quarterEnvelopeMargin B 1243 2546 8175464671671
      T 1 F 100658007870 0 448 (past-1-2546:ℕ)) : HoldsAt n := by
  have last : a<2555 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2546≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2546 264 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1243) (anchor:=2546)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8175464671671) (late:=T) (squares:=1)
    (refund:=F) (slow:=100658007870) (fast:=0) (rounding:=448) (reserve:=1130000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal
    (by simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_mul,add_zero] using weightedSpatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<1130000000).trans margin
  have square_cast : (dyadicSquareDebit a 264 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1243/scale:ℕ):ℤ) -
      ((8175464671671+(∑ i∈Ico 66 290,weightedSpatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 264 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=264) (Y:=1243) («width»:=28913) (offset:=scoreOffset a) (split:=290)
    (F:=F) (B:=B) (H:=8175464671671) (S:=∑ i∈Ico 66 290,weightedSpatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (weightedSpatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (264/4) ((1243-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2546≤a) (last : a<2555)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2548 : a<2548
  · refine verified_panel (first:=2546) (past:=2548) (B:=8775764383652) (T:=184801864698) (F:=119158612251)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2546_eq top2546_eq ?_ margin2546_left margin2546_right
    intro A large one
    exact refund2546 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2546≤a)).trans lo) (by omega)
  by_cases before2550 : a<2550
  · refine verified_panel (first:=2548) (past:=2550) (B:=8775964998727) (T:=182941608660) (F:=120620948917)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2548_eq top2548_eq ?_ margin2548_left margin2548_right
    intro A large one
    exact refund2548 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2548≤a)).trans lo) (by omega)
  by_cases before2552 : a<2552
  · refine verified_panel (first:=2550) (past:=2552) (B:=8776163737973) (T:=181122778838) (F:=122094366514)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2550_eq top2550_eq ?_ margin2550_left margin2550_right
    intro A large one
    exact refund2550 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2550≤a)).trans lo) (by omega)
  by_cases before2554 : a<2554
  · refine verified_panel (first:=2552) (past:=2554) (B:=8776360617957) (T:=179343663872) (F:=123578942779)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2552_eq top2552_eq ?_ margin2552_left margin2552_right
    intro A large one
    exact refund2552 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2552≤a)).trans lo) (by omega)
  refine verified_panel (first:=2554) (past:=2555) (B:=8776555655193) (T:=177602981580) (F:=125074743157)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2554_eq top2554_eq ?_ margin2554_left margin2554_right
  intro A large one
  exact refund2554 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2554≤a)).trans lo) (by omega)

theorem weighted_verified_band {n : ℕ} (lo : 2^2546≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2555) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms weighted_verified_band

end OppermannP2.D9Terminal.H636Sharp
