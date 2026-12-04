import OppermannP2.Analytic.D9WeightedLedgerHeight625Sharp
import OppermannP2.Analytic.D9WeightedPairs625Sharp
import OppermannP2.HalfTableHighD3Monotone

/-! The same weighted ledger on physical endpoint panels. -/

namespace OppermannP2.D9Terminal.H625Sharp

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff264 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers625Sharp
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000
attribute [local irreducible] weightedSpatialAt

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=176) replay_checked

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2515) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2501≤first) (earlier : first≤a)
    (last : a<2515) :
    (∑ i∈Ico 285 306,markedBitWords (expandQuarter physical) (scoreOffset a) 264 1222 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7104) (first:=first) (h:=a)
      (Y:=1222) (split:=285) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private theorem rough2501_eq : rough 2501 = 8770592139872 := by decide +kernel
private theorem top2501_eq : top 2501 = 191661514673 := by decide +kernel

private theorem margin2501_left :
    1545000000 < quarterEnvelopeMargin 8770592139872 1222 2501 8139233176113
      191661514673 1 93103264778 105293189114 0 438 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2501_right :
    1545000000 < quarterEnvelopeMargin 8770592139872 1222 2501 8139233176113
      191661514673 1 93103264778 105293189114 0 438 (6:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2508_eq : rough 2508 = 8771573152174 := by decide +kernel
private theorem top2508_eq : top 2508 = 183973804225 := by decide +kernel

private theorem margin2508_left :
    1545000000 < quarterEnvelopeMargin 8771573152174 1222 2501 8139233176113
      183973804225 1 98101188648 105293189114 0 438 (7:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2508_right :
    1545000000 < quarterEnvelopeMargin 8771573152174 1222 2501 8139233176113
      183973804225 1 98101188648 105293189114 0 438 (10:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2512_eq : rough 2512 = 8772050142397 := by decide +kernel
private theorem top2512_eq : top 2512 = 180380535084 := by decide +kernel

private theorem margin2512_left :
    1545000000 < quarterEnvelopeMargin 8772050142397 1222 2501 8139233176113
      180380535084 1 100734717062 105293189114 0 438 (11:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2512_right :
    1545000000 < quarterEnvelopeMargin 8772050142397 1222 2501 8139233176113
      180380535084 1 100734717062 105293189114 0 438 (12:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2514_eq : rough 2514 = 8772285327610 := by decide +kernel
private theorem top2514_eq : top 2514 = 178642173403 := by decide +kernel

private theorem margin2514_left :
    1545000000 < quarterEnvelopeMargin 8772285327610 1222 2501 8139233176113
      178642173403 1 102067950617 105293189114 0 438 (13:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2514_right :
    1545000000 < quarterEnvelopeMargin 8772285327610 1222 2501 8139233176113
      178642173403 1 102067950617 105293189114 0 438 (13:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2501≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2515)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1222*halfTableVolume n 264 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 264),
          halfTent n A m*refund (a+1:ℕ) 1222 m)
    (leftMargin : (1545000000:ℝ) < quarterEnvelopeMargin B 1222 2501 8139233176113
      T 1 F 105293189114 0 438 (first-2501:ℕ))
    (rightMargin : (1545000000:ℝ) < quarterEnvelopeMargin B 1222 2501 8139233176113
      T 1 F 105293189114 0 438 (past-1-2501:ℕ)) : HoldsAt n := by
  have last : a<2515 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2501≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2501 264 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1222) (anchor:=2501)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8139233176113) (late:=T) (squares:=1)
    (refund:=F) (slow:=105293189114) (fast:=0) (rounding:=438) (reserve:=1545000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal
    (by simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_mul,add_zero] using weightedSpatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<1545000000).trans margin
  have square_cast : (dyadicSquareDebit a 264 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1222/scale:ℕ):ℤ) -
      ((8139233176113+(∑ i∈Ico 66 285,weightedSpatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 264 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=264) (Y:=1222) («width»:=28913) (offset:=scoreOffset a) (split:=285)
    (F:=F) (B:=B) (H:=8139233176113) (S:=∑ i∈Ico 66 285,weightedSpatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (weightedSpatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (264/4) ((1222-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2501≤a) (last : a<2515)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2508 : a<2508
  · refine verified_panel (first:=2501) (past:=2508) (B:=8770592139872) (T:=191661514673) (F:=93103264778)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2501_eq top2501_eq ?_ margin2501_left margin2501_right
    intro A large one
    exact refund2501 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2501≤a)).trans lo) (by omega)
  by_cases before2512 : a<2512
  · refine verified_panel (first:=2508) (past:=2512) (B:=8771573152174) (T:=183973804225) (F:=98101188648)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2508_eq top2508_eq ?_ margin2508_left margin2508_right
    intro A large one
    exact refund2508 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2508≤a)).trans lo) (by omega)
  by_cases before2514 : a<2514
  · refine verified_panel (first:=2512) (past:=2514) (B:=8772050142397) (T:=180380535084) (F:=100734717062)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2512_eq top2512_eq ?_ margin2512_left margin2512_right
    intro A large one
    exact refund2512 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2512≤a)).trans lo) (by omega)
  refine verified_panel (first:=2514) (past:=2515) (B:=8772285327610) (T:=178642173403) (F:=102067950617)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2514_eq top2514_eq ?_ margin2514_left margin2514_right
  intro A large one
  exact refund2514 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2514≤a)).trans lo) (by omega)

theorem weighted_verified_band {n : ℕ} (lo : 2^2501≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2515) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms weighted_verified_band

end OppermannP2.D9Terminal.H625Sharp
