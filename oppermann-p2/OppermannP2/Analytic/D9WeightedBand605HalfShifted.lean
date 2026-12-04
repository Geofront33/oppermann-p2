import OppermannP2.Analytic.D9WeightedLedgerHeight605HalfShifted
import OppermannP2.Analytic.D9WeightedPairs605HalfShifted
import OppermannP2.HalfTableHighD3Monotone

/-! The same weighted ledger on physical endpoint panels. -/

namespace OppermannP2.D9Terminal.H605HalfShifted

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff256 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers605HalfShifted
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000
attribute [local irreducible] weightedSpatialAt

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=168) replay_checked

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2428) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2422≤first) (earlier : first≤a)
    (last : a<2428) :
    (∑ i∈Ico 275 296,markedBitWords (expandQuarter physical) (scoreOffset a) 256 1182 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7108) (first:=first) (h:=a)
      (Y:=1182) (split:=275) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private theorem rough2422_eq : rough 2422 = 8770484162538 := by decide +kernel
private theorem top2422_eq : top 2422 = 196859713854 := by decide +kernel

private theorem margin2422_left :
    64000000 < quarterEnvelopeMargin 8770484162538 1182 2422 8130013341910
      196859713854 1 92812236518 94896159607 0 422 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2422_right :
    64000000 < quarterEnvelopeMargin 8770484162538 1182 2422 8130013341910
      196859713854 1 92812236518 94896159607 0 422 (1:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2424_eq : rough 2424 = 8770741577893 := by decide +kernel
private theorem top2424_eq : top 2424 = 194843112785 := by decide +kernel

private theorem margin2424_left :
    64000000 < quarterEnvelopeMargin 8770741577893 1182 2422 8130013341910
      194843112785 1 94120393594 94896159607 0 422 (2:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2424_right :
    64000000 < quarterEnvelopeMargin 8770741577893 1182 2422 8130013341910
      194843112785 1 94120393594 94896159607 0 422 (3:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2426_eq : rough 2426 = 8770996539795 := by decide +kernel
private theorem top2426_eq : top 2426 = 192871800738 := by decide +kernel

private theorem margin2426_left :
    64000000 < quarterEnvelopeMargin 8770996539795 1182 2422 8130013341910
      192871800738 1 95440107670 94896159607 0 422 (4:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2426_right :
    64000000 < quarterEnvelopeMargin 8770996539795 1182 2422 8130013341910
      192871800738 1 95440107670 94896159607 0 422 (5:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2422≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2428)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1182*halfTableVolume n 256 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 256),
          halfTent n A m*refund (a+1:ℕ) 1182 m)
    (leftMargin : (64000000:ℝ) < quarterEnvelopeMargin B 1182 2422 8130013341910
      T 1 F 94896159607 0 422 (first-2422:ℕ))
    (rightMargin : (64000000:ℝ) < quarterEnvelopeMargin B 1182 2422 8130013341910
      T 1 F 94896159607 0 422 (past-1-2422:ℕ)) : HoldsAt n := by
  have last : a<2428 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2422≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2422 256 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1182) (anchor:=2422)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8130013341910) (late:=T) (squares:=1)
    (refund:=F) (slow:=94896159607) (fast:=0) (rounding:=422) (reserve:=64000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal
    (by simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_mul,add_zero] using weightedSpatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<64000000).trans margin
  have square_cast : (dyadicSquareDebit a 256 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1182/scale:ℕ):ℤ) -
      ((8130013341910+(∑ i∈Ico 64 275,weightedSpatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 256 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=256) (Y:=1182) («width»:=28913) (offset:=scoreOffset a) (split:=275)
    (F:=F) (B:=B) (H:=8130013341910) (S:=∑ i∈Ico 64 275,weightedSpatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (weightedSpatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (256/4) ((1182-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2422≤a) (last : a<2428)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2424 : a<2424
  · refine verified_panel (first:=2422) (past:=2424) (B:=8770484162538) (T:=196859713854) (F:=92812236518)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2422_eq top2422_eq ?_ margin2422_left margin2422_right
    intro A large one
    exact refund2422 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2422≤a)).trans lo) (by omega)
  by_cases before2426 : a<2426
  · refine verified_panel (first:=2424) (past:=2426) (B:=8770741577893) (T:=194843112785) (F:=94120393594)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2424_eq top2424_eq ?_ margin2424_left margin2424_right
    intro A large one
    exact refund2424 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2424≤a)).trans lo) (by omega)
  refine verified_panel (first:=2426) (past:=2428) (B:=8770996539795) (T:=192871800738) (F:=95440107670)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2426_eq top2426_eq ?_ margin2426_left margin2426_right
  intro A large one
  exact refund2426 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2426≤a)).trans lo) (by omega)

theorem weighted_verified_band {n : ℕ} (lo : 2^2422≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2428) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms weighted_verified_band

end OppermannP2.D9Terminal.H605HalfShifted
