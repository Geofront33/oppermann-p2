import OppermannP2.Analytic.D9WeightedLedgerHeight610Sharp
import OppermannP2.Analytic.D9WeightedPairs610Sharp
import OppermannP2.HalfTableHighD3Monotone

/-! The same weighted ledger on physical endpoint panels. -/

namespace OppermannP2.D9Terminal.H610Sharp

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff256 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers610Sharp
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000
attribute [local irreducible] weightedSpatialAt

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=168) replay_checked

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2448) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2440≤first) (earlier : first≤a)
    (last : a<2448) :
    (∑ i∈Ico 278 299,markedBitWords (expandQuarter physical) (scoreOffset a) 256 1193 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7110) (first:=first) (h:=a)
      (Y:=1193) (split:=278) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private theorem rough2440_eq : rough 2440 = 8772714420568 := by decide +kernel
private theorem top2440_eq : top 2440 = 193506469110 := by decide +kernel

private theorem margin2440_left :
    539000000 < quarterEnvelopeMargin 8772714420568 1193 2440 8168349520738
      193506469110 1 102314832842 106445857076 0 428 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2440_right :
    539000000 < quarterEnvelopeMargin 8772714420568 1193 2440 8168349520738
      193506469110 1 102314832842 106445857076 0 428 (1:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2442_eq : rough 2442 = 8772950539292 := by decide +kernel
private theorem top2442_eq : top 2442 = 191464493105 := by decide +kernel

private theorem margin2442_left :
    539000000 < quarterEnvelopeMargin 8772950539292 1193 2440 8168349520738
      191464493105 1 103695965463 106445857076 0 428 (2:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2442_right :
    539000000 < quarterEnvelopeMargin 8772950539292 1193 2440 8168349520738
      191464493105 1 103695965463 106445857076 0 428 (3:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2444_eq : rough 2444 = 8773184397752 := by decide +kernel
private theorem top2444_eq : top 2444 = 189468193603 := by decide +kernel

private theorem margin2444_left :
    539000000 < quarterEnvelopeMargin 8773184397752 1193 2440 8168349520738
      189468193603 1 105088696962 106445857076 0 428 (4:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2444_right :
    539000000 < quarterEnvelopeMargin 8773184397752 1193 2440 8168349520738
      189468193603 1 105088696962 106445857076 0 428 (5:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2446_eq : rough 2446 = 8773416016542 := by decide +kernel
private theorem top2446_eq : top 2446 = 187516607452 := by decide +kernel

private theorem margin2446_left :
    539000000 < quarterEnvelopeMargin 8773416016542 1193 2440 8168349520738
      187516607452 1 106493028146 106445857076 0 428 (6:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2446_right :
    539000000 < quarterEnvelopeMargin 8773416016542 1193 2440 8168349520738
      187516607452 1 106493028146 106445857076 0 428 (7:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2440≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2448)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1193*halfTableVolume n 256 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 256),
          halfTent n A m*refund (a+1:ℕ) 1193 m)
    (leftMargin : (539000000:ℝ) < quarterEnvelopeMargin B 1193 2440 8168349520738
      T 1 F 106445857076 0 428 (first-2440:ℕ))
    (rightMargin : (539000000:ℝ) < quarterEnvelopeMargin B 1193 2440 8168349520738
      T 1 F 106445857076 0 428 (past-1-2440:ℕ)) : HoldsAt n := by
  have last : a<2448 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2440≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2440 256 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1193) (anchor:=2440)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8168349520738) (late:=T) (squares:=1)
    (refund:=F) (slow:=106445857076) (fast:=0) (rounding:=428) (reserve:=539000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal
    (by simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_mul,add_zero] using weightedSpatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<539000000).trans margin
  have square_cast : (dyadicSquareDebit a 256 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1193/scale:ℕ):ℤ) -
      ((8168349520738+(∑ i∈Ico 64 278,weightedSpatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 256 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=256) (Y:=1193) («width»:=28913) (offset:=scoreOffset a) (split:=278)
    (F:=F) (B:=B) (H:=8168349520738) (S:=∑ i∈Ico 64 278,weightedSpatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (weightedSpatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (256/4) ((1193-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2440≤a) (last : a<2448)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2442 : a<2442
  · refine verified_panel (first:=2440) (past:=2442) (B:=8772714420568) (T:=193506469110) (F:=102314832842)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2440_eq top2440_eq ?_ margin2440_left margin2440_right
    intro A large one
    exact refund2440 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2440≤a)).trans lo) (by omega)
  by_cases before2444 : a<2444
  · refine verified_panel (first:=2442) (past:=2444) (B:=8772950539292) (T:=191464493105) (F:=103695965463)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2442_eq top2442_eq ?_ margin2442_left margin2442_right
    intro A large one
    exact refund2442 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2442≤a)).trans lo) (by omega)
  by_cases before2446 : a<2446
  · refine verified_panel (first:=2444) (past:=2446) (B:=8773184397752) (T:=189468193603) (F:=105088696962)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2444_eq top2444_eq ?_ margin2444_left margin2444_right
    intro A large one
    exact refund2444 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2444≤a)).trans lo) (by omega)
  refine verified_panel (first:=2446) (past:=2448) (B:=8773416016542) (T:=187516607452) (F:=106493028146)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2446_eq top2446_eq ?_ margin2446_left margin2446_right
  intro A large one
  exact refund2446 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2446≤a)).trans lo) (by omega)

theorem weighted_verified_band {n : ℕ} (lo : 2^2440≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2448) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms weighted_verified_band

end OppermannP2.D9Terminal.H610Sharp
