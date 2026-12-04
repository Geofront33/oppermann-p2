import OppermannP2.Analytic.D9RunTable779
import OppermannP2.Analytic.D9RunReceiptsHeight
import OppermannP2.Analytic.D9TerminalNumbers779
import OppermannP2.Analytic.D9TerminalPairs779
import OppermannP2.Analytic.D9HeightEnvelopeRange
import OppermannP2.HalfTableHighD3Monotone

/-! Four concavity panels reuse one spatial ledger and two refund readouts. -/

namespace OppermannP2.D9Terminal.H779

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.HighReadout
open HalfTable.Packed.TerminalCutoff333 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers779
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=245) (runQuarter4_join 7229 88 192 53 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first h : ℕ} (earlier : first≤h) (last : h<789) :
    rough first ≤ scale-expandQuarter physical false (offset h) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone earlier) (by unfold offset; omega)) _

private theorem marked_bound {first h : ℕ} (known : 779≤first) (earlier : first≤h)
    (last : h<789) :
    (∑ i∈Ico 362 383,markedBitWords (expandQuarter physical) (offset h) 333 1531 i) ≤ top first := by
  exact (top_checked last).trans
    (topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7093) (first:=first) (h:=h)
      (Y:=1531) (split:=362) ordered_table (by rfl) earlier (by unfold offset; omega)
      (by unfold offset; omega))

private noncomputable def spatialAt (H i : ℕ) : ℕ :=
  productWord (heightWord (H-779)) (runSpatial i)

private theorem spatialAt_sound {n A i H : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 779≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 83 362) :
    |halfTentRectangle n A (upperModuli 333 (level i)) (primesInBit anchor i) sieveSign (weight 1531)| ≤
      value (spatialAt H i)*halfTableVolume n 333 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_height Registry779.checked Registry779.lookup physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (H : ℕ) :
    (∑ i∈Ico 83 362,spatialAt H i) ≤ productWord (heightWord (H-779)) 178400000000+279 := by
  refine sum_height_words_le (Ico 83 362) runSpatial (runSpatial_total.le.trans ?_)
  decide

private theorem rough779_eq : rough 779 = 8765256369890 := by decide +kernel
private theorem top779_eq : top 779 = 157314498899 := by decide +kernel

private theorem margin779_left :
    1993543278 < envelopeMargin 8765256369890 1531 779 8156584860103
      157314498899 1 62606006597 178400000000 279 (0:ℕ) := by
  norm_num [envelopeMargin,envelopeRatio,Real.rpow_natCast]

private theorem margin779_right :
    1993543278 < envelopeMargin 8765256369890 1531 779 8156584860103
      157314498899 1 62606006597 178400000000 279 (3:ℕ) := by
  norm_num [envelopeMargin,envelopeRatio,Real.rpow_natCast]

private theorem rough783_eq : rough 783 = 8767100505410 := by decide +kernel
private theorem top783_eq : top 783 = 145140667564 := by decide +kernel

private theorem margin783_left :
    1993543278 < envelopeMargin 8767100505410 1531 779 8156584860103
      145140667564 1 62606006597 178400000000 279 (4:ℕ) := by
  norm_num [envelopeMargin,envelopeRatio,Real.rpow_natCast]

private theorem margin783_right :
    1993543278 < envelopeMargin 8767100505410 1531 779 8156584860103
      145140667564 1 62606006597 178400000000 279 (7:ℕ) := by
  norm_num [envelopeMargin,envelopeRatio,Real.rpow_natCast]

private theorem rough787_eq : rough 787 = 8768839661574 := by decide +kernel
private theorem top787_eq : top 787 = 134882269319 := by decide +kernel

private theorem margin787_left :
    1993543278 < envelopeMargin 8768839661574 1531 779 8156584860103
      134882269319 1 62606006597 178400000000 279 (8:ℕ) := by
  norm_num [envelopeMargin,envelopeRatio,Real.rpow_natCast]

private theorem rough788_eq : rough 788 = 8769258723986 := by decide +kernel
private theorem top788_eq : top 788 = 132557803726 := by decide +kernel

private theorem margin788_left :
    1993543278 < envelopeMargin 8769258723986 1531 779 8156584860103
      132557803726 1 77782414601 178400000000 279 (9:ℕ) := by
  norm_num [envelopeMargin,envelopeRatio,Real.rpow_natCast]

private theorem verified_panel {n h first past B T F : ℕ}
    (anchorUsed : 779≤first) (loHeight : first≤h) (endHeight : h<past) (pastValid : past≤789)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1531*halfTableVolume n 333 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 333),
          halfTent n A m*refund (4*(h+1):ℕ) 1531 m)
    (leftMargin : (1993543278:ℝ) < envelopeMargin B 1531 779 8156584860103
      T 1 F 178400000000 279 (first-779:ℕ))
    (rightMargin : (1993543278:ℝ) < envelopeMargin B 1531 779 8156584860103
      T 1 F 178400000000 279 (past-1-779:ℕ)) : HoldsAt n := by
  have last : h<789 := endHeight.trans_le pastValid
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
  have square := square_debit_le_at_left (show 4*779≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*779) 333 scale≤1)
  have rough_word := (rough_eq.symm.trans_le (rough_bound loHeight last))
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale :=
    rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_subinterval_endpoints (B:=B) (Y:=1531) (anchor:=779)
    (l:=first) (h:=h) (u:=past-1) (harmonic:=8156584860103) (late:=T) (squares:=1)
    (refund:=F) (spatial:=178400000000) (pieces:=279) (reserve:=1993543278) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (by decide) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<1993543278).trans margin
  have square_cast : (dyadicSquareDebit (4*h) 333 scale:ℤ) ≤ 1 := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 1531/scale:ℕ):ℤ) -
      ((8156584860103+(productWord (heightWord (h-779)) 178400000000+279)+T:ℕ):ℤ) -
      dyadicSquareDebit (4*h) 333 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=4*h)
    (J:=4*(h+1)) (z:=333) (Y:=1531) («width»:=28913) (offset:=offset h) (split:=362)
    (F:=F) (B:=B) (H:=8156584860103) (S:=productWord (heightWord (h-779)) 178400000000+279) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic (spatialAt h)
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    rough_word harmonic_exact.le (spatialAt_total h)
    top_word
    debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (333/4) ((1531-1)/4) := by
      obtain ⟨l,r⟩ := mem_Ico.mp inside
      exact mem_Icc.mpr ⟨l,by omega⟩
    exact D9Terminal.one_mark theta (by decide) (by decide) (by decide) inAll (level_fit i)
      snapshot_checked (spatialAt_sound hn side (anchorUsed.trans loHeight) lower inside)
  · intro A hA
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have npos : 0<n := by omega
    have left : 1≤A := by
      rcases side with rfl|rfl
      · exact show 0<n^2 by positivity
      · exact show 0<n*(n+1) by positivity
    exact credit A large left raw

private theorem first_refund {n A h : ℕ} (earlier : 779≤h) (hn : 2^48≤n) (hA : 1≤A)
    (raw : (2:ℕ)^(4*h)≤((n+1)^2-1)^4) :
    (62606006597:ℝ)*1531*halfTableVolume n 333 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 333),
        halfTent n A m*refund (4*(h+1):ℕ) 1531 m :=
  refund779 hn hA ((Nat.pow_le_pow_right (by decide) (show 3116≤4*h by omega)).trans raw)
    (by omega)

private theorem later_refund {n A h : ℕ} (earlier : 788≤h) (hn : 2^48≤n) (hA : 1≤A)
    (raw : (2:ℕ)^(4*h)≤((n+1)^2-1)^4) :
    (77782414601:ℝ)*1531*halfTableVolume n 333 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 333),
        halfTent n A m*refund (4*(h+1):ℕ) 1531 m :=
  refund788 hn hA ((Nat.pow_le_pow_right (by decide) (show 3152≤4*h by omega)).trans raw)
    (by omega)

private theorem verified_height {n h : ℕ} (first : 779≤h) (last : h<789)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases before783 : h<783
  · exact verified_panel (first:=779) (past:=783) (B:=8765256369890) (T:=157314498899) (F:=62606006597)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough779_eq top779_eq (fun _ large left raw => first_refund first large left raw) margin779_left margin779_right
  by_cases before787 : h<787
  · exact verified_panel (first:=783) (past:=787) (B:=8767100505410) (T:=145140667564) (F:=62606006597)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough783_eq top783_eq (fun _ large left raw => first_refund first large left raw) margin783_left margin783_right
  by_cases before788 : h<788
  · exact verified_panel (first:=787) (past:=788) (B:=8768839661574) (T:=134882269319) (F:=62606006597)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough787_eq top787_eq (fun _ large left raw => first_refund first large left raw) margin787_left margin787_left
  exact verified_panel (first:=788) (past:=789) (B:=8769258723986) (T:=132557803726) (F:=77782414601)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough788_eq top788_eq (fun _ large left raw => later_refund (by omega) large left raw) margin788_left margin788_left

theorem verified {n : ℕ} (lo : 2^779≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^789) : HoldsAt n :=
  of_binary_height_cells (fun _ => verified_height) lo hi

#print axioms verified

end OppermannP2.D9Terminal.H779
