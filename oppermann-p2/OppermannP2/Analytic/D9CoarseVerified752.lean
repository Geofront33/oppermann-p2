import OppermannP2.Analytic.D9RunTable752
import OppermannP2.Analytic.D9RunTableDual752
import OppermannP2.Analytic.D9TerminalNumbers752
import OppermannP2.Analytic.D9TerminalPairs752
import OppermannP2.Analytic.D9DualHeightEnvelope
import OppermannP2.HalfTableHighD3Monotone

/-! 3 concavity panels reuse one spatial ledger with two height decay rates. -/

namespace OppermannP2.D9Terminal.H752

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.HighReadout
open HalfTable.Packed.TerminalCutoff333 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers752
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=245) (runQuarter4_join 7229 88 192 53 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first h : ℕ} (earlier : first≤h) (last : h<761) :
    rough first ≤ scale-expandQuarter physical false (offset h) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone earlier) (by unfold offset; omega)) _

private theorem marked_bound {first h : ℕ} (known : 752≤first) (earlier : first≤h)
    (last : h<761) :
    (∑ i∈Ico 347 368,markedBitWords (expandQuarter physical) (offset h) 333 1471 i) ≤ top first := by
  exact (top_checked last).trans
    (topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7089) (first:=first) (h:=h)
      (Y:=1471) (split:=347) ordered_table (by rfl) earlier (by unfold offset; omega)
      (by unfold offset; omega))

private noncomputable def spatialAt (H i : ℕ) : ℕ :=
  dualSpatialWord (H-752) (runSpatial i-runFastSpatial i) (runFastSpatial i)

private theorem spatialAt_sound {n A i H : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 752≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 83 347) :
    |halfTentRectangle n A (upperModuli 333 (level i)) (primesInBit anchor i) sieveSign (weight 1471)| ≤
      value (spatialAt H i)*halfTableVolume n 333 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_dual Registry752.checked Registry752.lookup Registry752.packedPrice
    Registry752.packedPrice_eq physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (H : ℕ) :
    ((∑ i∈Ico 83 347,spatialAt H i:ℕ):ℝ) ≤
      (126170000000:ℝ)*envelopeRatio^(H-752)+(45430000000:ℝ)*fastEnvelopeRatio^(H-752)+532 := by
  have cap : (∑ i∈Ico 83 347,((runSpatial i-runFastSpatial i)+runFastSpatial i:ℕ))≤171600000000 := by
    calc
      _ = ∑ i∈Ico 83 347,runSpatial i := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (RunReceipt.fastSpatialWord_le Registry752.packedPrice anchor i (runReceipts i))
      _ ≤ _ := runSpatial_total.le.trans (by decide)
  have charge := sum_dualSpatialWord_le (Ico 83 347) (fun i => runSpatial i-runFastSpatial i)
    runFastSpatial (H-752) 171600000000 45430000000 cap runFastSpatial_total
  norm_num [Nat.card_Ico] at charge
  rw [Nat.cast_sum]
  exact charge.trans (add_le_add le_rfl (by norm_num))

private theorem rough752_eq : rough 752 = 8749562451187 := by decide +kernel

private theorem top752_eq : top 752 = 160533429002 := by decide +kernel


private theorem margin752_left :
    250000000 < dualEnvelopeMargin 8749562451187 1471 752 8032790780264
      160533429002 1 32418773141 126170000000 45430000000 532 (0:ℕ) := by
  norm_num [dualEnvelopeMargin,envelopeRatio,fastEnvelopeRatio,Real.rpow_natCast]


private theorem margin752_right :
    250000000 < dualEnvelopeMargin 8749562451187 1471 752 8032790780264
      160533429002 1 32418773141 126170000000 45430000000 532 (5:ℕ) := by
  norm_num [dualEnvelopeMargin,envelopeRatio,fastEnvelopeRatio,Real.rpow_natCast]

private theorem rough758_eq : rough 758 = 8753598060329 := by decide +kernel

private theorem top758_eq : top 758 = 143800597202 := by decide +kernel


private theorem margin758_left :
    250000000 < dualEnvelopeMargin 8753598060329 1471 752 8032790780264
      143800597202 1 32418773141 126170000000 45430000000 532 (6:ℕ) := by
  norm_num [dualEnvelopeMargin,envelopeRatio,fastEnvelopeRatio,Real.rpow_natCast]


private theorem margin758_right :
    250000000 < dualEnvelopeMargin 8753598060329 1471 752 8032790780264
      143800597202 1 32418773141 126170000000 45430000000 532 (7:ℕ) := by
  norm_num [dualEnvelopeMargin,envelopeRatio,fastEnvelopeRatio,Real.rpow_natCast]

private theorem rough760_eq : rough 760 = 8754867465041 := by decide +kernel

private theorem top760_eq : top 760 = 139027806026 := by decide +kernel


private theorem margin760_left :
    250000000 < dualEnvelopeMargin 8754867465041 1471 752 8032790780264
      139027806026 1 41643521253 126170000000 45430000000 532 (8:ℕ) := by
  norm_num [dualEnvelopeMargin,envelopeRatio,fastEnvelopeRatio,Real.rpow_natCast]

private theorem verified_panel {n h first past B T F : ℕ}
    (anchorUsed : 752≤first) (loHeight : first≤h) (endHeight : h<past) (pastValid : past≤761)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1471*halfTableVolume n 333 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 333),
          halfTent n A m*refund (4*(h+1):ℕ) 1471 m)
    (leftMargin : (250000000:ℝ) < dualEnvelopeMargin B 1471 752 8032790780264
      T 1 F 126170000000 45430000000 532 (first-752:ℕ))
    (rightMargin : (250000000:ℝ) < dualEnvelopeMargin B 1471 752 8032790780264
      T 1 F 126170000000 45430000000 532 (past-1-752:ℕ)) : HoldsAt n := by
  have last : h<761 := endHeight.trans_le pastValid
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
  have square := square_debit_le_at_left (show 4*752≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*752) 333 scale≤1)
  have rough_word := (rough_eq.symm.trans_le (rough_bound loHeight last))
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale :=
    rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_dual_subinterval_endpoints (B:=B) (Y:=1471) (anchor:=752)
    (l:=first) (h:=h) (u:=past-1) (harmonic:=8032790780264) (late:=T) (squares:=1)
    (refund:=F) (slow:=126170000000) (fast:=45430000000) (rounding:=532) (reserve:=250000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (spatialAt_total h) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<250000000).trans margin
  have square_cast : (dyadicSquareDebit (4*h) 333 scale:ℤ) ≤ 1 := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 1471/scale:ℕ):ℤ) -
      ((8032790780264+(∑ i∈Ico 83 347,spatialAt h i)+T:ℕ):ℤ) -
      dyadicSquareDebit (4*h) 333 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=4*h)
    (J:=4*(h+1)) (z:=333) (Y:=1471) («width»:=28913) (offset:=offset h) (split:=347)
    (F:=F) (B:=B) (H:=8032790780264) (S:=∑ i∈Ico 83 347,spatialAt h i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic (spatialAt h)
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    rough_word harmonic_exact.le le_rfl
    top_word
    debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (333/4) ((1471-1)/4) := by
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

private theorem first_refund {n A h : ℕ} (earlier : 752≤h) (hn : 2^48≤n) (hA : 1≤A)
    (raw : (2:ℕ)^(4*h)≤((n+1)^2-1)^4) :
    (32418773141:ℝ)*1471*halfTableVolume n 333 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 333),
        halfTent n A m*refund (4*(h+1):ℕ) 1471 m :=
  refund752 hn hA ((Nat.pow_le_pow_right (by decide) (show 3008≤4*h by omega)).trans raw)
    (by omega)

private theorem later_refund {n A h : ℕ} (earlier : 760≤h) (hn : 2^48≤n) (hA : 1≤A)
    (raw : (2:ℕ)^(4*h)≤((n+1)^2-1)^4) :
    (41643521253:ℝ)*1471*halfTableVolume n 333 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 333),
        halfTent n A m*refund (4*(h+1):ℕ) 1471 m :=
  refund760 hn hA ((Nat.pow_le_pow_right (by decide) (show 3040≤4*h by omega)).trans raw)
    (by omega)

private theorem verified_height {n h : ℕ} (first : 752≤h) (last : h<761)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases before758 : h<758
  · exact verified_panel (first:=752) (past:=758) (B:=8749562451187) (T:=160533429002) (F:=32418773141)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough752_eq top752_eq (fun _ large left raw => first_refund first large left raw) margin752_left margin752_right
  by_cases before760 : h<760
  · exact verified_panel (first:=758) (past:=760) (B:=8753598060329) (T:=143800597202) (F:=32418773141)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough758_eq top758_eq (fun _ large left raw => first_refund first large left raw) margin758_left margin758_right
  exact verified_panel (first:=760) (past:=761) (B:=8754867465041) (T:=139027806026) (F:=41643521253)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough760_eq top760_eq (fun _ large left raw => later_refund (by omega) large left raw) margin760_left margin760_left

theorem verified {n : ℕ} (lo : 2^752≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^761) : HoldsAt n :=
  of_binary_height_cells (fun _ => verified_height) lo hi

#print axioms verified

end OppermannP2.D9Terminal.H752
