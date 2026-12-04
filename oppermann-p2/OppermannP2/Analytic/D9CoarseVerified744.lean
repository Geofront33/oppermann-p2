import OppermannP2.Analytic.D9RunTable744
import OppermannP2.Analytic.D9RunTableDual744
import OppermannP2.Analytic.D9TerminalNumbers744
import OppermannP2.Analytic.D9TerminalPairs744
import OppermannP2.Analytic.D9DualHeightEnvelope
import OppermannP2.HalfTableHighD3Monotone

/-! 2 concavity panels reuse one spatial ledger with two height decay rates. -/

namespace OppermannP2.D9Terminal.H744

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.HighReadout
open HalfTable.Packed.TerminalCutoff333 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers744
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=245) (runQuarter4_join 7229 88 192 53 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first h : ℕ} (earlier : first≤h) (last : h<752) :
    rough first ≤ scale-expandQuarter physical false (offset h) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone earlier) (by unfold offset; omega)) _

private theorem marked_bound {first h : ℕ} (known : 744≤first) (earlier : first≤h)
    (last : h<752) :
    (∑ i∈Ico 343 364,markedBitWords (expandQuarter physical) (offset h) 333 1454 i) ≤ top first := by
  exact (top_checked last).trans
    (topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7091) (first:=first) (h:=h)
      (Y:=1454) (split:=343) ordered_table (by rfl) earlier (by unfold offset; omega)
      (by unfold offset; omega))

private noncomputable def spatialAt (H i : ℕ) : ℕ :=
  dualSpatialWord (H-744) (runSpatial i-runFastSpatial i) (runFastSpatial i)

private theorem spatialAt_sound {n A i H : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 744≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 83 343) :
    |halfTentRectangle n A (upperModuli 333 (level i)) (primesInBit anchor i) sieveSign (weight 1454)| ≤
      value (spatialAt H i)*halfTableVolume n 333 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_dual Registry744.checked Registry744.lookup Registry744.packedPrice
    Registry744.packedPrice_eq physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (H : ℕ) :
    ((∑ i∈Ico 83 343,spatialAt H i:ℕ):ℝ) ≤
      (120400000000:ℝ)*envelopeRatio^(H-744)+(43000000000:ℝ)*fastEnvelopeRatio^(H-744)+524 := by
  have cap : (∑ i∈Ico 83 343,((runSpatial i-runFastSpatial i)+runFastSpatial i:ℕ))≤163400000000 := by
    calc
      _ = ∑ i∈Ico 83 343,runSpatial i := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (RunReceipt.fastSpatialWord_le Registry744.packedPrice anchor i (runReceipts i))
      _ ≤ _ := runSpatial_total.le.trans (by decide)
  have charge := sum_dualSpatialWord_le (Ico 83 343) (fun i => runSpatial i-runFastSpatial i)
    runFastSpatial (H-744) 163400000000 43000000000 cap runFastSpatial_total
  norm_num [Nat.card_Ico] at charge
  rw [Nat.cast_sum]
  exact charge.trans (add_le_add le_rfl (by norm_num))

private theorem rough744_eq : rough 744 = 8743609801450 := by decide +kernel

private theorem top744_eq : top 744 = 159682958059 := by decide +kernel


private theorem margin744_left :
    590000000 < dualEnvelopeMargin 8743609801450 1454 744 8012274266709
      159682958059 1 25443398237 120400000000 43000000000 524 (0:ℕ) := by
  norm_num [dualEnvelopeMargin,envelopeRatio,fastEnvelopeRatio,Real.rpow_natCast]


private theorem margin744_right :
    590000000 < dualEnvelopeMargin 8743609801450 1454 744 8012274266709
      159682958059 1 25443398237 120400000000 43000000000 524 (5:ℕ) := by
  norm_num [dualEnvelopeMargin,envelopeRatio,fastEnvelopeRatio,Real.rpow_natCast]

private theorem rough750_eq : rough 750 = 8748137844857 := by decide +kernel

private theorem top750_eq : top 750 = 143136587769 := by decide +kernel


private theorem margin750_left :
    590000000 < dualEnvelopeMargin 8748137844857 1454 744 8012274266709
      143136587769 1 31319635407 120400000000 43000000000 524 (6:ℕ) := by
  norm_num [dualEnvelopeMargin,envelopeRatio,fastEnvelopeRatio,Real.rpow_natCast]


private theorem margin750_right :
    590000000 < dualEnvelopeMargin 8748137844857 1454 744 8012274266709
      143136587769 1 31319635407 120400000000 43000000000 524 (7:ℕ) := by
  norm_num [dualEnvelopeMargin,envelopeRatio,fastEnvelopeRatio,Real.rpow_natCast]

private theorem verified_panel {n h first past B T F : ℕ}
    (anchorUsed : 744≤first) (loHeight : first≤h) (endHeight : h<past) (pastValid : past≤752)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1454*halfTableVolume n 333 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 333),
          halfTent n A m*refund (4*(h+1):ℕ) 1454 m)
    (leftMargin : (590000000:ℝ) < dualEnvelopeMargin B 1454 744 8012274266709
      T 1 F 120400000000 43000000000 524 (first-744:ℕ))
    (rightMargin : (590000000:ℝ) < dualEnvelopeMargin B 1454 744 8012274266709
      T 1 F 120400000000 43000000000 524 (past-1-744:ℕ)) : HoldsAt n := by
  have last : h<752 := endHeight.trans_le pastValid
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
  have square := square_debit_le_at_left (show 4*744≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*744) 333 scale≤1)
  have rough_word := (rough_eq.symm.trans_le (rough_bound loHeight last))
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale :=
    rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_dual_subinterval_endpoints (B:=B) (Y:=1454) (anchor:=744)
    (l:=first) (h:=h) (u:=past-1) (harmonic:=8012274266709) (late:=T) (squares:=1)
    (refund:=F) (slow:=120400000000) (fast:=43000000000) (rounding:=524) (reserve:=590000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (spatialAt_total h) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<590000000).trans margin
  have square_cast : (dyadicSquareDebit (4*h) 333 scale:ℤ) ≤ 1 := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 1454/scale:ℕ):ℤ) -
      ((8012274266709+(∑ i∈Ico 83 343,spatialAt h i)+T:ℕ):ℤ) -
      dyadicSquareDebit (4*h) 333 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=4*h)
    (J:=4*(h+1)) (z:=333) (Y:=1454) («width»:=28913) (offset:=offset h) (split:=343)
    (F:=F) (B:=B) (H:=8012274266709) (S:=∑ i∈Ico 83 343,spatialAt h i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic (spatialAt h)
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    rough_word harmonic_exact.le le_rfl
    top_word
    debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (333/4) ((1454-1)/4) := by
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

private theorem first_refund {n A h : ℕ} (earlier : 744≤h) (hn : 2^48≤n) (hA : 1≤A)
    (raw : (2:ℕ)^(4*h)≤((n+1)^2-1)^4) :
    (25443398237:ℝ)*1454*halfTableVolume n 333 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 333),
        halfTent n A m*refund (4*(h+1):ℕ) 1454 m :=
  refund744 hn hA ((Nat.pow_le_pow_right (by decide) (show 2976≤4*h by omega)).trans raw)
    (by omega)

private theorem later_refund {n A h : ℕ} (earlier : 750≤h) (hn : 2^48≤n) (hA : 1≤A)
    (raw : (2:ℕ)^(4*h)≤((n+1)^2-1)^4) :
    (31319635407:ℝ)*1454*halfTableVolume n 333 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 333),
        halfTent n A m*refund (4*(h+1):ℕ) 1454 m :=
  refund750 hn hA ((Nat.pow_le_pow_right (by decide) (show 3000≤4*h by omega)).trans raw)
    (by omega)

private theorem verified_height {n h : ℕ} (first : 744≤h) (last : h<752)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases before750 : h<750
  · exact verified_panel (first:=744) (past:=750) (B:=8743609801450) (T:=159682958059) (F:=25443398237)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough744_eq top744_eq (fun _ large left raw => first_refund first large left raw) margin744_left margin744_right
  exact verified_panel (first:=750) (past:=752) (B:=8748137844857) (T:=143136587769) (F:=31319635407)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough750_eq top750_eq (fun _ large left raw => later_refund (by omega) large left raw) margin750_left margin750_right

theorem verified {n : ℕ} (lo : 2^744≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^752) : HoldsAt n :=
  of_binary_height_cells (fun _ => verified_height) lo hi

#print axioms verified

end OppermannP2.D9Terminal.H744
