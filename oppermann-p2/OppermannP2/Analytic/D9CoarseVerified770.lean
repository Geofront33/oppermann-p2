import OppermannP2.Analytic.D9RunTable770
import OppermannP2.Analytic.D9RunReceiptsHeight
import OppermannP2.Analytic.D9TerminalNumbers770
import OppermannP2.Analytic.D9TerminalPairs770
import OppermannP2.Analytic.D9HeightEnvelopeRange
import OppermannP2.HalfTableHighD3Monotone

/-! 2 concavity panels reuse one spatial ledger and two refund readouts. -/

namespace OppermannP2.D9Terminal.H770

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.HighReadout
open HalfTable.Packed.TerminalCutoff333 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers770
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=245) (runQuarter4_join 7229 88 192 53 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first h : ℕ} (earlier : first≤h) (last : h<779) :
    rough first ≤ scale-expandQuarter physical false (offset h) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone earlier) (by unfold offset; omega)) _

private theorem marked_bound {first h : ℕ} (known : 770≤first) (earlier : first≤h)
    (last : h<779) :
    (∑ i∈Ico 357 378,markedBitWords (expandQuarter physical) (offset h) 333 1509 i) ≤ top first := by
  exact (top_checked last).trans
    (topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7093) (first:=first) (h:=h)
      (Y:=1509) (split:=357) ordered_table (by rfl) earlier (by unfold offset; omega)
      (by unfold offset; omega))

private noncomputable def spatialAt (H i : ℕ) : ℕ :=
  productWord (heightWord (H-770)) (runSpatial i)

private theorem spatialAt_sound {n A i H : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 770≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (hi : i∈Ico 83 357) :
    |halfTentRectangle n A (upperModuli 333 (level i)) (primesInBit anchor i) sieveSign (weight 1509)| ≤
      value (spatialAt H i)*halfTableVolume n 333 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_height Registry770.checked Registry770.lookup physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (H : ℕ) :
    (∑ i∈Ico 83 357,spatialAt H i) ≤ productWord (heightWord (H-770)) 176200000000+274 := by
  refine sum_height_words_le (Ico 83 357) runSpatial (runSpatial_total.le.trans ?_)
  decide

private theorem rough770_eq : rough 770 = 8760691413937 := by decide +kernel

private theorem top770_eq : top 770 = 149615345593 := by decide +kernel


private theorem margin770_left :
    4862134331 < envelopeMargin 8760691413937 1509 770 8097962336669
      149615345593 1 51554924184 176200000000 274 (0:ℕ) := by
  norm_num [envelopeMargin,envelopeRatio,Real.rpow_natCast]


private theorem margin770_right :
    4862134331 < envelopeMargin 8760691413937 1509 770 8097962336669
      149615345593 1 51554924184 176200000000 274 (6:ℕ) := by
  norm_num [envelopeMargin,envelopeRatio,Real.rpow_natCast]

private theorem rough777_eq : rough 777 = 8764293061696 := by decide +kernel

private theorem top777_eq : top 777 = 131213891018 := by decide +kernel


private theorem margin777_left :
    4862134331 < envelopeMargin 8764293061696 1509 770 8097962336669
      131213891018 1 61975851868 176200000000 274 (7:ℕ) := by
  norm_num [envelopeMargin,envelopeRatio,Real.rpow_natCast]


private theorem margin777_right :
    4862134331 < envelopeMargin 8764293061696 1509 770 8097962336669
      131213891018 1 61975851868 176200000000 274 (8:ℕ) := by
  norm_num [envelopeMargin,envelopeRatio,Real.rpow_natCast]

private theorem verified_panel {n h first past B T F : ℕ}
    (anchorUsed : 770≤first) (loHeight : first≤h) (endHeight : h<past) (pastValid : past≤779)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1509*halfTableVolume n 333 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 333),
          halfTent n A m*refund (4*(h+1):ℕ) 1509 m)
    (leftMargin : (4862134331:ℝ) < envelopeMargin B 1509 770 8097962336669
      T 1 F 176200000000 274 (first-770:ℕ))
    (rightMargin : (4862134331:ℝ) < envelopeMargin B 1509 770 8097962336669
      T 1 F 176200000000 274 (past-1-770:ℕ)) : HoldsAt n := by
  have last : h<779 := endHeight.trans_le pastValid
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
  have square := square_debit_le_at_left (show 4*770≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*770) 333 scale≤1)
  have rough_word := (rough_eq.symm.trans_le (rough_bound loHeight last))
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale :=
    rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_subinterval_endpoints (B:=B) (Y:=1509) (anchor:=770)
    (l:=first) (h:=h) (u:=past-1) (harmonic:=8097962336669) (late:=T) (squares:=1)
    (refund:=F) (spatial:=176200000000) (pieces:=274) (reserve:=4862134331) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (by decide) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<4862134331).trans margin
  have square_cast : (dyadicSquareDebit (4*h) 333 scale:ℤ) ≤ 1 := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 1509/scale:ℕ):ℤ) -
      ((8097962336669+(productWord (heightWord (h-770)) 176200000000+274)+T:ℕ):ℤ) -
      dyadicSquareDebit (4*h) 333 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=4*h)
    (J:=4*(h+1)) (z:=333) (Y:=1509) («width»:=28913) (offset:=offset h) (split:=357)
    (F:=F) (B:=B) (H:=8097962336669) (S:=productWord (heightWord (h-770)) 176200000000+274) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic (spatialAt h)
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    rough_word harmonic_exact.le (spatialAt_total h)
    top_word
    debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (333/4) ((1509-1)/4) := by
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

private theorem first_refund {n A h : ℕ} (earlier : 770≤h) (hn : 2^48≤n) (hA : 1≤A)
    (raw : (2:ℕ)^(4*h)≤((n+1)^2-1)^4) :
    (51554924184:ℝ)*1509*halfTableVolume n 333 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 333),
        halfTent n A m*refund (4*(h+1):ℕ) 1509 m :=
  refund770 hn hA ((Nat.pow_le_pow_right (by decide) (show 3080≤4*h by omega)).trans raw)
    (by omega)

private theorem later_refund {n A h : ℕ} (earlier : 777≤h) (hn : 2^48≤n) (hA : 1≤A)
    (raw : (2:ℕ)^(4*h)≤((n+1)^2-1)^4) :
    (61975851868:ℝ)*1509*halfTableVolume n 333 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 333),
        halfTent n A m*refund (4*(h+1):ℕ) 1509 m :=
  refund777 hn hA ((Nat.pow_le_pow_right (by decide) (show 3108≤4*h by omega)).trans raw)
    (by omega)

private theorem verified_height {n h : ℕ} (first : 770≤h) (last : h<779)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  by_cases before777 : h<777
  · exact verified_panel (first:=770) (past:=777) (B:=8760691413937) (T:=149615345593) (F:=51554924184)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough770_eq top770_eq (fun _ large left raw => first_refund first large left raw) margin770_left margin770_right
  exact verified_panel (first:=777) (past:=779) (B:=8764293061696) (T:=131213891018) (F:=61975851868)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough777_eq top777_eq (fun _ large left raw => later_refund (by omega) large left raw) margin777_left margin777_right

theorem verified {n : ℕ} (lo : 2^770≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^779) : HoldsAt n :=
  of_binary_height_cells (fun _ => verified_height) lo hi

#print axioms verified

end OppermannP2.D9Terminal.H770
