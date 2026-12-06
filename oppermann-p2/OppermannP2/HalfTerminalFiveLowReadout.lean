import OppermannP2.HalfTerminalFiveReadout
import OppermannP2.FiniteTerminalHard.Through896

/-! Read the already checked hard prefix cut at 128 directly, before any
weighted state is formed. -/

namespace OppermannP2.HalfTerminalFive

open Finset LegendreP2 LegendreP2.FiniteSieve LegendreP2.Cutpoints HalfJoint
open Greaves (score)
open Greaves.First (prior)
open LegendreP2.Elementary (up)
open LegendreP2.FiniteTriangle (up_real)
open HalfTerminalQuadratic.HardReplay

private theorem exact_low_cutoff : prior 896 = (128:ℕ).primesBelow := by
  have endpoint : edge 896 = (128:ℝ) := by
    norm_num [edge,show (896:ℝ)/128=(7:ℕ) by norm_num,Real.rpow_natCast]
  unfold prior
  change (⌈edge (896:ℝ)⌉₊).primesBelow = _
  rw [endpoint,show (128:ℝ)=(128:ℕ) by norm_num,Nat.ceil_natCast]

theorem low_window_hard_of_width_score {n A lo : ℕ}
    (fit : lo ≤ 33536) (room : 2^lo ≤ (2*halfRadius n)^128) :
    Sound n A lo ((128:ℕ).primesBelow) Through896.output := by
  rw [←exact_low_cutoff]
  exact scan_sound (by decide : 448+448≤2816)
    (seed_sound_of_width_score fit room packedSeed_agrees) Through896.complete

noncomputable def lowHardReference (lo k : ℕ) : ℕ :=
  SimdWords.digit Through896.output.a (referenceAddress lo k)

noncomputable def lowBaseWord (lo : ℕ) : ℕ :=
  SimdWords.digit Through896.output.b (33536-lo)

/-- With no earlier marks, evaluate the residual at the actual score. -/
noncomputable def lowSeedFee (anchor height k : ℕ) : ℕ :=
  up ((height-k)*lowHardReference anchor k) height

theorem quote_low_seed_at_shifted_anchor {n A lo hi p : ℕ} (large : 511 ≤ n)
    (start : 1 ≤ lo) (height : 128 < hi) (fit : lo-1 ≤ 33536)
    (band : InFiniteScore lo hi n) (prime : p.Prime) (cut : 128 ≤ p)
    (atMost : (p:ℝ) < edge (hi-128:ℕ))
    (live : referenceAddress (lo-1) (smallScore p) ≤ HalfTerminalQuadratic.terminalHigh) :
    (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p 128 (2*hi:ℕ) (hi-128:ℕ)/(hi-128:ℕ) ≤
      lowSeedFee (lo-1) (hi-128) (smallScore p) := by
  let k := smallScore p
  let Y := hi-128
  have active : k < Y := (BuchstabTwoCut.score_lt_edge prime).mpr atMost
  have cutoff : edge (k:ℕ) ≤ (p:ℝ) :=
    le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge prime).mpr (lt_irrefl k))
  have scoreLower := (LegendreP2.Joint.Packed.in_bucket_score (LegendreP2.Joint.Packed.bucket_mem.mpr
    ⟨prime,cutoff,(BuchstabTwoCut.score_lt_edge prime).mp (Nat.lt_succ_self k)⟩)).1
  have cell : HalfTerminalQuadratic.TerminalCell (lo-1) ((128:ℕ).primesBelow) p
      (referenceAddress (lo-1) k) := by
    apply reference_cell prime live
    intro q hq
    obtain ⟨below,qp⟩ := Nat.mem_primesBelow.mp hq
    exact (Nat.coprime_primes prime qp).mpr (ne_of_gt (below.trans_le cut))
  have hard := (low_window_hard_of_width_score (A:=A) fit
    (by simpa only [halfRadius] using half_length_score large start band.1) cell).1
  have residual : ((Y-k:ℕ):ℝ) = (Y:ℝ)-k := Nat.cast_sub active.le
  have cap : (2*(hi:ℝ))-2*(Y:ℝ)=256 := by
    rw [show (Y:ℝ)=(hi:ℝ)-128 from Nat.cast_sub height.le]
    ring
  have rough : (2*(hi:ℝ))-2*(Y:ℝ) ≤ score 128 := by
    rw [cap, show (128:ℝ)=2^7 from by norm_num, HalfGreaves.score_pow_two]
    norm_num
  have target : signed Grid.Q n A p (jointWeight n A ((128:ℕ).primesBelow) ∅ (fun _ => 0)
      (((Y-k:ℕ):ℝ))) true ≤ ((Y-k)*lowHardReference (lo-1) k:ℕ) := by
    rw [signed_empty,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [lowHardReference,Int.cast_natCast] using hard)
      (Nat.cast_nonneg _)
  have fee := fee_of_half_state (Q:=Grid.Q) (n:=n) (left:=A) (p:=p) (B:=∅) (w:=fun _=>0)
    (z:=128) (Y:=Y) (J:=2*(hi:ℝ)) (k:=(k:ℝ)) (v:=0) (residual:=((Y-k:ℕ):ℝ))
    (by decide) rough scoreLower (by exact_mod_cast active.le) (by
      have small : Y ≤ hi := Nat.sub_le _ _
      have cast : (Y:ℝ)≤hi := by exact_mod_cast small
      linarith only [cast,Nat.cast_nonneg (α:=ℝ) hi]) residual.ge
    (fun q hq => (Finset.notMem_empty q hq).elim) target
  have round := up_real ((Y-k)*lowHardReference (lo-1) k) Y (Nat.sub_pos_of_lt height)
  simpa only [Y,lowSeedFee,Nat.cast_mul,Nat.cast_ofNat] using fee.trans round

#print axioms quote_low_seed_at_shifted_anchor

end OppermannP2.HalfTerminalFive
