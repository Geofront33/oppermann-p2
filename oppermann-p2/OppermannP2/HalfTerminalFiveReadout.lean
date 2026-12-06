import OppermannP2.HalfTerminalFiveCoordinates
import OppermannP2.HalfTerminalFiveHard
import OppermannP2.HalfJointChannelMass
import OppermannP2.HalfJointFee

/-! Translate a reference marked word to the actual row before rounding its fee. -/

namespace OppermannP2.HalfTerminalFive

open Finset LegendreP2 LegendreP2.FiniteSieve LegendreP2.Cutpoints HalfJoint
open Greaves (score)
open HalfGreaves.Recurrence (multiples)
open LegendreP2.Elementary (up)
open LegendreP2.FiniteTriangle (up_real)

def roundedFee (lo hi : ℕ) (markedUpper : ℤ) (hardUpper : ℕ) : ℕ :=
  up (markedUpper+((hi-lo:ℕ):ℤ)*hardUpper).toNat (hi-416)

theorem residual_eq {lo hi k : ℕ} (order : lo ≤ hi) (fit : hi ≤ 33536) (live : 416 ≤ hi) :
    referenceResidual (referenceAddress lo k)+((hi-lo:ℕ):ℤ)=((hi-416:ℕ):ℤ)-k := by
  unfold referenceResidual referenceAddress
  omega

theorem quote_of_reference_at_anchor {n A lo hi p level : ℕ} {B : Finset ℕ} {w : ℕ → ℝ}
    {markedUpper : ℤ} {hardUpper : ℕ}
    (order : lo ≤ hi) (live : 416 < hi) (fit : hi ≤ 33536)
    (prime : p.Prime) (atMost : (p:ℝ) < edge (hi-416:ℕ))
    (room : 2*level+(hi-416) ≤ 2*hi)
    (members : ∀ q∈B, q.Prime ∧ q<p ∧ score q<level ∧ score q-832 ≤ w q)
    (markedRead : signed Grid.Q n A p (jointWeight n A ((8192:ℕ).primesBelow) B w
      (referenceResidual (referenceAddress lo (smallScore p)))) true ≤ markedUpper)
    (hardRead : hardMass Grid.Q n A p (((8192:ℕ).primesBelow)∪B) ≤ hardUpper) :
    (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p 8192 (2*hi:ℕ) (hi-416:ℕ)/(hi-416:ℕ) ≤
      roundedFee lo hi markedUpper hardUpper := by
  let k := smallScore p
  let Y := hi-416
  let J := 2*hi
  let r := referenceResidual (referenceAddress lo k)
  let δ := hi-lo
  have yp : 0 < Y := Nat.sub_pos_of_lt live
  have bounded : k < Y := (BuchstabTwoCut.score_lt_edge prime).mpr atMost
  have edgeLower : edge (k:ℕ) ≤ (p:ℝ) :=
    le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge prime).mpr (lt_irrefl k))
  have kp := (LegendreP2.Joint.Packed.in_bucket_score (LegendreP2.Joint.Packed.bucket_mem.mpr
    ⟨prime,edgeLower,(BuchstabTwoCut.score_lt_edge prime).mp (Nat.lt_succ_self k)⟩)).1
  have translation : (r:ℝ)+(δ:ℝ)=(Y:ℝ)-k := by
    exact_mod_cast (residual_eq (k:=k) order fit live.le)
  have step := signed_translate Grid.Q n A p ((8192:ℕ).primesBelow) B w
    (r:ℝ) (δ:ℝ) true
  rw [translation] at step
  simp only [sign,ite_true,one_mul] at step
  have target : signed Grid.Q n A p (jointWeight n A ((8192:ℕ).primesBelow) B w ((Y:ℝ)-k)) true ≤
      (markedUpper:ℝ)+(δ:ℝ)*hardUpper := by
    rw [step]
    exact add_le_add markedRead (mul_le_mul_of_nonneg_left hardRead (Nat.cast_nonneg _))
  have V : (J:ℝ)-2*Y=832 := by
    dsimp [J,Y]
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 416≤hi)]
    push_cast
    ring
  have rough : (J:ℝ) - 2*(Y:ℝ) ≤ score 8192 := by
    rw [V]
    have large := Greaves.score_mono (x:=(2:ℝ)^8) (by positivity) (by norm_num : (2:ℝ)^8≤8192)
    rw [HalfGreaves.score_pow_two] at large
    norm_num at large
    exact (by norm_num : (832:ℝ)≤1024).trans large
  have boxed : 2*(level:ℝ) ≤ (J:ℝ) - (Y:ℝ) := by
    apply (le_sub_iff_add_le).mpr
    exact_mod_cast room
  have fees := fee_of_half_state (Q:=Grid.Q) (n:=n) (left:=A) (p:=p) (B:=B) (z:=8192)
    (Y:=Y) (J:=(J:ℝ)) (k:=(k:ℝ)) (v:=(level:ℝ)) (residual:=(Y:ℝ)-k)
    (by decide) rough kp (by exact_mod_cast bounded.le) boxed le_rfl
    (fun q hq=>by simpa only [V] using members q hq) target
  have clip : (markedUpper:ℝ)+(δ:ℝ)*hardUpper ≤
      ((markedUpper+((δ:ℕ):ℤ)*hardUpper).toNat:ℕ) := by
    have cast : markedUpper+((δ:ℕ):ℤ)*hardUpper ≤
        (((markedUpper+((δ:ℕ):ℤ)*hardUpper).toNat:ℕ):ℤ) := by omega
    exact_mod_cast cast
  have rounded := up_real (markedUpper+((δ:ℕ):ℤ)*hardUpper).toNat Y yp
  exact fees.trans ((div_le_div_of_nonneg_right clip (Nat.cast_nonneg _)).trans rounded)

theorem quote_of_reference {n A lo hi p level : ℕ} {B : Finset ℕ} {w : ℕ → ℝ}
    {markedUpper : ℤ} {hardUpper : ℕ}
    (first : 25984 ≤ lo) (order : lo ≤ hi) (last : hi ≤ 29504)
    (prime : p.Prime) (atMost : (p:ℝ) < edge (hi-416:ℕ))
    (room : 2*level+(hi-416) ≤ 2*hi)
    (members : ∀ q∈B, q.Prime ∧ q<p ∧ score q<level ∧ score q-832 ≤ w q)
    (markedRead : signed Grid.Q n A p (jointWeight n A ((8192:ℕ).primesBelow) B w
      (referenceResidual (referenceAddress lo (smallScore p)))) true ≤ markedUpper)
    (hardRead : hardMass Grid.Q n A p (((8192:ℕ).primesBelow)∪B) ≤ hardUpper) :
    (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p 8192 (2*hi:ℕ) (hi-416:ℕ)/(hi-416:ℕ) ≤
      roundedFee lo hi markedUpper hardUpper :=
  quote_of_reference_at_anchor order (by omega) (last.trans (by decide)) prime atMost
    room members markedRead hardRead

noncomputable def hardReference (lo k : ℕ) : ℕ :=
  SimdWords.digit HalfTerminalQuadratic.HardReplay.Through1664.output.a (referenceAddress lo k)

noncomputable def emptyReferenceFee (lo hi k : ℕ) : ℕ :=
  roundedFee lo hi (referenceResidual (referenceAddress lo k)*hardReference lo k) (hardReference lo k)

theorem reference_cell {lo p : ℕ} {P : Finset ℕ} (prime : p.Prime)
    (live : referenceAddress lo (smallScore p)≤HalfTerminalQuadratic.terminalHigh)
    (coprime : ∀ q∈P,p.Coprime q) :
    HalfTerminalQuadratic.TerminalCell lo P p (referenceAddress lo (smallScore p)) := by
  let k := smallScore p
  have edgeLower : edge (k:ℕ) ≤ (p:ℝ) :=
    le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge prime).mpr (lt_irrefl k))
  have kp := LegendreP2.Joint.Packed.in_bucket_score (LegendreP2.Joint.Packed.bucket_mem.mpr
    ⟨prime,edgeLower,(BuchstabTwoCut.score_lt_edge prime).mp (Nat.lt_succ_self k)⟩)
  refine ⟨prime.pos,live,by simp [referenceAddress],?_,coprime⟩
  simp only [referenceAddress,Nat.add_sub_cancel_left]
  exact (HalfGreaves.score_le_iff_pow_le prime.pos).mp kp.2.le

/-- With no earlier marks, evaluate the residual at the actual score. -/
noncomputable def seedFee (anchor height k : ℕ) : ℕ :=
  up ((height-k)*hardReference anchor k) height

theorem quote_seed_at_shifted_anchor {n A lo hi p : ℕ} (large : 511 ≤ n)
    (start : 1 ≤ lo) (height : 416 < hi) (fit : lo-1 ≤ 33536)
    (band : InFiniteScore lo hi n) (prime : p.Prime) (cut : 8192 ≤ p)
    (atMost : (p:ℝ) < edge (hi-416:ℕ))
    (live : referenceAddress (lo-1) (smallScore p) ≤ HalfTerminalQuadratic.terminalHigh) :
    (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p 8192 (2*hi:ℕ) (hi-416:ℕ)/(hi-416:ℕ) ≤
      seedFee (lo-1) (hi-416) (smallScore p) := by
  let k := smallScore p
  let Y := hi-416
  have active : k < Y := (BuchstabTwoCut.score_lt_edge prime).mpr atMost
  have cutoff : edge (k:ℕ) ≤ (p:ℝ) :=
    le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge prime).mpr (lt_irrefl k))
  have scoreLower := (LegendreP2.Joint.Packed.in_bucket_score (LegendreP2.Joint.Packed.bucket_mem.mpr
    ⟨prime,cutoff,(BuchstabTwoCut.score_lt_edge prime).mp (Nat.lt_succ_self k)⟩)).1
  have cell : HalfTerminalQuadratic.TerminalCell (lo-1) ((8192:ℕ).primesBelow) p
      (referenceAddress (lo-1) k) := by
    apply reference_cell prime live
    intro q hq
    obtain ⟨below,qp⟩ := Nat.mem_primesBelow.mp hq
    exact (Nat.coprime_primes prime qp).mpr (ne_of_gt (below.trans_le cut))
  have hard := (half_window_hard_of_width_score (A:=A) fit
    (by simpa only [halfRadius] using half_length_score large start band.1) cell).1
  have residual : ((Y-k:ℕ):ℝ) = (Y:ℝ)-k := Nat.cast_sub active.le
  have cap : (2*(hi:ℝ))-2*(Y:ℝ)=832 := by
    rw [show (Y:ℝ)=(hi:ℝ)-416 from Nat.cast_sub height.le]
    ring
  have rough : (2*(hi:ℝ))-2*(Y:ℝ) ≤ score 8192 := by
    rw [cap, show (8192:ℝ)=2^13 from by norm_num, HalfGreaves.score_pow_two]
    norm_num
  have target : signed Grid.Q n A p (jointWeight n A ((8192:ℕ).primesBelow) ∅ (fun _ => 0)
      (((Y-k:ℕ):ℝ))) true ≤ ((Y-k)*hardReference (lo-1) k:ℕ) := by
    rw [signed_empty,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [hardReference,Int.cast_natCast] using hard)
      (Nat.cast_nonneg _)
  have fee := fee_of_half_state (Q:=Grid.Q) (n:=n) (left:=A) (p:=p) (B:=∅) (w:=fun _=>0)
    (z:=8192) (Y:=Y) (J:=2*(hi:ℝ)) (k:=(k:ℝ)) (v:=0) (residual:=((Y-k:ℕ):ℝ))
    (by decide) rough scoreLower (by exact_mod_cast active.le) (by
      have small : Y ≤ hi := Nat.sub_le _ _
      have cast : (Y:ℝ)≤hi := by exact_mod_cast small
      linarith only [cast,Nat.cast_nonneg (α:=ℝ) hi]) residual.ge
    (fun q hq => (Finset.notMem_empty q hq).elim) target
  have round := up_real ((Y-k)*hardReference (lo-1) k) Y (Nat.sub_pos_of_lt height)
  simpa only [Y,seedFee,Nat.cast_mul,Nat.cast_ofNat] using fee.trans round

/-- The empty marked prefix has an actual fee supplied by the checked hard column. -/
theorem quote_empty_prefix {n A lo hi p : ℕ}
    (large : 2^60≤n) (first : 25984≤lo) (order : lo≤hi) (last : hi≤29504) (span : hi≤lo+16)
    (band : InFiniteScore lo hi n) (prime : p.Prime) (cut : 8192≤p)
    (atMost : (p:ℝ)<edge (hi-416:ℕ)) (early : smallScore p≤lo-416) :
    (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p 8192 (2*hi:ℕ) (hi-416:ℕ)/(hi-416:ℕ) ≤
      emptyReferenceFee lo hi (smallScore p) := by
  let k := smallScore p
  let address := referenceAddress lo k
  have fit : lo≤33536 := by omega
  have bounded : k<hi-416 := (BuchstabTwoCut.score_lt_edge prime).mpr atMost
  have addressLive : address≤HalfTerminalQuadratic.terminalHigh := by
    unfold HalfTerminalQuadratic.terminalHigh address referenceAddress
    omega
  have cell : HalfTerminalQuadratic.TerminalCell lo ((8192:ℕ).primesBelow) p address := by
    apply reference_cell prime addressLive
    intro q hq
    obtain ⟨hq,qp⟩ := Nat.mem_primesBelow.mp hq
    exact (Nat.coprime_primes prime qp).mpr (ne_of_gt (hq.trans_le cut))
  have hard := (half_window_hard (A:=A) large fit band cell).1
  have nonneg : 0≤referenceResidual address := by
    unfold referenceResidual address referenceAddress
    omega
  refine quote_of_reference (level:=0) (B:=∅) (w:=fun _=>0) first order last prime atMost
    (by omega) (by simp) ?_ ?_
  · rw [signed_empty,Int.cast_mul,Int.cast_natCast]
    exact mul_le_mul_of_nonneg_left (by simpa [hardReference] using hard) (by exact_mod_cast nonneg)
  · simpa [hardReference] using hard

#print axioms residual_eq
#print axioms quote_of_reference
#print axioms reference_cell
#print axioms quote_seed_at_shifted_anchor
#print axioms quote_empty_prefix

end OppermannP2.HalfTerminalFive
