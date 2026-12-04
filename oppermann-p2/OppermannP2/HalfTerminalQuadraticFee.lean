import OppermannP2.HalfTerminalQuadraticTransition
import OppermannP2.HalfTerminalBatch
import OppermannP2.HalfJointFee

/-! Read a terminal marked column at a certified offset in the physical row. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open Greaves (score)
open Cutpoints (edge)
open LegendreP2.Joint (linear hits)
open SieveMass (halfInterval)

set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

def readCharge (t : TerminalWords) (Y k s : ℕ) : ℤ :=
  t.marks 0 s true +
    linear ((Y:ℤ)-k-channelResidual s 0) (t.hard.pos s) (t.hard.neg s)

theorem fee_of_terminal_words {Q n A lower level z Y J p s f : ℕ} {initial : Bool}
    {B : Finset ℕ} {w : ℕ → ℝ} {t : TerminalWords}
    (zpos : 0 < z) (ypos : 0 < Y) (prime : p.Prime) (roughPrime : z ≤ p)
    (lastPrime : (p:ℝ) < edge Y) (before : level ≤ smallScore p)
    (address : 33536-lower+(smallScore p+1) ≤ s) (live : s ≤ terminalHigh)
    (space : 2*level+Y ≤ J) (rough : (J:ℝ)-2*Y ≤ score z)
    (members : ∀ q∈B, q.Prime ∧ q<p ∧ score q<level ∧ score q-((J:ℝ)-2*Y) ≤ w q)
    (state : t.Sound Q n A lower level initial z.primesBelow B w)
    (quoted : readCharge t Y (smallScore p) s ≤ (Y:ℤ)*f) :
    (p:ℝ)*((Q:ℝ)/width n)*localFee n A p z J Y/Y ≤ f := by
  let k := smallScore p
  have inRow : k < Y := (BuchstabTwoCut.score_lt_edge prime).mpr lastPrime
  have below : edge k ≤ p :=
    le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge prime).mpr (lt_irrefl k))
  have scoreStart := (Joint.Packed.in_bucket_score (Joint.Packed.bucket_mem.mpr
    ⟨prime,below,(BuchstabTwoCut.score_lt_edge prime).mp (Nat.lt_succ_self k)⟩)).1
  have primeCap : p^128 ≤ 2^(k+1) := Nat.lt_log2_self.le
  have places : 33536-lower+(k+1) ≤ s := address
  have coprimeScore : k+1 ≤ s-(33536-lower) := by omega
  have cell : TerminalCell lower (z.primesBelow∪B) p s := by
    refine ⟨prime.pos,live,by omega,primeCap.trans (Nat.pow_le_pow_right (by decide) coprimeScore),?_⟩
    intro q hq
    rcases mem_union.mp hq with small | medium
    · obtain ⟨lt,qp⟩ := Nat.mem_primesBelow.mp small
      exact (Nat.coprime_primes prime qp).mpr (ne_of_gt (lt.trans_le roughPrime))
    · exact (Nat.coprime_primes prime (members q medium).1).mpr (ne_of_gt (members q medium).2.1)
  obtain ⟨pos,neg⟩ := state.hard cell
  have old := state.marked (m:=0) cell (by decide) (Or.inr (by omega)) true
  have translation : (channelResidual s 0:ℝ)+(((Y:ℤ)-k-channelResidual s 0:ℤ):ℝ) = (Y:ℝ)-k := by
    push_cast
    ring
  have raw : signed Q n A p (jointWeight n A z.primesBelow B w ((Y:ℝ)-k)) true ≤
      readCharge t Y k s := by
    rw [←translation]
    exact signed_translate_bound (increment:=(Y:ℤ)-k-channelResidual s 0) old pos neg
  have rounded : (readCharge t Y k s:ℝ) ≤ (Y:ℝ)*f := by exact_mod_cast quoted
  have enough : 2*(level:ℝ) ≤ J-Y := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast space
  have base := fee_of_half_state zpos rough scoreStart (by exact_mod_cast inRow.le)
    enough le_rfl members (raw.trans rounded)
  exact base.trans_eq (mul_div_cancel_left₀ (f:ℝ) (by exact_mod_cast ypos.ne'))

theorem physical_score_cap {n A lower upper m : ℕ}
    (row : InFiniteScore lower upper n)
    (side : A=n^2 ∨ A=n*(n+1)) (member : m∈halfInterval n A) :
    m^128 ≤ 2^(2*upper) := by
  have span : 2*halfRadius n ≤ n := by unfold halfRadius; omega
  have inside : m < A+2*halfRadius n := (mem_Ioo.mp member).2
  have major : A+n ≤ (n+1)^2 := by
    have square : (n+1)^2=n^2+2*n+1 := by ring
    rcases side with rfl | rfl
    · rw [square]
      omega
    · rw [Nat.mul_add,Nat.mul_one,square,Nat.pow_two]
      omega
  calc
    m^128 ≤ ((n+1)^2)^128 :=
      Nat.pow_le_pow_left (inside.le.trans ((Nat.add_le_add_left span A).trans major)) 128
    _ = ((n+1)^128)^2 := by rw [←pow_mul,←pow_mul]
    _ ≤ ((2:ℕ)^upper)^2 := Nat.pow_le_pow_left row.2 2
    _ = 2^(2*upper) := by rw [←pow_mul,Nat.mul_comm upper]

theorem hit_limit {n A lower upper m cap minScore : ℕ} {B : Finset ℕ}
    (row : InFiniteScore lower upper n) (scope : upper ≤ cap)
    (side : A=n^2 ∨ A=n*(n+1)) (member : m∈halfInterval n A)
    (pos : 0 < minScore) (primes : ∀ p∈B, p.Prime)
    (fromScore : ∀ p∈B, 2^minScore ≤ p^128) :
    (hits B m).card ≤ (2*cap)/minScore := by
  have large : 0 < m := (Nat.zero_le A).trans_lt (mem_Ioo.mp member).1
  have full := (physical_score_cap row side member).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ scope))
  have total := HalfTerminalBatch.dividingScore_sum (fixed:=0) (d:=1) (extent:=2*cap)
    (fun _ => minScore) large (one_dvd m) (by simpa using full) (by decide)
    primes (fun _ _ => Nat.coprime_one_left _) fromScore
  simp only [sum_const,nsmul_eq_mul,Nat.sub_zero] at total
  exact (Nat.le_div_iff_mul_le pos).mpr total

#print axioms fee_of_terminal_words
#print axioms hit_limit

end OppermannP2.HalfTerminalQuadratic
