import OppermannP2.HalfTerminalQuadraticWheel
import OppermannP2.HalfTerminalQuadraticUpdate
import LegendreP2.GreavesFirstHard
import LegendreP2.SimdCachedOps

/-! Replay the hard cutoff from the checked one-score bins in the prime bank. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay

open Finset LegendreP2 LegendreP2.FiniteSieve
open FiniteSieve.Packed (Pair)
open Greaves.First (prior cell prior_union bucket_disjoint cell_certificate)
open Greaves.Wheel.Full (primes)
open HalfJoint (hardMass)

set_option maxRecDepth 30000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 3000

def group (score : ℕ) : Group := (cell score (score+1)).group

def masks : Simd.Cache.Masks := Simd.Cache.make (terminalHigh+1)
def ops : Simd.Ops := Simd.Cache.words (terminalHigh+1) masks

theorem ops_eq : ops = Simd.leanWords := Simd.Cache.words_eq (terminalHigh+1)

def scan (start : ℕ) (count : ℕ) (input : Pair) : Option Pair :=
  match count with
  | 0 => some input
  | i+1 => (scan start i input).bind (Simd.stage ops terminalHigh (group (start+i)))

theorem scan_join {start n m : ℕ} {before middle after : Pair}
    (left : scan start n before=some middle) (right : scan (start+n) m middle=some after) :
    scan start (n+m) before=some after := by
  induction m generalizing after with
  | zero =>
    change some middle=some after at right
    rw [Nat.add_zero, left, right]
  | succ m ih =>
    rw [scan,Option.bind_eq_some_iff] at right
    obtain ⟨mid, moves, last⟩ := right
    have through := ih moves
    rw [Nat.add_succ,scan,through]
    simpa [Nat.add_assoc] using last

abbrev Sound (n A lower : ℕ) (P : Finset ℕ) (words : Pair) : Prop :=
  ∀ {d s}, TerminalCell lower P d s →
    HalfJoint.hardMass Grid.Q n A d P ≤ (SimdWords.digit words.a s:ℤ) ∧
    -HalfJoint.hardMass Grid.Q n A d P ≤ -(SimdWords.digit words.b s:ℤ)

private theorem strict_edge {p score : ℕ} (known : p^128 < 2^score) :
    (p:ℝ) < Cutpoints.edge score := by
  have le := (scored_iff p score).mp known.le
  refine lt_of_le_of_ne le ?_
  intro eq
  have e := congrArg (fun x : ℝ => x^128) eq
  rw [show (Cutpoints.edge score)^128 = (2:ℝ)^score by
    unfold Cutpoints.edge
    rw [←Real.rpow_mul_natCast (by norm_num),show (score:ℝ)/128*↑(128:ℕ)=score by push_cast; ring,
      Real.rpow_natCast]] at e
  exact known.ne (by exact_mod_cast e)

theorem wheel_prior : prior 448 = primes := by
  have lo : (11:ℝ) < Cutpoints.edge 448 := strict_edge (p:=11) (by decide +kernel)
  have hi : Cutpoints.edge 448 < (12:ℝ) := by
    by_contra! reverse
    have wrong := (scored_iff 12 448).mpr reverse
    exact (by decide +kernel : ¬12^128 ≤ (2:ℕ)^448) wrong
  have stop : ⌈Cutpoints.edge 448⌉₊=12 := by
    have l := Nat.lt_ceil.mpr (show ((11:ℕ):ℝ)<Cutpoints.edge 448 from lo)
    have u := Nat.ceil_le.mpr (show Cutpoints.edge 448≤((12:ℕ):ℝ) from hi.le)
    omega
  unfold prior
  change (⌈Cutpoints.edge 448⌉₊).primesBelow=primes
  rw [stop]
  decide +kernel

private theorem seed_sound_of_wheel {n A lower : ℕ} {words : Pair}
    (wheel : ∀ {d s}, TerminalCell lower primes d s →
      hardMass Grid.Q n A d primes ≤ terminalWheel.pos s ∧
        -hardMass Grid.Q n A d primes ≤ terminalWheel.neg s)
    (loaded : Simd.Agrees Simd.words terminalHigh terminalWheel words) :
    Sound n A lower (prior 448) words := by
  rw [wheel_prior]
  intro d s c
  obtain ⟨p,m⟩ := loaded s c.live
  have h := wheel c
  rw [p,m] at h
  simpa only [Simd.wordTable,Simd.words,Int.cast_neg] using h

theorem seed_sound {n A lower upper : ℕ} {words : Pair}
    (large : 2^60≤n) (fit : lower≤33536) (row : InFiniteScore lower upper n)
    (loaded : Simd.Agrees Simd.words terminalHigh terminalWheel words) :
    Sound n A lower (prior 448) words :=
  seed_sound_of_wheel (terminalWheel_sound large fit row) loaded

theorem seed_sound_of_width_score {n A lower : ℕ} {words : Pair}
    (fit : lower ≤ 33536) (room : 2^lower ≤ (2 * halfRadius n)^128)
    (loaded : Simd.Agrees Simd.words terminalHigh terminalWheel words) :
    Sound n A lower (prior 448) words :=
  seed_sound_of_wheel (terminalWheel_sound_of_width_score fit room) loaded

theorem step_sound {score n A lower : ℕ} {before after : Pair}
    (fits : score+1≤2816) (prev : Sound n A lower (prior score) before)
    (checked : Simd.stage ops terminalHigh (group score) before=some after) :
    Sound n A lower (prior (score+1)) after := by
  rw [ops_eq,Simd.leanWords_eq] at checked
  have same : Simd.Agrees Simd.words terminalHigh (Simd.wordTable Simd.words before) before := by
    intro _ _
    exact ⟨rfl,rfl⟩
  have read := Simd.stage_agrees Simd.words_correct (show 0<(group score).score by
    rw [show (group score).score=score+1 by rfl]
    omega) same checked
  have cert := cell_certificate (upper:=terminalHigh) (a:=score) (b:=score+1) (by omega) fits
  intro d s c
  rw [←prior_union (Nat.le_succ score)] at c ⊢
  have result := terminal_hard_step_sound (n:=n) (A:=A) (g:=group score) (by decide) cert bucket_disjoint.symm
    (fun _ hp => (Nat.mem_primesBelow.mp hp).2) c (Simd.wordTable Simd.words before)
    (fun c' => by simpa only [Simd.wordTable,Simd.words,Int.cast_neg] using prev c')
  obtain ⟨p,m⟩ := read s c.live
  rw [p,m] at result
  simpa only [Simd.wordTable,Simd.words,Int.cast_neg] using result

theorem scan_sound {start count n A lower : ℕ} {before after : Pair}
    (fits : start+count≤2816) (prev : Sound n A lower (prior start) before)
    (checked : scan start count before=some after) : Sound n A lower (prior (start+count)) after := by
  induction count generalizing after with
  | zero =>
    change some before=some after at checked
    obtain rfl := Option.some.inj checked
    exact prev
  | succ j ih =>
    rw [scan,Option.bind_eq_some_iff] at checked
    obtain ⟨mid,left,right⟩ := checked
    change Sound n A lower (prior (start+j+1)) after
    exact step_sound (n:=n) (A:=A) (by omega) (ih (by omega) left) right

/-- The exact hard cutoff in the terminal calculation is below two to power twelve and a half. -/
theorem cutoff_eq : prior 1600 = (5793:ℕ).primesBelow := by
  have lo : (5792:ℝ) < Cutpoints.edge 1600 := strict_edge (p:=5792) (by decide +kernel)
  have hi : Cutpoints.edge 1600 < (5793:ℝ) := by
    by_contra! reverse
    exact (by decide +kernel : ¬5793^128 ≤ (2:ℕ)^1600) ((scored_iff 5793 1600).mpr reverse)
  have l := Nat.lt_ceil.mpr (show ((5792:ℕ):ℝ)<Cutpoints.edge 1600 from lo)
  have u := Nat.ceil_le.mpr (show Cutpoints.edge 1600≤((5793:ℕ):ℝ) from hi.le)
  unfold prior
  change (⌈Cutpoints.edge 1600⌉₊).primesBelow=_
  rw [show ⌈Cutpoints.edge 1600⌉₊=5793 by omega]

#print axioms scan_sound
#print axioms cutoff_eq

end OppermannP2.HalfTerminalQuadratic.HardReplay
