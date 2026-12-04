module

public import LegendreP2.ScoredSieveReplay
public meta import LegendreP2.ScoredSieveReplay

@[expose] public section

/-! The exact A8 recurrence with the integrated Chebyshev price. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi

open LegendreP2 Rosser.Groups Rosser.Groups.VectorWords Rosser.Groups.ModelBank
open DyadicRosserSchedule
open scoped Nat

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The eight entries round `1000 * 2^(r/8)` downward. -/
def fractionalSqrt (r : ℕ) : ℕ :=
  ([1000,1090,1189,1296,1414,1542,1681,1834] : List ℕ)[r]!

def errorWord (Q k : ℕ) : ℕ :=
  Elementary.up (63*k*1000*Q) (4000*fractionalSqrt (k%8)*2^(k/8))

def low (Q k : ℕ) : ℕ := Q/k - Elementary.up Q (2*k^2) - errorWord Q k

def high (Q k : ℕ) : ℕ :=
  Elementary.up Q k - Q/(2*k^2) + Elementary.up Q (3*k^3) + errorWord Q k

def repricedPacket (k : ℕ) : Packet := implicitPacket (2^min 50 (k/4)) (low Q k) (high Q k)

def hybridPacket (v : ℕ) : Packet :=
  if 101 ≤ v ∧ v ≤ 248 then repricedPacket (v-1) else widePacket v

def peaks : Array ℕ := scorePeaks% (include_str ".."/".."/"data"/"tail-a8-no-psi-peaks.rows")

def spec : Parameters := ⟨ScoredSieve.Model.levels, hybridPacket,
  fun v c => if v ≤ 100 then ScoredSieve.Model.spec.peak v c else peaks[v]?.getD 0,
  fun _ => 0⟩

def run (v : ℕ) := segment spec 0 0 ScoredSieve.Model.zero v

def state (v : ℕ) : Words := (run v).getD ScoredSieve.Model.zero

theorem run_eq_original {v : ℕ} (h : v ≤ 100) : run v = ScoredSieve.Model.run v := by
  induction v with
  | zero => rfl
  | succ v ih =>
    change (run v).bind (spec.advance (0+v+1) 0) =
      (ScoredSieve.Model.run v).bind (ScoredSieve.Model.spec.advance (0+v+1) 0)
    rw [Nat.zero_add, ih (by omega)]
    congr 1
    funext w
    have v' : v+1 ≤ 100 := by omega
    have outside : ¬(101 ≤ v+1 ∧ v+1 ≤ 248) := by omega
    dsimp only [Parameters.advance, spec, ScoredSieve.Model.spec, hybridPacket]
    rw [ite_eq_left v',ite_eq_right outside]

theorem advance {v n : ℕ} {w t : Words} (before : run v=some w)
    (block : segment spec 0 v w n=some t) : run (v+n)=some t := by
  unfold run
  rw [segment_append]
  change (run v).bind _=_
  rw [before]
  simpa only [zero_add,Option.bind_some] using block

theorem prior {Z v : ℕ} {w : Words} (done_ : run Z = some w) (le : v ≤ Z) :
    run v = some (state v) := by
  change segment spec 0 0 ScoredSieve.Model.zero Z = some w at done_
  rw [←Nat.add_sub_of_le le, segment_append] at done_
  cases e : run v with
  | none =>
    change segment spec 0 0 ScoredSieve.Model.zero v = none at e
    rw [e] at done_
    contradiction
  | some t => simp [state, e]

theorem step {Z v : ℕ} {w : Words} (done_ : run Z=some w) (lt : v<Z) :
    column (hybridPacket (v+1)) ScoredSieve.Model.levels (v+1) (spec.peak (v+1) 0) 0
      (state v) true = some (state (v+1)) := by
  have next := prior done_ (v:=v+1) (by omega)
  change (run v).bind _ = some (state (v+1)) at next
  rw [prior done_ lt.le] at next
  simpa only [Nat.zero_add,Option.bind_some,Parameters.advance,spec,beq_self_eq_true] using next

end OppermannP2.TailA8Repriced.NoFinitePsi
