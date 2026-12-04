import OppermannP2.HalfTablePacked
import OppermannP2.Analytic.SchoenfeldQuarterMass

/-! Replay the packed D3 table with the checked quarter-block prices. -/

namespace OppermannP2.HalfTable.Packed

open Finset LegendreP2

def stepQuarter (K a : ℕ) (w : Rows) : Option Rows :=
  if quarterCharge a < scale then stage K (4*(a+1)) (quarterCharge a) none w else none

def runQuarter (K start : ℕ) : ℕ → Rows → Option Rows
  | 0,w => some w
  | k+1,w => (runQuarter K start k w).bind (stepQuarter K (start+k))

private theorem runQuarter_append (K start a b : ℕ) (w : Rows) :
    runQuarter K start (a+b) w =
      (runQuarter K start a w).bind (runQuarter K (start+a) b) := by
  induction b with
  | zero => simp [runQuarter]
  | succ b ih =>
    rw [Nat.add_succ,runQuarter.eq_2,ih,Option.bind_assoc]
    congr 1
    funext x
    rw [runQuarter.eq_2,Nat.add_assoc start a b]

theorem runQuarter_join (K start a b : ℕ) (w x y : Rows)
    (first : runQuarter K start a w=some x) (last : runQuarter K (start+a) b x=some y) :
    runQuarter K start (a+b) w=some y := by
  simpa only [runQuarter_append,first,Option.bind_some] using last

theorem stepQuarter_sound {offset n left K a : ℕ} {w r : Rows}
    (ha : 88 ≤ a) (old : Bounds offset n left K (quarterPrefix a) (read w))
    (step : stepQuarter K a w=some r) : Bounds offset n left K (quarterPrefix (a+1)) (read r) := by
  by_cases fits : quarterCharge a < scale
  · have packed : stage K (4*(a+1)) (quarterCharge a) none w=some r :=
      by simpa only [stepQuarter,ite_eq_left fits] using step
    have hv : 0<4*(a+1) := by omega
    intro d s hd hs live
    rw [stage_digits hv packed false live,stage_digits hv packed true live]
    have mass : (scale:ℝ)*∑ p∈DyadicPrimeMass.block a (a+1),(p:ℝ)⁻¹ ≤ quarterCharge a :=
      by simpa only [one_div] using quarterCharge_sound ha
    exact nextWide_sound_of_charge ha mass fits old d s hd hs live
  · simp only [stepQuarter,ite_eq_right fits] at step
    cases step

theorem runQuarter_sound {offset n left K start steps : ℕ} {w r : Rows}
    (hs : 88 ≤ start) (old : Bounds offset n left K (quarterPrefix start) (read w))
    (run : runQuarter K start steps w=some r) : Bounds offset n left K (quarterPrefix (start+steps)) (read r) := by
  induction steps generalizing r with
  | zero =>
    obtain rfl : w=r := by simpa [runQuarter] using run
    simpa using old
  | succ k ih =>
    rw [runQuarter,Option.bind_eq_some_iff] at run
    obtain ⟨t,prior,step⟩ := run
    simpa only [Nat.add_assoc] using stepQuarter_sound (show 88 ≤ start+k by omega) (ih prior) step

def replayQuarter (K master steps first : ℕ) : Option Rows :=
  (seed K master first).bind (runSmall K CompletePrimes.limit 56 296) |>.bind (runQuarter K 88 steps)

theorem replayQuarter_join (K master steps first : ℕ) (w x y : Rows)
    (base : seed K master first=some w) (small : runSmall K CompletePrimes.limit 56 296 w=some x)
    (large : runQuarter K 88 steps x=some y) : replayQuarter K master steps first=some y := by
  simp only [replayQuarter,base,small,large,Option.bind_some]

theorem replayQuarter_sound {n left a master K steps first : ℕ} {r : Rows}
    (hn : 2^48 ≤ n) (hm : a ≤ master) (height : 2^a ≤ ((n+1)^2-1)^4)
    (hK : first+K ≤ 2*master+49) (hFirst : first ≤ 2*(master-a)+16)
    (run : replayQuarter K master steps first=some r) :
    Bounds (2*(master-a)+16-first) n left K (quarterPrefix (88+steps)) (read r) := by
  simp only [replayQuarter,Option.bind_eq_some_iff] at run
  obtain ⟨mid,⟨w,init,small⟩,wide⟩ := run
  have seeded := seed_bounds (left:=left) hn hm height hK hFirst init
  rw [←smallPrefix_seed le_rfl (by decide : 12 ≤ CompletePrimes.limit)] at seeded
  have base := runSmall_sound le_rfl seeded small
  rw [show 56+296=352 by decide,smallWide_join] at base
  exact runQuarter_sound le_rfl base wide

#print axioms replayQuarter_sound

end OppermannP2.HalfTable.Packed
