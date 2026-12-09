import RebasedOrdinary
import LegendreP2.SimdCachedOps

/-! Use the same signed scan after separating the coefficient cap from the
physical horizon. At rank j, terms past the last child never enter a bound. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebased.ExtendedHard

open LegendreP2 FiniteSieve Simd
open FiniteSieve.Packed (Pair)
open private unpack decode start_spec plusTerm_spec advance from LegendreP2.SimdStage
open private cappedLane from RebasedOrdinary

/-- Update just the prefix that can read the rank's child. -/
def extend (o : Ops) (length : ℕ) (g : Group) (w : Pair) (up : Bool)
    (rank : ℕ) (old : ℕ×ℕ) : Option (ℕ×ℕ) := do
  let active := length-rank*g.score
  let next ← plusTerm o active g w (flip up rank) rank (o.mix active old.1 0)
  let best ← choose o active (decide (legal up rank g.size)) (o.mix active old.2 0) next
  return (o.mix active next old.1,o.mix active best old.2)

def scans (o : Ops) (length : ℕ) (g : Group) (w : Pair) (up : Bool) : ℕ → Option (ℕ×ℕ)
  | 0 => start o length w up
  | j+1 => do
    let old ← scans o length g w up j
    extend o length g w up (j+1) old

def stage (o : Ops) (top cap : ℕ) (g : Group) (w : Pair) : Option Pair := do
  if g.size=0 then return w
  let length := top+1
  let ranks := min g.size (min (top/g.score) (cap/g.score))
  let upper ← scans o length g w true ranks
  let lower ← scans o length g w false ranks
  let positive ← o.sub length upper.2 (o.biasWord length)
  let negative ← o.sub length (o.biasWord length) lower.2
  return ⟨positive,negative⟩

private theorem extend_spec {o : Ops} (ok : Correct o) {length i : ℕ}
    (g : Group) (w : Pair) (up : Bool) (j : ℕ) {old next : ℕ×ℕ}
    (checked : extend o length g w up j old=some next) :
    unpack o next i = if i+j*g.score < length then
      advance Grid.Q g (wordTable o w) up i j (unpack o old i) else unpack o old i := by
  simp only [extend,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at checked
  obtain ⟨a,ha,b,hb,rfl⟩ := checked
  have read (x y : ℕ) : decode o (o.mix (length-j*g.score) x y) i =
      if i+j*g.score < length then decode o x i else decode o y i := by
    simp only [decode,ok.mix_get]
    by_cases live : i+j*g.score < length
    · simp only [live,ite_true,ite_eq_left (show i < length-j*g.score by omega)]
    · simp only [live,ite_false,ite_eq_right (show ¬i < length-j*g.score by omega)]
  by_cases live : i+j*g.score < length
  · have hi : i < length-j*g.score := by omega
    have term := plusTerm_spec ok hi g w (flip up j) j _ a ha
    rw [read,ite_eq_left live] at term
    simp only [unpack,read,ite_eq_left live,advance,term]
    by_cases valid : legal up j g.size
    · simp only [choose,decide_eq_true_eq.mpr valid,ite_true] at hb
      have minimum : decode o b i = min (decode o (o.mix (length-j*g.score) old.2 0) i) (decode o a i) := by
        simp only [decode,ok.min_get hb hi,Nat.cast_min,min_sub_sub_right]
      simp only [ite_eq_left valid,minimum,read,ite_eq_left live,term]
    · simp only [choose,decide_eq_false_iff_not.mpr valid,Bool.false_eq_true,ite_false,Option.some.injEq] at hb
      simp only [ite_eq_right valid,←hb,read,ite_eq_left live]
  · simp only [unpack,read,ite_eq_right live]

private theorem scans_spec {o : Ops} (ok : Correct o) {top i : ℕ} (inside : i ≤ top)
    (g : Group) (positive : 0 < g.score) (w : Pair) (up : Bool) (j : ℕ) (out : ℕ×ℕ)
    (checked : scans o (top+1) g w up j=some out) :
    unpack o out i = scan Grid.Q g (wordTable o w) up i (min j ((top-i)/g.score)) := by
  induction j generalizing out with
  | zero =>
    simpa only [unpack,scans,min_eq_left (Nat.zero_le _),scan] using
      start_spec ok (Nat.lt_succ_of_le inside) w up out checked
  | succ j ih =>
    simp only [scans,bind,Option.bind_eq_some_iff] at checked
    obtain ⟨old,prior,next⟩ := checked
    rw [extend_spec ok g w up (j+1) next,ih _ prior]
    by_cases live : j+1 ≤ (top-i)/g.score
    · have product := (Nat.le_div_iff_mul_le positive).mp live
      rw [ite_eq_left (by omega),min_eq_left live,min_eq_left (by omega : j ≤ (top-i)/g.score)]
      rfl
    · have product : ¬(j+1)*g.score ≤ top-i := fun h => live ((Nat.le_div_iff_mul_le positive).mpr h)
      rw [ite_eq_right (by omega),min_eq_right (by omega : (top-i)/g.score ≤ j+1),
        min_eq_right (by omega : (top-i)/g.score ≤ j)]

theorem stage_agrees {o : Ops} (ok : Correct o) {reference cap : ℕ} {g : Group}
    (positive : 0 < g.score) {old next : Pair}
    (checked : stage o (reference+511) cap g old=some next) :
    Agrees o (reference+511) (cappedStep Grid.Q reference cap g (wordTable o old)) next := by
  intro i inside
  have live := Nat.lt_succ_of_le inside
  by_cases empty : g.size=0
  · simp only [stage,ite_eq_left empty,pure,Option.some.injEq] at checked
    subst next
    simp [cappedStep,cappedLane,empty,Table.atSign]
  · simp only [stage,ite_eq_right empty,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at checked
    obtain ⟨p,hp,n,hn,a,ha,c,hc,rfl⟩ := checked
    have up := congrArg Prod.snd (scans_spec ok inside g positive old true _ p hp)
    have down := congrArg Prod.snd (scans_spec ok inside g positive old false _ n hn)
    have bound : (reference+511-i)/g.score ≤ (reference+511)/g.score :=
      Nat.div_le_div_right (Nat.sub_le _ _)
    have ranks : min (min g.size (min ((reference+511)/g.score) (cap/g.score))) ((reference+511-i)/g.score) =
        min g.size (min ((reference+511-i)/g.score) (cap/g.score)) := by
      rw [min_assoc,min_right_comm ((reference+511)/g.score),min_eq_right bound]
    simp only [unpack,ranks] at up down
    obtain ⟨upper,ha'⟩ := ok.sub_get ha live
    obtain ⟨lower,hc'⟩ := ok.sub_get hc live
    have ap : (o.get a i:ℤ) = decode o p.2 i := by
      rw [ha',Int.natCast_sub upper,ok.bias_get live]
      rfl
    have cn : -(o.get c i:ℤ) = decode o n.2 i := by
      rw [hc',Int.natCast_sub lower,ok.bias_get live]
      unfold decode
      ring
    simpa only [wordTable,cappedStep,cappedLane,ite_eq_right empty] using
      And.intro (up.symm.trans ap.symm) (down.symm.trans cn.symm)

#print axioms stage_agrees

end OppermannP2.HalfTerminalQuadratic.Rebased.ExtendedHard
