module

public import LegendreP2.RosserVectorWords
public import LegendreP2.RosserModelStage

@[expose] public section

namespace LegendreP2.Rosser.Groups.VectorWords
open FiniteSieve.SimdWords Finset

structure Words where
  lower : ℕ
  upper : ℕ
  deriving DecidableEq

def Words.side (a : Words) (b : Bool) := if b then a.upper else a.lower

def Words.cell (a : Words) (L : ℕ) (b : Bool) (j : ℕ) := digit (a.side b) (rev L j)

def first (v n : ℕ) (b : Bool) :=
  if n=1 ∧ b=false then 0 else (n+1+(if n%2=b.toNat then 1 else 0))*v+1

def failLow (v n : ℕ) := if n≤2 then 0 else n*v+1

theorem first_iff {v j n : ℕ} (hv:0<v) (hn:0<n) (b : Bool) :
    first v n b≤j ↔ n≤depth v b j := by
  rw [cpp_gate hv hn,first];split <;>rename_i h <;>simp [h]

theorem fail_iff {v j n : ℕ} (hv:0<v) (hn:0<n) (b : Bool) :
    (n%2=b.toNat ∧ failLow v n≤j ∧ j<(n+2)*v+1) ↔ n=depth v b j+1 := by
  rw [first_failure hv hn,failLow];split <;>rename_i h <;>simp [h]

private theorem mul_Q (a : ℕ) : qmul Q a=a := by
  unfold qmul Elementary.up
  have pos:=qpos
  rw [show Q*a+Q-1=(Q-1)+Q*a by omega,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (by omega),zero_add]

/-- A SIMD word contains all levels of one sign, in reversed order. The
uncut first lower selection reads the saturated zero level as in add_score. -/
def layer (c : Packet) (L v n : ℕ) (a : Words) (pen b : Bool) : Option ℕ := do
  if n=0 then return a.side b
  let w←mulUp L (shifted L (a.side (phase b n)) (n*v)) (c.ell n)
  let live:=above L (first v n b) w
  if pen && decide (n%2=b.toNat) then
    if c.fail n≥radix then none else
      checkedAdd L live (slab L (failLow v n) ((n+2)*v+1) (splat L (c.fail n)))
  else return live

theorem layer_get {c : Packet} {L v n : ℕ} {a : Words} {pen b : Bool} {z : ℕ}
    (base:c.ell 0=Q) (hv:0<v) (check:layer c L v n a pen b=some z) {j : ℕ} (hj:j<L) :
    digit z (rev L j)=price c (fun i=>a.cell L (phase b i) (j-i*v)) pen (depth v b j) n := by
  have ri:rev L j<L:=by unfold rev;omega
  by_cases zn:n=0
  · subst n;simp [layer] at check;subst z
    simp [price,base,mul_Q,Words.cell,phase]
  have pos:0<n:=by omega
  unfold layer at check;simp only [if_neg zn] at check
  cases ew:mulUp L (shifted L (a.side (phase b n)) (n*v)) (c.ell n) with
  | none=>simp [ew] at check
  | some w=>
    rw [ew] at check
    change (if pen && decide (n%2=b.toNat) then
      if c.fail n≥radix then none else checkedAdd L (above L (first v n b) w)
        (slab L (failLow v n) ((n+2)*v+1) (splat L (c.fail n)))
      else some (above L (first v n b) w))=some z at check
    have wg:=mulUp_get ew ri
    rw [shifted_get hj] at wg
    have live:digit (above L (first v n b) w) (rev L j)=
        if n≤depth v b j then qmul (c.ell n) (a.cell L (phase b n) (j-n*v)) else 0 := by
      rw [above_get hj,wg];by_cases ok:n≤depth v b j <;>simp [ok,(first_iff hv pos b).mpr,mt (first_iff hv pos b).mp,Words.cell]
    by_cases ok:pen && decide (n%2=b.toNat)
    · rw [if_pos ok] at check
      split at check
      · contradiction
      rename_i cap
      have small:c.fail n<radix:=Nat.lt_of_not_ge cap
      rw [checkedAdd_get check _,live,slab_get hj,digit_splat _ _ _ small,if_pos ri]
      obtain ⟨p,eq⟩:=Bool.and_eq_true_iff.mp ok
      have parity:=of_decide_eq_true eq
      have ff:failLow v n≤j ∧ j<(n+2)*v+1 ↔ n=depth v b j+1 := by simpa [parity] using fail_iff (j:=j) hv pos b
      by_cases can:n≤depth v b j
      · have no:n≠depth v b j+1:=by omega
        rw [if_pos can,if_neg (mt ff.mp no),price,if_pos can,add_zero]
      · rw [if_neg can,price,if_neg can,p,zero_add]
        by_cases last:n=depth v b j+1
        · rw [if_pos (ff.mpr last)];simp [last]
        · rw [if_neg (mt ff.mp last)];simp [last]
    · rw [if_neg ok] at check
      have er:=Option.some.inj check;subst z;rw [live,price]
      split
      · rfl
      · rename_i dead
        have x:¬(pen && decide (n=depth v b j+1))=true := by
          intro bad
          obtain ⟨p,endAt⟩:=Bool.and_eq_true_iff.mp bad
          exact ok (Bool.and_eq_true_iff.mpr ⟨p,decide_eq_true ((first_failure hv pos b).mp (of_decide_eq_true endAt)).1⟩)
        simp [x]

def accumulate (c : Packet) (L v : ℕ) (a : Words) (pen b : Bool) : ℕ→Option ℕ
  | 0=>some 0
  | n+1=>do
    let w←accumulate c L v a pen b n
    let d←layer c L v n a pen b
    checkedAdd L w d

theorem accumulate_get {c : Packet} {L v : ℕ} {a : Words} {pen b : Bool} (base:c.ell 0=Q)
    (hv:0<v) (n : ℕ) {z : ℕ} (check:accumulate c L v a pen b n=some z) {j : ℕ} (hj:j<L) :
    digit z (rev L j)=∑i∈range n,price c (fun t=>a.cell L (phase b t) (j-t*v)) pen (depth v b j) i := by
  induction n generalizing z with
  | zero=>simp [accumulate] at check;subst z;simp [digit]
  | succ n ih=>
    unfold accumulate at check
    cases a0:accumulate c L v a pen b n with
    | none=>simp [a0] at check
    | some w=>
      cases a1:layer c L v n a pen b with
      | none=>simp [a0,a1] at check
      | some u=>
        simp only [a0,a1,Option.bind_some] at check
        rw [checkedAdd_get check,ih a0,layer_get base hv a1 hj,sum_range_succ]

end LegendreP2.Rosser.Groups.VectorWords
