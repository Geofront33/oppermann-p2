module

public import LegendreP2.RosserVectorLayers

@[expose] public section

namespace LegendreP2.Rosser.Groups.VectorWords
open FiniteSieve.SimdWords Finset

/-- Ordinary packets include the global tail price even after an early exit.
The extra term is harmless and reproduces the integer values in the paper. -/
def cppPad (c : Packet) (M : ℕ) :=
  let t:=terms c
  pad c M t+(if c.tail && decide (t<19) then Elementary.up (M*c.ell 18) (18*Q) else 0)

def capCheck (L M : ℕ) (a : Words) : Bool :=
  decide (M<radix) && (checkedSub L (splat L M) a.lower).isSome && (checkedSub L (splat L M) a.upper).isSome

theorem largest_check (L M seed : ℕ) (a : Words) (s:seed≤M) (ok:capCheck L M a=true) :
    largest L seed (a.cell L)≤M := by
  simp only [capCheck,Bool.and_eq_true,decide_eq_true_eq,Option.isSome_iff_exists] at ok
  obtain ⟨⟨small,⟨lo,hl⟩⟩,⟨hi,hh⟩⟩:=ok
  apply max_le s (Finset.sup_le ?_)
  intro j hj
  have i:rev L j<L:=by have t:=mem_range.mp hj;unfold rev;omega
  have l:=(checkedSub_get hl (rev L j)).1
  have r:=(checkedSub_get hh (rev L j)).1
  rw [digit_splat _ _ _ small,if_pos i] at l r
  exact max_le l r

private theorem up_mono {x y : ℕ} (h:x≤y) (d : ℕ) : Elementary.up x d≤Elementary.up y d :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h _) _)

private theorem pad_mono (c : Packet) {x y : ℕ} (h:x≤y) (t : ℕ) : pad c x t≤pad c y t := by
  unfold pad;split_ifs
  · exact up_mono (Nat.mul_le_mul_right _ h) _
  · exact le_rfl
  · exact up_mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)) _

private theorem qmul_mono {x y : ℕ} (h:x≤y) (d : ℕ) : qmul x d≤qmul y d := up_mono (Nat.mul_le_mul_right _ h) _

private theorem finish {L t d z old i : ℕ} {pen : Bool} (hi:i<L)
    (h:(if pen then mulUp L t d else some t)=some z) (prior:old≤digit t i) :
    (if pen then qmul old d else old)≤digit z i := by
  cases pen with
  | false=>
    have eq:t=z:=Option.some.inj h
    simpa only [Bool.false_eq_true,if_false,←eq] using prior
  | true=>
    have e:mulUp L t d=some z:=h
    simp only [if_true];rw [mulUp_get e hi]
    rw [show qmul d (digit t i)=qmul (digit t i) d by simp [qmul,Nat.mul_comm]]
    exact qmul_mono prior _

private theorem condition (f : Bool→ℕ) (g : ℕ→ℕ) (pen : Bool) :
    (if pen then g (f true) else f false)=(if pen then g (f pen) else f pen) := by cases pen <;>rfl

private theorem switch (c : Packet) (L v : ℕ) (a : NatTable) (pen b : Bool) (j : ℕ) :
    (if pen then rawError c v L a b j else update c v L a false b j)=
      if pen then qmul (update c v L a pen b j) c.rho else update c v L a pen b j := by
  unfold rawError
  exact condition (fun p=>update c v L a p b j) (fun t=>qmul t c.rho) pen

/-- A certified peak bounds both signs. Only its inequality is needed for
mathematical soundness. -/
def rawSide (c : Packet) (L v M : ℕ) (a : Words) (pen b : Bool) : Option ℕ := do
  if !(capCheck L M a) || (pen && decide (M<Q)) then none else
    let padNum:=cppPad c M
    if padNum≥radix then none else
      let w←accumulate c L v a pen b (terms c)
      let t←checkedAdd L w (splat L padNum)
      if pen then mulUp L t c.rho else pure t

theorem rawSide_get {c : Packet} {L v M : ℕ} {a : Words} {pen b : Bool} {z : ℕ}
    (base:c.ell 0=Q) (hv:0<v) (check:rawSide c L v M a pen b=some z) {j : ℕ} (hj:j<L) :
    (if pen then rawError c v L (a.cell L) b j else update c v L (a.cell L) false b j)≤digit z (rev L j) := by
  have ri:rev L j<L:=by unfold rev;omega
  unfold rawSide at check
  split at check
  · contradiction
  rename_i pass
  have input:capCheck L M a=true ∧ (pen=true → Q≤M):=by simpa using pass
  have seed:(if pen then Q else 0)≤M:=by
    cases pen with
    | false=>exact Nat.zero_le _
    | true=>exact input.2 rfl
  have cap:=largest_check L M (if pen then Q else 0) a seed input.1
  dsimp only at check
  split at check
  · contradiction
  rename_i passPad
  have padSmall:cppPad c M<radix:=Nat.lt_of_not_ge passPad
  cases eq:accumulate c L v a pen b (terms c) with
  | none=>simp [eq] at check
  | some w=>
    cases es:checkedAdd L w (splat L (cppPad c M)) with
    | none=>simp [eq,es] at check
    | some t=>
      rw [eq] at check
      change (checkedAdd L w (splat L (cppPad c M))).bind (fun u=>if pen then mulUp L u c.rho else some u)=some z at check
      rw [es] at check
      have stage:update c v L (a.cell L) pen b j≤digit t (rev L j):=by
        rw [checkedAdd_get es,accumulate_get base hv _ eq hj,digit_splat _ _ _ padSmall,if_pos ri]
        apply Nat.add_le_add_left
        exact (pad_mono c cap _).trans (Nat.le_add_right ..)
      rw [switch]
      exact finish ri check stage

/-- All chosen masks in the certificate are initial level intervals. -/
def post (L v cut : ℕ) (pen : Bool) (l u : ℕ) : Words :=
  if pen then ⟨mix (L-cut) l (splat L Q),u⟩ else ⟨above L (max v cut) l,u⟩

def column (c : Packet) (L v M cut : ℕ) (a : Words) (pen : Bool) : Option Words := do
  if c.ell 1=0 then return a
  let l←rawSide c L v M a pen false
  let u←rawSide c L v M a pen true
  return post L v cut pen l u

theorem column_skip {c : Packet} {L v M cut : ℕ} {a z : Words} {pen : Bool}
    (empty:c.ell 1=0) (h:column c L v M cut a pen=some z) : a=z := by simpa [column,empty] using h

theorem column_get {c : Packet} {L v M cut : ℕ} {a z : Words} {pen b : Bool}
    (base:c.ell 0=Q) (hv:0<v) (nonempty:c.ell 1≠0) (h:column c L v M cut a pen=some z)
    {j : ℕ} (hj:j<L) (legal:pen=true ∨ b=true ∨ v≤j) :
    (if !b && decide (j<cut) then if pen then Q else 0
      else if pen then rawError c v L (a.cell L) b j else update c v L (a.cell L) false b j)≤z.cell L b j := by
  have ri:rev L j<L:=by unfold rev;omega
  unfold column at h;rw [if_neg nonempty] at h
  cases el:rawSide c L v M a pen false with
  | none=>simp [el] at h
  | some l=>
    cases eu:rawSide c L v M a pen true with
    | none=>simp [el,eu] at h
    | some u=>
      simp [el,eu] at h;subst z
      have dl:=rawSide_get base hv el hj;have du:=rawSide_get base hv eu hj
      cases b with
      | true=>cases pen <;>simpa [post,Words.cell,Words.side] using du
      | false=>
        have sw:rev L j<L-cut ↔ cut≤j:=by unfold rev;omega
        cases pen with
        | true=>
          change _≤digit (mix (L-cut) l (splat L Q)) (rev L j)
          rw [mix_get,digit_splat _ _ _ (by decide),if_pos ri]
          by_cases edge:j<cut
          · simp [edge,mt sw.mp (Nat.not_le.mpr edge)]
          · simpa [edge,sw.mpr (le_of_not_gt edge)] using dl
        | false=>
          have vj:v≤j:=by simpa using legal
          change _≤digit (above L (max v cut) l) (rev L j)
          rw [above_get hj]
          by_cases e:j<cut
          · simp [e,Nat.not_le.mpr e]
          · simpa [e,vj,le_of_not_gt e] using dl

end LegendreP2.Rosser.Groups.VectorWords
