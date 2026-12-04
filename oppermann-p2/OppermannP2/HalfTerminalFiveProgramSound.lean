import OppermannP2.HalfTerminalFiveProgram

/-! The packed instructions evaluate the already proved scalar prices. -/

namespace OppermannP2.HalfTerminalFive.Program

open Finset LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Terminal.Machine (unitValue)
open LegendreP2.Joint.Packed (Expr scalarTerm bias)
open LegendreP2.Joint (linear)
open LegendreP2.Joint.Direct25 (term)
open HalfTerminalQuadratic (terminalHigh)

set_option maxRecDepth 9000

structure Reads (g : Group) (old : State) (base : Table) (initial : Bool) (previous : ℤ)
    (env : ℕ → ℕ → ℕ) : Prop where
  baseHard : ∀ s, s ≤ terminalHigh → (env 0 s:ℤ)=base.pos s ∧ -(env 1 s:ℤ)=base.neg s
  oldHard : ∀ s, s ≤ terminalHigh → (env 2 s:ℤ)=old.hard.pos s ∧ -(env 3 s:ℤ)=old.hard.neg s
  next : ∀ s, s ≤ terminalHigh →
    let hard := step Grid.Q terminalHigh g old.hard
    (env 4 s:ℤ)=hard.pos s ∧ -(env 5 s:ℤ)=hard.neg s
  center : ∀ up s, s ≤ terminalHigh → (env (centerSlot up) s:ℤ)-bias=old.center up s
  right : ∀ up s, s ≤ terminalHigh →
    (env (rightSlot up) s:ℤ)-bias=old.right base initial previous s up
  extra : ∀ j, j ≤ 3 → ∀ s, s ≤ terminalHigh →
    (env (10+j) s:ℤ)=addterm Grid.Q g (old.hard.pos s) (j+1)
  zero : ∀ s,env 14 s=0

private theorem res_at (env : ℕ → ℕ → ℕ) (s c : ℕ) :
    unitValue env count s (res c)=referenceResidual s+832*(c:ℤ) := by
  simp only [res,unitValue,referenceResidual]
  ring

theorem right_at {old : State} {base : Table} {initial : Bool} {previous : ℤ} {env : ℕ → ℕ → ℕ}
    {s : ℕ} (fits : s ≤ terminalHigh) (nonnegative : 0 ≤ previous)
    (seed : (env 0 s:ℤ)=base.pos s)
    (hard : (env 2 s:ℤ)=old.hard.pos s ∧ -(env 3 s:ℤ)=old.hard.neg s)
    (center : (env 6 s:ℤ)-bias=old.center true s) :
    unitValue env count s (rightPrice initial previous)=old.right base initial previous s true := by
  have below : s<count := fits.trans_lt (by decide)
  cases initial
  · simp only [rightPrice,unitValue,ite_eq_right Bool.false_ne_true,State.right,
      ite_true,Nat.add_zero,ite_eq_left below,hard.1,hard.2,center,res_at,
      rightUpper,Int.ofNat_eq_natCast,Int.natCast_one,mul_one]
    rw [show linear previous (env 0 s) (-(env 1 s:ℤ))=previous*base.pos s by
      simp only [linear,ite_eq_left nonnegative,seed]]
  · simp only [rightPrice,unitValue,State.right,ite_true,Nat.add_zero,hard.1,hard.2,res_at,
      Int.ofNat_eq_natCast,Int.natCast_one,mul_one]

private theorem fallback_at {g : Group} {old : State} {base : Table} {initial : Bool} {previous : ℤ}
    {env : ℕ → ℕ → ℕ} (reads : Reads g old base initial previous env)
    {s c : ℕ} (fits : s ≤ terminalHigh) (rebate : 832 ≤ g.score) (up : Bool) :
    unitValue env count s (fallback g c up)=
      let a := referenceResidual s+832*(c:ℤ)
      let b := (g.score:ℤ)-832
      let hard := step Grid.Q terminalHigh g old.hard
      if up then b*base.pos s+linear (a-b) (hard.pos s) (hard.neg s)
      else linear (-a) (hard.pos s) (hard.neg s) := by
  have bPos : 0 ≤ (g.score:ℤ)-832 := by omega
  have bound := reads.next s fits
  dsimp only at bound
  cases up <;>
    simp only [fallback,unitValue,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero,
      res_at,bound.1,bound.2,zero_sub,show linear ((g.score:ℤ)-832) (env 0 s) (-(env 1 s:ℤ))=
        ((g.score:ℤ)-832)*base.pos s by simp only [linear,ite_eq_left bPos,(reads.baseHard s fits).1]]

private theorem layer_at {g : Group} {old : State} {base : Table} {initial : Bool} {previous : ℤ}
    {env : ℕ → ℕ → ℕ} (reads : Reads g old base initial previous env)
    {s c i : ℕ} (fits : s+i*g.score ≤ terminalHigh) (up : Bool) :
    unitValue env count s (layer g c up i)=
      term Grid.Q g (layerQuote c up (old.column base initial previous s c up)
        (fun j => old.right base initial previous (s+j*g.score))
        (fun j => old.hard.pos (s+j*g.score)) (fun j => old.hard.neg (s+j*g.score))) i := by
  have below : s+i*g.score<count := fits.trans_lt (by decide)
  by_cases zero : i=0
  · subst i
    have hx : s ≤ terminalHigh := by simpa using fits
    unfold layer layerQuote State.column
    by_cases central : c=0
    · simpa only [ite_true,central,unitValue,Nat.add_zero,ite_eq_left (hx.trans_lt (by decide) : s<count),term]
        using reads.center up s hx
    · simpa only [ite_true,central,ite_false,unitValue,Nat.add_zero,ite_eq_left (hx.trans_lt (by decide) : s<count),term]
        using reads.right up s hx
  · obtain ⟨pos,neg⟩ := reads.oldHard _ fits
    simp only [layer,layerQuote,term,zero,ite_false,unitValue,ite_eq_left below,
      reads.right _ _ fits,pos,neg,scalarTerm,addterm,signedShift]

private theorem accumulation_at {g : Group} {old : State} {base : Table} {initial : Bool} {previous : ℤ}
    {env : ℕ → ℕ → ℕ} (reads : Reads g old base initial previous env)
    {s c j : ℕ} (fits : s+j*g.score ≤ terminalHigh) (up : Bool) :
    unitValue env count s (accumulation g c up j)=
      ∑ i∈range (j+1),term Grid.Q g (layerQuote c up (old.column base initial previous s c up)
        (fun i => old.right base initial previous (s+i*g.score))
        (fun i => old.hard.pos (s+i*g.score)) (fun i => old.hard.neg (s+i*g.score))) i := by
  induction j with
  | zero =>
    rw [accumulation,show 0+1=1 from rfl,sum_range_one]
    exact layer_at reads fits up
  | succ j ih =>
    have step : s+j*g.score ≤ terminalHigh := by
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ j)) s).trans fits
    rw [accumulation,unitValue,sum_range_succ,ih step,layer_at reads fits up]

private theorem correction_at {g : Group} {old : State} {base : Table} {initial : Bool} {previous : ℤ}
    {env : ℕ → ℕ → ℕ} (reads : Reads g old base initial previous env)
    {s c j : ℕ} (small : j ≤ 3)
    (room : 0<correctionAmount g s c j → s+(j+1)*g.score ≤ terminalHigh) :
    unitValue env count s (correction g c j)=old.correction g s c j := by
  simp only [correction,unitValue,res_at,reads.zero,Int.natCast_zero,neg_zero]
  change linear (correctionAmount g s c j) _ 0 = old.correction g s c j
  unfold State.correction
  dsimp only
  by_cases pos : 0<correctionAmount g s c j
  · have word := reads.extra j small _ (room pos)
    have nonnegative : 0 ≤ addterm Grid.Q g (old.hard.pos (s+(j+1)*g.score)) (j+1) :=
      word ▸ Int.natCast_nonneg _
    rw [ite_eq_left pos,linear,ite_eq_left pos.le,word,max_eq_right (mul_nonneg pos.le nonnegative)]
  · rw [ite_eq_right pos]
    rcases eq_or_lt_of_le (le_of_not_gt pos) with zero|neg
    · rw [zero,linear,ite_eq_left le_rfl,zero_mul]
    · rw [linear,ite_eq_right neg.not_ge,mul_zero]

private theorem offer_at {g : Group} {old : State} {base : Table} {initial : Bool} {previous : ℤ}
    {env : ℕ → ℕ → ℕ} (reads : Reads g old base initial previous env)
    {s c j : ℕ} (small : j ≤ 3) (rebate : 832 ≤ g.score) (up : Bool) (prior : Expr) :
    unitValue env count s (offer g c up prior j)=
      if admissible g s c j up then min (unitValue env count s prior) (old.truncation base initial previous g s c j up)
      else unitValue env count s prior := by
  have gate : admissible g s c j up ↔ up=decide (Even j) ∧ j ≤ g.size ∧ s<cap g c j := by
    rw [cap_iff rebate]
    unfold admissible
    simp only [Nat.add_comm s]
  by_cases parity : up=decide (Even j) ∧ j ≤ g.size
  · by_cases use : s<cap g c j
    · have accepted := gate.mpr ⟨parity.1,parity.2,use⟩
      have positive : 0<cap g c j := Nat.zero_lt_of_lt use
      rw [offer,ite_eq_left ⟨parity.1,parity.2,positive⟩,unitValue,ite_eq_left use,
        unitValue,unitValue,accumulation_at reads accepted.2.2.1,correction_at reads small
          (fun h => (accepted.2.2.2 h).2),ite_eq_left accepted]
      rfl
    · have reject : ¬admissible g s c j up := fun h => use (gate.mp h).2.2
      rw [ite_eq_right reject,offer]
      split
      · rw [unitValue,ite_eq_right use]
      · rfl
  · have reject : ¬admissible g s c j up := fun h => parity ⟨h.1,h.2.1⟩
    rw [ite_eq_right reject,offer,ite_eq_right (fun h => parity ⟨h.1,h.2.1⟩)]

private theorem choices_at {g : Group} {old : State} {base : Table} {initial : Bool} {previous : ℤ}
    {env : ℕ → ℕ → ℕ} (reads : Reads g old base initial previous env)
    {s c : ℕ} (rebate : 832 ≤ g.score) (up : Bool) (seed : Expr) :
    unitValue env count s (([0,1,2,3] : List ℕ).foldl (offer g c up) seed)=
      old.choose base initial previous g s c up (unitValue env count s seed) := by
  unfold State.choose
  have aux (xs : List ℕ) (valid : ∀ j∈xs,j ≤ 3) (e : Expr) :
      unitValue env count s (xs.foldl (offer g c up) e)=
        xs.foldl (fun bound j => if admissible g s c j up then
          min bound (old.truncation base initial previous g s c j up) else bound)
          (unitValue env count s e) := by
    induction xs generalizing e with
    | nil => rfl
    | cons j rest ih =>
      rw [List.foldl_cons,List.foldl_cons,ih (fun t ht => valid t (List.mem_cons_of_mem _ ht)),
        offer_at reads (valid j (List.mem_cons_self ..)) rebate]
  exact aux _ (by decide) seed

theorem center_at {g : Group} {old : State} {base : Table} {initial : Bool} {previous : ℤ}
    {env : ℕ → ℕ → ℕ} (reads : Reads g old base initial previous env)
    {s : ℕ} (fits : s ≤ terminalHigh) (rebate : 832 ≤ g.score) (up : Bool) :
    unitValue env count s (markPrice g 0 up)=(old.advance base initial previous g).center up s := by
  have below : s<count := fits.trans_lt (by decide)
  by_cases active : g.score ≤ s
  · simp only [markPrice,unitValue,zero_add,one_mul,ite_eq_right (not_lt.mpr active),
      choices_at reads rebate,fallback_at reads fits rebate,State.advance,ite_eq_left active,
      Int.natCast_zero,mul_zero,add_zero]
  · simp only [markPrice,unitValue,zero_add,one_mul,ite_eq_left (lt_of_not_ge active),
      ite_true,Nat.add_zero,ite_eq_left below,reads.center up s fits,State.advance,ite_eq_right active]

theorem rightNeg_at {g : Group} {old : State} {base : Table} {initial : Bool} {previous : ℤ}
    {env later : ℕ → ℕ → ℕ} (reads : Reads g old base initial previous env)
    {s : ℕ} (fits : s ≤ terminalHigh) (rebate : 832 ≤ g.score)
    (middle : (later 9 s:ℤ)-bias=unitValue env count s (markPrice g 1 false))
    (center : (later 7 s:ℤ)-bias=(old.advance base initial previous g).center false s)
    (hard : (later 4 s:ℤ)=(old.advance base initial previous g).hard.pos s ∧
      -(later 5 s:ℤ)=(old.advance base initial previous g).hard.neg s) :
    unitValue later count s (shiftRightNeg g)=(old.advance base initial previous g).rightNeg s := by
  have below : s<count := fits.trans_lt (by decide)
  by_cases active : 2*g.score ≤ s
  · rw [shiftRightNeg,unitValue,ite_eq_right (not_lt.mpr active)]
    simp only [unitValue,Nat.add_zero,ite_eq_left below,middle,center,hard.1,hard.2,
      markPrice,Nat.one_ne_zero,ite_false,show (1:ℕ)+1=2 from rfl,ite_eq_right (not_lt.mpr active),
      choices_at reads rebate,fallback_at reads fits rebate,Bool.false_eq_true,Int.natCast_one,mul_one,
      State.advance,ite_eq_left active]
  · simp only [shiftRightNeg,unitValue,Nat.add_zero,ite_eq_left below,
      ite_eq_left (lt_of_not_ge active),middle,markPrice,Nat.one_ne_zero,ite_false,
      show (1:ℕ)+1=2 from rfl,rightSlot,State.advance,ite_eq_right active,
      Bool.false_eq_true]
    exact reads.right false s fits

#print axioms right_at
#print axioms center_at
#print axioms rightNeg_at

end OppermannP2.HalfTerminalFive.Program
