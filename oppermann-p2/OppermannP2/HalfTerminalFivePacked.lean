import OppermannP2.HalfTerminalFiveProgramSound

/-! Replay the signed columns without materializing a list of individual cells. -/

namespace OppermannP2.HalfTerminalFive

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.SimdWords
open LegendreP2.Joint.Packed (view biasWord)
open LegendreP2.Joint.Terminal.Machine (cachedExpr cachedExpr_eq fastShared_get coords_get)
open HalfTerminalQuadratic (terminalHigh)
open Program (count)

set_option maxRecDepth 20000
set_option Elab.async false

structure PackedState where
  hard : Pair
  center : Pair
  rightNeg : ℕ

def PackedState.read (state : PackedState) : State :=
  ⟨Simd.wordTable Simd.words state.hard,
    fun up s => view (if up then state.center.a else state.center.b) s,
    view state.rightNeg⟩

structure PackedState.Agrees (p : PackedState) (s : State) : Prop where
  hard : Simd.Agrees Simd.words terminalHigh s.hard p.hard
  center : ∀ u x, x ≤ terminalHigh → p.read.center u x=s.center u x
  rightNeg : ∀ x, x ≤ terminalHigh → p.read.rightNeg x=s.rightNeg x

def registers (coordinate : ℕ) (base old after center right : Pair) (c₁ c₂ c₃ c₄ : ℕ) : ℕ → ℕ
  | 0 => base.a
  | 1 => base.b
  | 2 => old.a
  | 3 => old.b
  | 4 => after.a
  | 5 => after.b
  | 6 => center.a
  | 7 => center.b
  | 8 => right.a
  | 9 => right.b
  | 10 => c₁
  | 11 => c₂
  | 12 => c₃
  | 13 => c₄
  | 20 => coordinate
  | _ => 0

def keepMark (word : ℕ) : ℕ := Simd.Cache.blend (terminalHigh+1) word (biasWord count)

theorem keepMark_view (word : ℕ) {s : ℕ} (fits : s ≤ terminalHigh) :
    view (keepMark word) s=view word s := by
  simp only [keepMark,Simd.Cache.blend_eq,view,mix_get,ite_eq_left (Nat.lt_succ_of_le fits)]

def PackedState.advance (hardMasks markMasks : Simd.Cache.Masks) (coordinate : ℕ) (base : Pair)
    (old : PackedState) (initial : Bool) (previous : ℤ) (g : Group) : Option PackedState := do
  let before := registers coordinate base old.hard old.hard old.center ⟨0,old.rightNeg⟩ 0 0 0 0
  let rightP ← cachedExpr markMasks before (Program.rightPrice initial previous)
  let after ← Simd.stage (Simd.Cache.words (terminalHigh+1) hardMasks) terminalHigh g old.hard
  let correction j := markMasks.mulDiv old.hard.a (g.high j) true
  let input := registers coordinate base old.hard after old.center ⟨rightP,old.rightNeg⟩
    (←correction 1) (←correction 2) (←correction 3) (←correction 4)
  let eval := cachedExpr markMasks input
  let center : Pair := ⟨←eval (Program.markPrice g 0 true),←eval (Program.markPrice g 0 false)⟩
  let middle ← eval (Program.markPrice g 1 false)
  let last := registers coordinate base old.hard after center ⟨rightP,middle⟩ 0 0 0 0
  let final ← cachedExpr markMasks last (Program.shiftRightNeg g)
  return ⟨after,⟨keepMark center.a,keepMark center.b⟩,keepMark final⟩

private theorem positive_term (g : Group) (n j : ℕ) :
    addterm Grid.Q g (n:ℤ) j=(((n*g.high j+(Grid.Q-1))/Grid.Q:ℕ):ℤ) := by
  simp only [addterm,ite_eq_left (Int.natCast_nonneg n),ceilZ,Grid.Q,Int.natCast_ediv,Nat.cast_add]
  norm_num
  omega

theorem PackedState.advance_agrees {coordinate : ℕ} {base : Pair} {old after : PackedState}
    {initial : Bool} {previous : ℤ} {g : Group} (rebate : 832 ≤ g.score) (nonnegative : 0 ≤ previous)
    (coords : ∀ s, s ≤ terminalHigh → view coordinate s=s)
    (run : old.advance (Simd.Cache.make (terminalHigh+1)) (Simd.Cache.make count) coordinate
      base initial previous g=some after) :
    after.Agrees (old.read.advance (Simd.wordTable Simd.words base) initial previous g) := by
  simp only [PackedState.advance,Simd.Cache.words_eq,Simd.leanWords_eq,Simd.Cache.mulDiv_eq,
    mulDiv80_eq,cachedExpr_eq,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at run
  obtain ⟨rightP,checkedRight,hard,checkedHard,c₁,h₁,c₂,h₂,c₃,h₃,c₄,h₄,
    cp,checkedCP,cn,checkedCN,mid,checkedMid,rn,checkedRN,rfl⟩ := run
  have hardLaw : Simd.Agrees Simd.words terminalHigh (step Grid.Q terminalHigh g old.read.hard) hard :=
    Simd.stage_agrees Simd.words_correct (by omega) (fun _ _ => ⟨rfl,rfl⟩) checkedHard
  let input := registers coordinate base old.hard hard old.center ⟨rightP,old.rightNeg⟩ c₁ c₂ c₃ c₄
  have evaluate {base old next center right : Pair} {c₁ c₂ c₃ c₄ z : ℕ}
      {e : Joint.Packed.Expr} (s : ℕ) (fits : s ≤ terminalHigh)
      (h : Joint.Terminal.Machine.fastShared count (registers coordinate base old next center right c₁ c₂ c₃ c₄)
        e=some z) :=
    fastShared_get _ e (by decide) (fits.trans_lt (by decide : terminalHigh<count)) (coords s fits) h
  have rightLaw (s : ℕ) (fits : s ≤ terminalHigh) :
      view rightP s=old.read.right (Simd.wordTable Simd.words base) initial previous s true := by
    exact (evaluate s fits checkedRight).trans
      (Program.right_at fits nonnegative rfl ⟨rfl,rfl⟩ rfl)
  have reads : Program.Reads g old.read (Simd.wordTable Simd.words base) initial previous
      (fun r s => digit (input r) s) := by
    constructor
    · exact fun _ _ => ⟨rfl,rfl⟩
    · exact fun _ _ => ⟨rfl,rfl⟩
    · intro s fits
      exact ⟨(hardLaw s fits).1.symm,(hardLaw s fits).2.symm⟩
    · intro up s fits
      cases up <;> rfl
    · intro up s fits
      cases up
      · rfl
      · exact rightLaw s fits
    · intro j small s fits
      have inside : s<count := fits.trans_lt (by decide)
      change (digit (input (10+j)) s:ℤ)=addterm Grid.Q g (digit old.hard.a s:ℤ) (j+1)
      rw [positive_term]
      interval_cases j
      · exact_mod_cast checkedMulDiv_get h₁ inside
      · exact_mod_cast checkedMulDiv_get h₂ inside
      · exact_mod_cast checkedMulDiv_get h₃ inside
      · exact_mod_cast checkedMulDiv_get h₄ inside
    · intro s
      change digit 0 s=0
      simp [digit]
  have centerP (s : ℕ) (fits : s ≤ terminalHigh) :
      view cp s=(old.read.advance (Simd.wordTable Simd.words base) initial previous g).center true s :=
    (evaluate s fits checkedCP).trans (Program.center_at reads fits rebate true)
  have centerN (s : ℕ) (fits : s ≤ terminalHigh) :
      view cn s=(old.read.advance (Simd.wordTable Simd.words base) initial previous g).center false s :=
    (evaluate s fits checkedCN).trans (Program.center_at reads fits rebate false)
  refine ⟨hardLaw,?_,?_⟩
  · intro up s fits
    cases up
    · exact (keepMark_view cn fits).trans (centerN s fits)
    · exact (keepMark_view cp fits).trans (centerP s fits)
  · intro s fits
    exact (keepMark_view rn fits).trans ((evaluate s fits checkedRN).trans
      (Program.rightNeg_at reads fits rebate (evaluate s fits checkedMid)
        (centerN s fits) ⟨(hardLaw s fits).1.symm,(hardLaw s fits).2.symm⟩))

#print axioms PackedState.advance_agrees

end OppermannP2.HalfTerminalFive
