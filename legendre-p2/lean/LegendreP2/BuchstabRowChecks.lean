module

public import LegendreP2.BuchstabStageReadout
public import LegendreP2.BuchstabTableTree

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.FiniteSieve.BuchstabRead
open BuchstabTwoCut
noncomputable section

def last (i : ℕ) := 10968+8*i

def test (i : ℕ) : Bool :=
  let e := last i
  decide (0 < multiNet (fun k=>shiftTable (13048-e) (table k)) e (SimdReadData.flatBins 18))

def Covered (a n : ℕ) : Prop := ∀ (i : ℕ), a ≤ i → i < a+n → test i = true

theorem one {a : ℕ} (check : test a=true) : Covered a 1 := by
  intro i lo hi; exact (show i=a by omega) ▸ check

theorem join {a m n b count : ℕ} (off : a+m=b) (len : m+n=count)
    (l : Covered a m) (r : Covered b n) : Covered a count := by
  intro i lo hi
  by_cases mid : i<a+m
  · exact l i lo mid
  · exact r i (by omega) (by omega)

set_option maxRecDepth 12000 in
theorem inSquare_of_covered {C : ℝ} (hd : Cutpoints.Dusart56 C) {n : ℕ}
    (bank : ∀ k,18≤k → k≤24 → row 13048 (autoBins (2^k))=table k)
    (checked : Covered 0 261)
    (hl : 2^10968≤(n+1)^128) (hu : (n+1)^128≤2^13056) : InSquare n := by
  let x := (n+1)^128
  let i := min ((x.log2-10968)/8) 260
  let e := last i
  have xn : x≠0 := pow_ne_zero _ (by omega)
  have low : 10968≤x.log2 := (Nat.le_log2 xn).mpr hl
  have high : x.log2≤13056 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ((Nat.log2_self_le xn).trans hu)
  have ilo : i<261 := Nat.lt_succ_of_le (min_le_right ..)
  have bounded : e≤13048 := by dsimp [e,last]; omega
  have loc : e≤x.log2 := by
    have b := Nat.div_mul_le_self (x.log2-10968) 8
    have c := min_le_left ((x.log2-10968)/8) 260
    dsimp only [e,last,i]; omega
  have lo : 2^e≤x := (Nat.le_log2 xn).mp loc
  have hi : x≤2^(e+8) := by
    by_cases edge : x.log2=13056
    · have exactI : i=260 := by dsimp only [i]; rw [edge]; decide
      rw [show e+8=13056 by dsimp only [e,last]; rw [exactI]]
      exact hu
    · have lt : x.log2<e+8 := by dsimp [e,last,i]; omega
      exact ((Nat.log2_lt xn).mp lt).le
  have tab (k : ℕ) (hk : k∈([18,19,20,21,22,23,24]:List ℕ)) :
      row e (autoBins (2^k)) = shiftTable (13048-e) (table k) := by
    obtain ⟨a,b⟩ : 18≤k ∧ k≤24 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; omega
    rw [row_eq_shift e (13048-e),Nat.add_sub_cancel' bounded,bank k a b]
  apply inSquare_of_multiNet hd (fun k=>shiftTable (13048-e) (table k)) (by dsimp [e,last];omega) lo hi
  · intro r hr
    rw [←tab r hr]
    exact auto_sound _ (by dsimp [e,last];omega) lo
  · have chk := checked i (Nat.zero_le _) ilo
    unfold test at chk
    rw [SimdReadData.flatBins_eq (by decide) (by decide)] at chk
    exact of_decide_eq_true chk

end
open Lean Meta Elab Term

private partial def proveRows (tag : Name) (a n : ℕ) : TermElabM Expr := do
  let ae := mkNatLit a
  let ne := mkNatLit n
  let proof ← if n≤1 then do
    pure (mkAppN (mkConst ``one) #[ae,←mkEqRefl (mkConst ``Bool.true)])
  else do
    let m := n/2
    let b := a+m
    let lo ← proveRows tag a m
    let hi ← proveRows tag b (n-m)
    pure (mkAppN (mkConst ``join) #[ae,mkNatLit m,mkNatLit (n-m),mkNatLit b,ne,←mkEqRefl (mkNatLit b),←mkEqRefl ne,lo,hi])
  let name := Name.str tag s!"from{a}count{n}"
  addDecl (.thmDecl { name, type:=mkApp2 (mkConst ``Covered) ae ne, value:=proof, levelParams:=[] })
  return mkConst name

elab "buchstabRows% " tag:ident " [" a:num "," n:num "]" : term => do
  proveRows ((←getCurrNamespace)++tag.getId) a.getNat n.getNat

end LegendreP2.FiniteSieve.BuchstabRead
