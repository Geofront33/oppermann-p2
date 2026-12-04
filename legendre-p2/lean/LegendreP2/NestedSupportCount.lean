module

public import LegendreP2.NestedChoiceDefs
public meta import LegendreP2.NestedChoiceDefs
public import LegendreP2.NestedBucketCounts
public import Mathlib.Data.Nat.Choose.Sum
public meta import LegendreP2.NestedBucketCounts

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.NestedSupportCount
open Finset CompletePrimes NestedBucketCounts

def chooseFast (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => chooseFast n j * (n-j) / (j+1)

private theorem choose_eq (n j : ℕ) : chooseFast n j=n.choose j := by
  induction j with
  | zero => simp [chooseFast]
  | succ j ih => rw [chooseFast,ih,←Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)]

def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumTo f n + f n

private theorem sumTo_eq (f : ℕ → ℕ) (n : ℕ) : sumTo f n=∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp [sumTo,ih,sum_range_succ]

def step (q n : ℕ) (f : Bool → ℕ → ℕ) (b : Bool) (s : ℕ) := sumTo
  (fun j => if room b s q j then chooseFast n j*f (next b j) (s+j*q) else 0)
  (min n (432/q)+1)

private theorem by_size (q : ℕ) (hq : 0 < q) (B : Finset ℕ) (f : Bool → ℕ → ℕ)
    (b : Bool) (s : ℕ) :
    (∑ T ∈ B.powerset, if room b s q T.card then f (next b T.card) (s+T.card*q) else 0) =
    step q B.card f b s := by
  rw [sum_powerset_apply_card (fun j => if room b s q j then f (next b j) (s+j*q) else 0)]
  rw [step,sumTo_eq]
  simp only [choose_eq,nsmul_eq_mul]
  symm
  apply sum_subset_zero_on_sdiff (range_mono (Nat.succ_le_succ (min_le_left ..)))
  · intro j hj
    obtain ⟨hin,hn⟩ := mem_sdiff.mp hj
    have h₁ := mem_range.mp hin
    have h₂ : ¬ j < min B.card (432/q)+1 := (fun h => hn (mem_range.mpr h))
    have htoo : 432/q < j := by omega
    have hp := (Nat.div_lt_iff_lt_mul hq).mp htoo
    have no : ¬room b s q j := by unfold room; omega
    simp [no]
  · intro j _
    split <;> simp_all

private theorem congr_step (q n : ℕ) (f g : Bool → ℕ → ℕ) (h : ∀ b s, s<433 → f b s=g b s)
    (b : Bool) (s : ℕ) : step q n f b s=step q n g b s := by
  simp only [step,sumTo_eq]
  apply sum_congr rfl
  intro j _
  by_cases hr : room b s q j
  · have hsmall : s+j*q<433 := by unfold room at hr; omega
    simp [hr,h _ _ hsmall]
  · simp [hr]

structure Row where
  low : ℕ
  high : ℕ
deriving Repr

def atCell (r : Row) (b : Bool) (s : ℕ) := ((if b then r.high else r.low) >>> (96*s))%2^96

def agrees (q : ℕ) (r : Row) : Prop := ∀ b s, s<433 → choices q b s=atCell r b s

def checkCells (pred : ℕ → Bool) : ℕ → ℕ → Bool
  | 0,a => pred a
  | k+1,a => checkCells pred k a && checkCells pred k (a+2^k)

private theorem checked_cell {f : ℕ → Bool} {k a i : ℕ} (hc : checkCells f k a) (hl : a ≤ i)
    (hi : i < a+2^k) : f i := by
  induction k generalizing a with
  | zero =>
    have hn : a=i := by norm_num at hi; omega
    subst i
    exact hc
  | succ k ih =>
    change (checkCells f k a && checkCells f k (a+2^k))=true at hc
    obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp hc
    by_cases small : i<a+2^k
    · exact ih le hl small
    · exact ih ri (by omega) (by rw [pow_succ,Nat.mul_two] at hi; omega)

def test (f : Bool → ℕ → ℕ) (r : Row) (i : ℕ) := decide
  (i<433 → f false i=atCell r false i ∧ f true i=atCell r true i)

private theorem checked {f : Bool → ℕ → ℕ} {r : Row} (h : checkCells (test f r) 9 0)
    (b : Bool) (s : ℕ) (hs : s<433) : f b s = atCell r b s := by
  have v := of_decide_eq_true (checked_cell h (Nat.zero_le s) (by norm_num; omega)) hs
  cases b <;> tauto

theorem base {r : Row} (h : checkCells (test (fun _ _ => 1) r) 9 0) : agrees 0 r := by
  intro b s hs
  exact checked h b s hs

theorem advance {q n : ℕ} {r r' : Row} (hq : q<87) (hn : sizes.getD q 0=n)
    (old : agrees q r) (h : checkCells (test (step (q+1) n (atCell r)) r') 9 0) : agrees (q+1) r' := by
  intro b s hs
  calc
    _ = step (q+1) (bucket (q+1)).card (choices q) b s :=
      by_size _ (Nat.succ_pos _) _ _ _ _
    _ = step (q+1) n (atCell r) b s := by
      rw [verified q hq,hn]
      exact congr_step (q+1) n _ _ old b s
    _ = _ := checked h b s hs

private def pack (f : Bool → ℕ → ℕ) : Row := Id.run do
  let mut lo := 0
  let mut hi := 0
  for i in [:433] do
    lo := lo + (f false i <<< (96*i))
    hi := hi + (f true i <<< (96*i))
  return ⟨lo,hi⟩

open Lean in
private def rowExpr (r : Row) := mkApp2 (mkConst ``Row.mk) (mkNatLit r.low) (mkNatLit r.high)

open Lean Meta Elab Command in
elab "certifySupportCounts%" : command => liftTermElabM do
  let mut row := pack (fun _ _ => 1)
  let mut prev := mkApp2 (mkConst ``base) (rowExpr row) (←mkEqRefl (mkConst ``Bool.true))
  for q in [:87] do
    let n := sizes.getD q 0
    let out := pack (step (q+1) n (atCell row))
    let name := Name.str (Name.str ``agrees "checked") s!"s{q+1}"
    let ht ← mkDecideProof (←mkAppM ``LT.lt #[mkNatLit q,mkNatLit 87])
    let proof := mkAppN (mkConst ``advance) #[mkNatLit q,mkNatLit n,rowExpr row,rowExpr out,
      ht,←mkEqRefl (mkNatLit n),prev,←mkEqRefl (mkConst ``Bool.true)]
    let type := mkApp2 (mkConst ``agrees) (mkNatLit (q+1)) (rowExpr out)
    addDecl (.thmDecl {name,type,value:=proof,levelParams:=[]})
    row := out
    prev := mkConst name

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
certifySupportCounts%

open Lean Elab Term in
elab "finalSupportRow%" : term => pure (mkConst (Name.str (Name.str ``agrees "checked") "s87"))

/-- The two starting parities correspond to the two lines output by small_weight. -/
theorem counts :
    choices 87 false 0=9386608846727572183394169700 ∧ choices 87 true 0=9572615355559486145036148486 := by
  exact ⟨finalSupportRow% false 0 (by decide),finalSupportRow% true 0 (by decide)⟩

theorem log_bound :
    Real.log ((choices 87 false 0 + choices 87 true 0 : ℕ):ℝ) < 65.2 := by
  rw [counts.1,counts.2]
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  have lo := Real.sum_le_exp_of_nonneg (x:=0.2) (by norm_num) 2
  norm_num [sum_range_succ] at lo
  have lo' : (1.2:ℝ) ≤ Real.exp 0.2 := by norm_num; exact lo
  rw [show (65.2:ℝ)=65+0.2 by norm_num, Real.exp_add,show Real.exp 65=Real.exp 1^65 by simp]
  calc
    _ < (2.7182818283:ℝ)^65*1.2 := by norm_num
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _) lo' (by norm_num) (by positivity)

end LegendreP2.NestedSupportCount
