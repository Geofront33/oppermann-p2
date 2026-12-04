module

public import LegendreP2.FirstSieve

@[expose] public section

namespace LegendreP2.FiniteSieve.Packed
open Finset

/-- Two nonnegative 56-bit lanes hold the positive and absolute negative
table entries. A certificate only succeeds when its entries really fit. -/
def radix : ℕ := 2^56
def digit (x i : ℕ) := x/radix^i%radix

private theorem digit_low {i k : ℕ} (h : i<k) (x : ℕ) :
    digit (x%radix^k) i = digit x i := by
  unfold digit
  rw [←pow_mul_pow_sub radix h.le,Nat.mod_mul_right_div_self]
  apply Nat.mod_mod_of_dvd
  simpa using (pow_dvd_pow radix (by omega : 1≤k-i))

private theorem digit_high (i k x : ℕ) : digit (x/radix^k) i = digit x (k+i) := by
  rw [digit,digit,Nat.div_div_eq_div_mul,←pow_add]

structure Pair where
  a : ℕ
  b : ℕ
  deriving Repr, DecidableEq

def Pair.map (f : ℕ→ℕ) (v : Pair) : Pair := ⟨f v.a,f v.b⟩
def Pair.atCell (v : Pair) (i : ℕ) : Pair := v.map (fun x => digit x i)
def Pair.signed (v : Pair) : ℤ×ℤ := (v.a,-(v.b:ℤ))

structure Lanes where
  old : Pair
  near : Pair
  next : Pair

def Lanes.map (f : ℕ→ℕ) (v : Lanes) : Lanes := ⟨v.old.map f,v.near.map f,v.next.map f⟩
def Lanes.atCell (v : Lanes) (i : ℕ) : Lanes := v.map (fun x => digit x i)

/-- Check a whole binary interval after reducing its operands to halves at
each node. Every leaf operates on a fixed number of machine-sized lanes. -/
def check (f : ℕ→Lanes→Bool) (a : ℕ) : ℕ→Lanes→Bool
  | 0,w => f a (w.atCell 0)
  | k+1,w =>
    let num := 2^k
    let scale := radix^num
    check f a k (w.map (·%scale)) && check f (a+num) k (w.map (·/scale))

theorem cell_ok {f : ℕ→Lanes→Bool} {a k : ℕ} {w : Lanes} (h : check f a k w)
    {i : ℕ} (hi : i<2^k) : f (a+i) (w.atCell i) := by
  induction k generalizing a w i with
  | zero => have z : i=0 := by simpa using hi
            subst i; simpa [check] using h
  | succ k ih =>
    rw [check,Bool.and_eq_true] at h
    obtain ⟨lo,high⟩ := h
    by_cases hl : i<2^k
    · have t := ih lo hl
      simpa only [Lanes.atCell,Lanes.map,Pair.map,digit_low hl] using t
    · have h' : i-2^k<2^k := by rw [pow_succ] at hi; omega
      have t := ih high h'
      have e : 2^k+(i-2^k)=i := by omega
      simpa only [Lanes.atCell,Lanes.map,Pair.map,digit_high,e,Nat.add_assoc] using t

def Agree (top : ℕ) (t : Table) (a : Pair) : Prop :=
  ∀ s≤top, (t.pos s,t.neg s) = (a.atCell s).signed

def initCheck (top : ℕ) (t : Table) (s : ℕ) (w : Lanes) : Bool :=
  decide (s≤top → (t.pos s,t.neg s)=w.next.signed)

theorem init_agree (top k : ℕ) (t : Table) (a : Pair) (fit : top<2^k)
    (h : check (initCheck top t) 0 k ⟨⟨0,0⟩,⟨0,0⟩,a⟩) : Agree top t a := by
  intro s hs
  have b := cell_ok h (hs.trans_lt fit)
  simp only [Nat.zero_add,initCheck,decide_eq_true_eq] at b
  exact b hs

def stepCheck (Q top : ℕ) (b : Group) (s : ℕ) (w : Lanes) : Bool :=
  if top<s then true else
    let (a,n) := w.old.signed
    let (u,v) := w.near.signed
    let next := if s+b.score≤top then
      (min a (a+addterm Q b v 1),min 0 (n+addterm Q b u 1)) else (a,0)
    decide (next=w.next.signed)

def inputs (v : ℕ) (old next : Pair) : Lanes := ⟨old, old.map (·/radix^v),next⟩

private theorem single_limit {s top v : ℕ} (hs : s≤top) (hv : 0<v) :
    min 1 ((top-s)/v) = if s+v≤top then 1 else 0 := by
  split_ifs with h
  · apply min_eq_left
    rw [Nat.le_div_iff_mul_le hv,one_mul]; omega
  · have he := Nat.div_eq_of_lt (by omega : top-s<v)
    simp [he]

theorem step_agree {Q top k : ℕ} (b : Group) (t : Table) (old next : Pair)
    (sized : b.size=1) (pos : 0<b.score) (fit : top<2^k) (previous : Agree top t old)
    (h : check (stepCheck Q top b) 0 k (inputs b.score old next)) :
    Agree top (step Q top b t) next := by
  intro s hs
  have hs' : s<top+1 := by omega
  have ck := cell_ok h (hs.trans_lt fit)
  have oldeq := previous s hs
  simp only [stepCheck,Nat.zero_add,if_neg (Nat.not_lt_of_ge hs),Lanes.atCell,
    inputs,Lanes.map,Pair.map,Pair.signed,digit_high] at ck
  simp only [step,Array.getElem?_eq_getElem,Array.size_ofFn,hs',Array.getElem_ofFn,Option.getD_some,
    best,sized,one_ne_zero,if_false,single_limit hs pos]
  by_cases reach : s+b.score≤top
  · have ne := previous _ reach
    obtain ⟨hp,hn⟩ := Prod.mk.inj oldeq
    obtain ⟨up,un⟩ := Prod.mk.inj ne
    simp only [if_pos reach,decide_eq_true_eq] at ck
    have he : ¬Even (1:ℕ) := by decide
    simp [reach,scan,legal,sized,flip,he,Table.atSign,hp,hn,up,un,Pair.atCell,Pair.map,Pair.signed]
    simpa only [Nat.add_comm,Prod.mk.injEq] using ck
  · simp only [if_neg reach,decide_eq_true_eq] at ck
    simp only [if_neg reach,scan,ite_true,Bool.false_eq_true,if_false]
    rw [(Prod.mk.inj oldeq).1]
    exact ck

end LegendreP2.FiniteSieve.Packed
