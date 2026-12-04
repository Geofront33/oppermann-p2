module

public import LegendreP2.DyadicBlockInteger
public import LegendreP2.SimdImplementation

@[expose] public section

namespace LegendreP2.DyadicBlockMachine
open FiniteSieve
open Simd (words words_correct)
open SimdWords (splat digit radix)
abbrev Pair := ℕ×ℕ
def lane (w : Pair) (b : Bool) := if b then w.1 else w.2

def withTail (K m e x : ℕ) : Option ℕ := do
  if radix≤e then return ←none
  let a ← words.add K x (splat K e)
  words.mulDiv K a (rhoNum m) true

def first (K m : ℕ) (cap : Option ℕ) (w : Pair) (b : Bool) : Option Pair := do
  let a := lane w b
  if b then
    let k ← withTail K m (ell m cap 1) a
    return (a,k)
  else return (a,splat K S)

def more (K m : ℕ) (cap : Option ℕ) (v : ℕ) (w : Pair) (b : Bool) (j : ℕ) (old : Pair) : Option Pair := do
  let x ← words.mulDiv K (words.drop (lane w (FiniteSieve.flip b j)) (j*v)) (ell m cap j) true
  let a ← words.add K old.1 x
  if b=decide (Even j) then
    let k ← withTail K m (ell m cap (j+1)) a
    let picked ← words.min K k old.2
    return (a,words.mix (K-j*v) picked old.2)
  else return (a,old.2)

def scan (K m : ℕ) (cap : Option ℕ) (v : ℕ) (w : Pair) (b : Bool) : ℕ→Option Pair
  | 0 => first K m cap w b
  | j+1 => do
    let old ← scan K m cap v w b j
    more K m cap v w b (j+1) old

def blockStage (K m : ℕ) (cap : Option ℕ) (v : ℕ) (w : Pair) : Option Pair := do
  let steps := min 12 (min ((K-1)/v) ((cap.getD 12)+1))
  let a ← scan K m cap v w true steps
  let b ← scan K m cap v w false steps
  return (a.2,b.2)

def Matches (K : ℕ) (t : Table) (w : Pair) : Prop := ∀ b i,i<K → digit (lane w b) i=t b i

def Legal (t : Table) (m : ℕ) (cap : Option ℕ) (v i : ℕ) (b : Bool) (x : ℕ) : Prop :=
    (b=false ∧ S≤x) ∨ ∃ j,b=decide (Even j) ∧ candidate t m cap i v b j≤x

private theorem withTail_get {K m e x y i : ℕ} (act : withTail K m e x=some y) (hi : i<K) :
    digit y i=pmul (digit x i+e) (rhoNum m) := by
  unfold withTail at act
  split_ifs at act with bound
  simp only [bind,Option.bind_eq_some_iff] at act
  obtain ⟨a,ha,hy⟩:=act
  have p := words_correct.mulDiv_get hy hi
  have add := words_correct.add_get ha hi
  change digit a i = digit x i + digit (splat K e) i at add
  rw [SimdWords.digit_splat K e i (by omega),if_pos hi] at add
  change digit y i=(digit a i*rhoNum m+(Grid.Q-1))/Grid.Q at p
  simpa only [pmul,add,S,Grid.Q] using p

private def Invariant (K m : ℕ) (cap : Option ℕ) (v : ℕ) (t : Table) (b : Bool) (j : ℕ) (r : Pair) : Prop :=
   (∀i,i+j*v<K → digit r.1 i=partialNum t m cap i v b j) ∧
    ∀i,i<K → Legal t m cap v i b (digit r.2 i)

private theorem first_good {K m v : ℕ} {cap : Option ℕ} {t : Table} {w r : Pair}
    (eqn : Matches K t w) (b : Bool) (run : first K m cap w b=some r) :
    Invariant K m cap v t b 0 r := by
  cases b with
  | false =>
    obtain rfl : (lane w false,splat K S)=r := by simpa [first] using run
    constructor
    · simpa [partialNum] using eqn false
    · intro i hi
      left; exact ⟨rfl,by rw [SimdWords.digit_splat _ _ _ (by decide : S<radix),if_pos hi]⟩
  | true =>
    simp only [first,if_true,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨k,h,rfl⟩:=run
    constructor
    · simpa [partialNum] using eqn true
    · intro i hi
      right; refine ⟨0,by decide,?_⟩
      rw [withTail_get h hi,eqn _ _ hi]; rfl

private theorem more_good {K m v j : ℕ} {cap : Option ℕ} {t : Table} {w r old : Pair}
    (eqn : Matches K t w) (b : Bool) (ih : Invariant K m cap v t b j old)
    (run : more K m cap v w b (j+1) old=some r) : Invariant K m cap v t b (j+1) r := by
  simp only [more,bind,pure,Option.bind_eq_some_iff] at run
  obtain ⟨x,hx,a,ha,rest⟩:=run
  have active (i : ℕ) (hi : i+(j+1)*v<K) : digit a i=partialNum t m cap i v b (j+1) := by
    have prior : i+j*v<K := by rw [Nat.succ_mul] at hi; omega
    have ii : i<K := by omega
    have pad := words_correct.mulDiv_get hx ii
    have acc := words_correct.add_get ha ii
    rw [words_correct.drop_get] at pad
    change digit x i=pmul (digit (lane w (FiniteSieve.flip b (j+1))) (i+(j+1)*v)) (ell m cap (j+1)) at pad
    change digit a i=digit old.1 i+digit x i at acc
    rw [acc,pad,eqn _ _ hi,ih.1 _ prior,partialNum]
  split_ifs at rest with par
  · simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at rest
    obtain ⟨k,hk,p,hp,rfl⟩:=rest
    refine ⟨active,?_⟩
    intro i hi
    change Legal _ _ _ _ _ _ (words.get (words.mix _ _ _) i)
    rw [words_correct.mix_get]
    split_ifs with within
    · have ok : i+(j+1)*v<K := by omega
      have minval := words_correct.min_get hp hi
      change words.get p i=min (digit k i) (digit old.2 i) at minval
      rw [minval]
      rcases le_total (digit k i) (digit old.2 i) with l|l
      · rw [min_eq_left l]; right; refine ⟨j+1,par,?_⟩
        rw [withTail_get hk hi,active i ok]; rfl
      · rw [min_eq_right l]; exact ih.2 _ hi
    · exact ih.2 _ hi
  · obtain rfl : (a,old.2)=r := Option.some.inj rest
    exact ⟨active,ih.2⟩

theorem stage_legal {K m v : ℕ} {cap : Option ℕ} {t : Table} {w r : Pair}
    (matched : Matches K t w) (run : blockStage K m cap v w=some r) :
    ∀ b i,i<K → Legal t m cap v i b (digit (lane r b) i) := by
  have ind (b : Bool) (j : ℕ) (q : Pair) (h : scan K m cap v w b j=some q) : Invariant K m cap v t b j q := by
    induction j generalizing q with
    | zero => exact first_good matched b h
    | succ j ih =>
      simp only [scan,bind,Option.bind_eq_some_iff] at h
      obtain ⟨p,hp,hh⟩:=h
      exact more_good matched b (ih p hp) hh
  simp only [blockStage,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at run
  obtain ⟨a,ha,b,hb,rfl⟩:=run
  intro up; cases up
  · exact (ind false _ _ hb).2
  · exact (ind true _ _ ha).2

end LegendreP2.DyadicBlockMachine
