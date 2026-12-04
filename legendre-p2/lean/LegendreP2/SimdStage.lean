module

public import LegendreP2.SimdOps
public import LegendreP2.PackedMaster

@[expose] public section

namespace LegendreP2.FiniteSieve.Simd
open Packed (Pair)

def wordTable (o : Ops) (w : Pair) : Table where
  pos i := o.get w.a i
  neg i := -(o.get w.b i : ℤ)

def Agrees (o : Ops) (top : ℕ) (t : Table) (w : Pair) : Prop :=
  ∀ i ≤ top, t.pos i = (wordTable o w).pos i ∧ t.neg i = (wordTable o w).neg i

private def decode (o : Ops) (w i : ℕ) : ℤ := (o.get w i : ℤ) - bias

def start (o : Ops) (K : ℕ) (w : Pair) (up : Bool) : Option (ℕ×ℕ) := do
  if up then
    let a ← o.add K (o.biasWord K) w.a
    return (a,a)
  else
    let a ← o.sub K (o.biasWord K) w.b
    return (a,o.biasWord K)

private theorem nat_up (x : ℕ) :
    ceilZ (x : ℤ) Grid.Q = (((x+(Grid.Q-1))/Grid.Q:ℕ):ℤ) := by
  simp only [ceilZ,Grid.Q,Int.natCast_ediv,Nat.cast_add]
  norm_num
  omega

private theorem addterm_up (b : Group) (j x : ℕ) :
    addterm Grid.Q b (x : ℤ) j = (((x*b.high j+(Grid.Q-1))/Grid.Q:ℕ):ℤ) := by
  simpa only [addterm, if_pos (Int.natCast_nonneg x), Nat.cast_mul] using nat_up (x*b.high j)

private theorem addterm_down (b : Group) (j x : ℕ) :
    addterm Grid.Q b (-(x:ℤ)) j = -(((x*b.low j)/Grid.Q:ℕ):ℤ) := by
  cases x with
  | zero => simp [addterm,ceilZ]
  | succ x =>
    have neg : ¬ -(↑(x+1):ℤ) ≥ 0 := by omega
    simp only [addterm,if_neg neg,ceilZ,neg_mul,neg_neg,Int.natCast_ediv,Nat.cast_mul]

/-- Both the accumulated signed sum and the minimum use the common offset. -/
def plusTerm (o : Ops) (K : ℕ) (b : Group) (w : Pair) (positive : Bool) (j a : ℕ) :
    Option ℕ := do
  if positive then
    let t ← o.mulDiv K (o.drop w.a (j*b.score)) (b.high j) true
    o.add K a t
  else
    let t ← o.mulDiv K (o.drop w.b (j*b.score)) (b.low j) false
    o.sub K a t

def choose (o : Ops) (K : ℕ) (legalj : Bool) (p a : ℕ) :=
  if legalj then o.min K p a else some p

def extend (o : Ops) (K : ℕ) (b : Group) (w : Pair) (up : Bool)
    (j : ℕ) (prev : ℕ×ℕ) : Option (ℕ×ℕ) := do
  let a ← plusTerm o K b w (flip up j) j prev.1
  let h ← choose o K (decide (legal up j b.size)) prev.2 a
  let active := K-j*b.score
  return (o.mix active a prev.1,o.mix active h prev.2)

def scans (o : Ops) (K : ℕ) (b : Group) (w : Pair) (up : Bool) : ℕ → Option (ℕ×ℕ)
  | 0 => start o K w up
  | j+1 => do
    let prev ← scans o K b w up j
    extend o K b w up (j+1) prev

def stage (o : Ops) (top : ℕ) (b : Group) (w : Pair) : Option Pair := do
  if b.size = 0 then return w
  let K := top+1
  let count := min b.size (top/b.score)
  let p ← scans o K b w true count
  let n ← scans o K b w false count
  let a ← o.sub K p.2 (o.biasWord K)
  let b ← o.sub K (o.biasWord K) n.2
  return ⟨a,b⟩

private theorem start_spec {o : Ops} (ok : Correct o) {K i : ℕ} (hi : i<K)
    (w : Pair) (up : Bool) (v : ℕ×ℕ) (h : start o K w up = some v) :
    (decode o v.1 i, decode o v.2 i) = ((wordTable o w).atSign up i,
      if up then (wordTable o w).pos i else 0) := by
  cases up
  · simp only [start, Bool.false_eq_true, if_false,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨a,ha,hh⟩ := h
    cases hh
    obtain ⟨hle,he⟩ := ok.sub_get ha hi
    have heZ : (o.get a i : ℤ) = (o.get (o.biasWord K) i : ℤ) - o.get w.b i := by
      rw [he,Int.natCast_sub hle]
    rw [ok.bias_get hi] at heZ
    apply Prod.ext
    · change (o.get a i:ℤ)-bias = -(o.get w.b i :ℤ)
      rw [heZ]; ring
    · change (o.get (o.biasWord K) i:ℤ)-bias = 0
      rw [ok.bias_get hi]; ring
  · simp only [start, if_true,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨a,ha,hh⟩ := h
    cases hh
    simp [decode,ok.add_get ha hi,ok.bias_get hi,wordTable,Table.atSign]

private theorem plusTerm_spec {o : Ops} (ok : Correct o) {K i : ℕ} (hi : i<K)
    (b : Group) (w : Pair) (pos : Bool) (j a z : ℕ)
    (h : plusTerm o K b w pos j a = some z) :
    decode o z i = decode o a i +
      addterm Grid.Q b ((wordTable o w).atSign pos (i+j*b.score)) j := by
  cases pos
  · simp only [plusTerm,Bool.false_eq_true,if_false,bind,Option.bind_eq_some_iff] at h
    obtain ⟨t,ht,hz⟩ := h
    obtain ⟨hle,he⟩ := ok.sub_get hz hi
    have heZ : (o.get z i : ℤ) = (o.get a i : ℤ) - o.get t i := by
      rw [he,Int.natCast_sub hle]
    simp only [decode,heZ,ok.mulDiv_get ht hi,ok.drop_get,Bool.false_eq_true,if_false,
      Nat.add_zero,wordTable,Table.atSign,addterm_down]
    ring
  · simp only [plusTerm,if_true,bind,Option.bind_eq_some_iff] at h
    obtain ⟨t,ht,hz⟩ := h
    simp only [decode,ok.add_get hz hi, Nat.cast_add,ok.mulDiv_get ht hi,ok.drop_get,
      if_true,wordTable,Table.atSign,addterm_up]
    omega

private def unpack (o : Ops) (p : ℕ×ℕ) (i : ℕ) : ℤ×ℤ :=
  (decode o p.1 i,decode o p.2 i)

private def advance (Q : ℕ) (b : Group) (t : Table) (up : Bool) (i j : ℕ) (v : ℤ×ℤ) :
    ℤ×ℤ :=
  let a := v.1 + addterm Q b (t.atSign (flip up j) (i+j*b.score)) j
  (a,if legal up j b.size then min v.2 a else v.2)

private theorem extend_spec {o : Ops} (ok : Correct o) {K i : ℕ} (hi : i<K)
    (b : Group) (w : Pair) (up : Bool) (j : ℕ) (prev next : ℕ×ℕ)
    (h : extend o K b w up j prev = some next) :
    unpack o next i = if i+j*b.score<K then
      advance Grid.Q b (wordTable o w) up i j (unpack o prev i)
      else unpack o prev i := by
  simp only [extend,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨a,ha,r,hr,rfl⟩ := h
  have ai := plusTerm_spec ok hi b w (flip up j) j prev.1 a ha
  have eqm (x y : ℕ) : decode o (o.mix (K-j*b.score) x y) i =
      if i+j*b.score<K then decode o x i else decode o y i := by
    simp only [decode,ok.mix_get]
    by_cases h : i+j*b.score<K
    · simp [h,show i<K-j*b.score by omega]
    · simp [h,show ¬i<K-j*b.score by omega]
  by_cases active : i+j*b.score<K
  · simp only [unpack,eqm,if_pos active,advance,ai]
    by_cases legalj : legal up j b.size
    · simp [choose,legalj] at hr
      have rm : decode o r i = min (decode o prev.2 i) (decode o a i) := by
        simp only [decode,ok.min_get hr hi,Nat.cast_min,min_sub_sub_right]
      simp only [if_pos legalj,rm,ai]
    · simp [choose,legalj] at hr
      simp [legalj,hr]
  · simp only [unpack,eqm,if_neg active]

private theorem scans_spec {o : Ops} (ok : Correct o) {top i : ℕ} (hi : i≤top)
    (b : Group) (hv : 0<b.score) (w : Pair) (up : Bool) (j : ℕ) (v : ℕ×ℕ)
    (h : scans o (top+1) b w up j = some v) :
    unpack o v i = scan Grid.Q b (wordTable o w) up i (min j ((top-i)/b.score)) := by
  induction j generalizing v with
  | zero => simpa only [unpack,scans,min_eq_left (Nat.zero_le _),scan] using
      start_spec ok (Nat.lt_succ_of_le hi) w up v h
  | succ j ih =>
    simp only [scans,bind,Option.bind_eq_some_iff] at h
    obtain ⟨prev,hold,hnext⟩ := h
    rw [extend_spec ok (Nat.lt_succ_of_le hi) b w up (j+1) prev v hnext,ih _ hold]
    by_cases hj : j+1≤(top-i)/b.score
    · have hmul := (Nat.le_div_iff_mul_le hv).mp hj
      rw [if_pos (by omega),min_eq_left hj,min_eq_left (by omega : j≤(top-i)/b.score)]
      rfl
    · have hmul : ¬(j+1)*b.score ≤ top-i := fun h => hj ((Nat.le_div_iff_mul_le hv).mpr h)
      rw [if_neg (by omega),min_eq_right (by omega : (top-i)/b.score≤j+1),
        min_eq_right (by omega : (top-i)/b.score≤j)]

private theorem best_congr {o : Ops} {top : ℕ} {t : Table} {w : Pair}
    (known : Agrees o top t w) (b : Group) (up : Bool) (i : ℕ) (hi : i≤top) :
    best Grid.Q top b t up i = best Grid.Q top b (wordTable o w) up i := by
  have read (u : Bool) (s : ℕ) (hs : s≤top) : t.atSign u s = (wordTable o w).atSign u s := by
    cases u
    · exact (known _ hs).2
    · exact (known _ hs).1
  have same (j : ℕ) (hj : i+j*b.score ≤ top) :
      scan Grid.Q b t up i j = scan Grid.Q b (wordTable o w) up i j := by
    induction j with
    | zero => simp [scan,read up i hi,(known _ hi).1]
    | succ j ih =>
      have hl : i+j*b.score≤top := by rw [Nat.succ_mul] at hj; omega
      simp only [scan, ih hl,read _ _ hj]
  unfold best
  split_ifs
  · exact read up i hi
  · apply congrArg Prod.snd
    apply same
    have m := (Nat.mul_le_mul_right b.score
      (min_le_right b.size ((top-i)/b.score))).trans (Nat.div_mul_le_self (top-i) b.score)
    omega

/-- A successful batch verifies every cell of one exact table update. -/
theorem stage_agrees {o : Ops} (ok : Correct o) {top : ℕ} {b : Group} (hv : 0 < b.score)
    {t : Table} {old next : Pair} (known : Agrees o top t old)
    (checked : stage o top b old = some next) :
    Agrees o top (step Grid.Q top b t) next := by
  intro i hi
  have hi' := Nat.lt_succ_of_le hi
  simp only [step,Array.getElem?_eq_getElem,Array.size_ofFn,hi',Array.getElem_ofFn,
    Option.getD_some,best_congr known b true i hi,best_congr known b false i hi]
  by_cases empty : b.size=0
  · simp [stage,empty] at checked
    simp [best,empty,checked,Table.atSign]
  · simp only [stage,if_neg empty,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at checked
    obtain ⟨p,hp,n,hn,a,ha,c,hc,rfl⟩ := checked
    have up := congrArg Prod.snd (scans_spec ok hi b hv old true _ p hp)
    have lo := congrArg Prod.snd (scans_spec ok hi b hv old false _ n hn)
    have bound : (top-i)/b.score≤top/b.score := Nat.div_le_div_right (Nat.sub_le top i)
    have cap : min (min b.size (top/b.score)) ((top-i)/b.score) = min b.size ((top-i)/b.score) := by
      rw [min_assoc,min_eq_right bound]
    simp only [unpack,cap] at up lo
    obtain ⟨hla,ha'⟩ := ok.sub_get ha hi'
    obtain ⟨hlc,hc'⟩ := ok.sub_get hc hi'
    have Zp : (o.get a i:ℤ) = decode o p.2 i := by
      rw [ha',Int.natCast_sub hla,ok.bias_get hi']; rfl
    have Zn : -(o.get c i:ℤ) = decode o n.2 i := by
      rw [hc',Int.natCast_sub hlc,ok.bias_get hi']; unfold decode; ring
    simp only [best,if_neg empty,wordTable] at up lo ⊢
    exact ⟨up.symm.trans Zp.symm,lo.symm.trans Zn.symm⟩

/-- `runWords` takes the same reverse-order score bins as the original row. -/
def runWords (o : Ops) (top : ℕ) (seed : Pair) : Bins → Option Pair
  | [] => some seed
  | (v,ps)::bs => do
    let w ← runWords o top seed bs
    stage o top (fromPrimes Grid.Q top v ps) w

theorem runWords_agrees {o : Ops} (ok : Correct o) (top : ℕ) (x : ℕ→ℕ) (base : Pair)
    (initial : Agrees o top (seed Grid.Q x) base) (bs : Bins)
    (scored : ∀ g∈bs, 0<g.1) {next : Pair} (checked : runWords o top base bs = some next) :
    Agrees o top (run Grid.Q top x bs) next := by
  induction bs generalizing next with
  | nil =>
    have eq : base=next := Option.some.inj checked
    exact eq ▸ initial
  | cons g bs ih =>
    obtain ⟨v,ps⟩ := g
    simp only [runWords,bind,Option.bind_eq_some_iff] at checked
    obtain ⟨w,h,hnext⟩ := checked
    exact stage_agrees ok (b:=fromPrimes Grid.Q top v ps) (scored _ (List.mem_cons_self ..))
      (ih (fun g h => scored _ (List.mem_cons_of_mem _ h)) h) hnext

end LegendreP2.FiniteSieve.Simd
