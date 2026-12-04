module

public import LegendreP2.JointSignedWords

@[expose] public section

namespace LegendreP2.Joint.Packed
open FiniteSieve SimdWords

/-- The hard sieve columns hold nonnegative upper and lower magnitudes. The joint
columns use the signed offset and can take either sign. -/
inductive Expr where
  | num (z : ℤ)
  | coord
  | get (col shift : ℕ)
  | add (x y : Expr)
  | sub (x y : Expr)
  | least (x y : Expr)
  | term (lo hi : ℕ) (x : Expr)
  | hard (scale : Expr) (pos neg shift : ℕ)
  | left (cut : ℕ) (x y : Expr)

def scalarTerm (lo hi : ℕ) (v : ℤ) := ceilZ (v*(if 0≤v then hi else lo:ℕ)) Grid.Q

def Expr.scalar (env : ℕ→ℕ→ℕ) (K i : ℕ) : Expr→ℤ
  | .num z=>z
  | .coord=>(4*i:ℕ)
  | .get c d=>if i+d<K then (env c (i+d):ℤ)-bias else 0
  | .add x y=>x.scalar env K i+y.scalar env K i
  | .sub x y=>x.scalar env K i-y.scalar env K i
  | .least x y=>min (x.scalar env K i) (y.scalar env K i)
  | .term a b x=>scalarTerm a b (x.scalar env K i)
  | .hard x a b d=>linear (x.scalar env K i) (env a (i+d)) (-(env b (i+d):ℤ))
  | .left k x y=>if i<k then x.scalar env K i else y.scalar env K i

def literal (K : ℕ) (v : ℤ) : Option ℕ :=
  let t := (bias:ℤ)+v
  if 0≤t ∧ t < (radix:ℤ) then some (splat K t.toNat) else none

private theorem literal_get {K i out : ℕ} {v : ℤ} (h : literal K v=some out) (hi : i<K) :
    view out i=v := by
  simp only [literal] at h
  split at h
  · rename_i ok
    cases h
    rw [view,digit_splat _ _ _ (by omega),if_pos hi,Int.toNat_of_nonneg ok.1];omega
  · contradiction

def variableScale (K x a b : ℕ) : Option ℕ := do
  let s←parts K x
  let p←checkedHadamard K 16 a s.1
  let n←checkedHadamard K 16 b s.2
  offset K p n

private theorem variable_get {K x a b i o : ℕ} (h : variableScale K x a b=some o) (hi : i<K) :
    view o i=linear (view x i) (digit a i) (-(digit b i:ℤ)) := by
  simp only [variableScale,bind,Option.bind_eq_some_iff] at h
  obtain ⟨s,hs,p,hp,n,hn,ho⟩:=h
  obtain ⟨ah,bh⟩:=parts_get hs hi
  rw [offset_get ho hi,checkedHadamard_get hp hi,checkedHadamard_get hn hi,ah,bh]
  by_cases positive : 0≤view x i
  · simp only [linear,if_pos positive,Int.toNat_eq_zero.mpr (by omega : -view x i≤0),mul_zero,Nat.cast_zero,
      sub_zero,Nat.cast_mul,Int.toNat_of_nonneg positive];ring
  · simp only [linear,if_neg positive,Int.toNat_eq_zero.mpr (by omega : view x i≤0),mul_zero,Nat.cast_zero,
      zero_sub,Nat.cast_mul,Int.toNat_of_nonneg (by omega : 0≤ -view x i)];ring

def Expr.run (K coords : ℕ) (regs : ℕ→ℕ) : Expr→Option ℕ
  | .num z=>literal K z
  | .coord=>some coords
  | .get c d=>some (mix (K-d) (drop (regs c) d) (biasWord K))
  | .add x y=>do Packed.add K (←x.run K coords regs) (←y.run K coords regs)
  | .sub x y=>do
    let p←x.run K coords regs
    let n←y.run K coords regs
    offset K p n
  | .least x y=>do guardedMin K (←x.run K coords regs) (←y.run K coords regs)
  | .term a b x=>do scale K a b (←x.run K coords regs)
  | .hard x a b d=>do variableScale K (←x.run K coords regs) (drop (regs a) d) (drop (regs b) d)
  | .left k x y=>do return mix k (←x.run K coords regs) (←y.run K coords regs)

theorem Expr.run_get {K coords : ℕ} (regs : ℕ→ℕ) (e : Expr)
    {i : ℕ} (hi : i<K) (coord : view coords i=(4*i:ℕ)) {out : ℕ} (h : e.run K coords regs=some out) :
    view out i=e.scalar (fun c x=>digit (regs c) x) K i := by
  induction e generalizing out with
  | num z =>exact literal_get h hi
  | coord =>cases h;exact coord
  | get c d =>
    cases h
    simp only [view,mix_get,scalar,digit_drop]
    by_cases ok : i+d<K
    · rw [if_pos (by omega : i<K-d),if_pos ok,Nat.add_comm d i]
    · rw [if_neg (by omega : ¬i<K-d),if_neg ok,biasWord,digit_splat _ _ _ (by decide),if_pos hi];omega
  | add x y hx hy =>
    simp only [run,bind,Option.bind_eq_some_iff] at h
    obtain ⟨l,hl,r,hr,h⟩:=h
    rw [add_get h hi,hx hl,hy hr];rfl
  | sub x y hx hy =>
    simp only [run,bind,Option.bind_eq_some_iff] at h
    obtain ⟨l,hl,r,hr,h⟩:=h
    rw [offset_get h hi]
    have a:=hx hl;have b:=hy hr
    change _=x.scalar _ _ _-y.scalar _ _ _
    unfold view at a b;omega
  | least x y hx hy =>
    simp only [run,bind,Option.bind_eq_some_iff] at h
    obtain ⟨l,hl,r,hr,h⟩:=h
    rw [minimum_get h hi,hx hl,hy hr];rfl
  | term a b x hx =>
    simp only [run,bind,Option.bind_eq_some_iff] at h
    obtain ⟨l,hl,h⟩:=h
    let g : Group:=⟨1,0,fun _=>a,fun _=>b⟩
    rw [scale_get g 0 h hi,hx hl];rfl
  | hard x a b d hx =>
    simp only [run,bind,Option.bind_eq_some_iff] at h
    obtain ⟨l,hl,h⟩:=h
    rw [variable_get h hi,hx hl,digit_drop,digit_drop,Nat.add_comm d i];rfl
  | left k x y hx hy =>
    simp only [run,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨l,hl,r,hr,rfl⟩:=h
    unfold view
    rw [mix_get]
    by_cases lt : i<k
    · simpa only [if_pos lt,scalar,view] using hx hl
    · simpa only [if_neg lt,scalar,view] using hy hr

end LegendreP2.Joint.Packed
