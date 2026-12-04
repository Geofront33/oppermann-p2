module

public import LegendreP2.SimdGuardedOps

@[expose] public section

namespace LegendreP2.FiniteSieve.Simd.Cache
open SimdWords

/-- Quantities which depend only on the width of a complete score table. -/
structure Masks where
  unit : ℕ
  bits80 : ℕ
  bits117 : ℕ
  bits158 : ℕ
  bits159 : ℕ
  high : ℕ
  rounding : ℕ
  hardBias : ℕ
  signedBias : ℕ
deriving DecidableEq

def make (K : ℕ) : Masks :=
  ⟨splat K 1,splat K (2^80-1),splat K (2^117-1),splat K (2^158-1),splat K (2^159-1),
    splat K (2^158),splat K (2^43-1),splat K Simd.bias,splat K Joint.Packed.bias⟩

def fitsMask (a m : ℕ) := a &&& m == a

def Masks.add (s : Masks) (a b : ℕ) : Option ℕ :=
  if fitsMask a s.bits159 && fitsMask b s.bits159 then some (a+b) else none

def Masks.sub (s : Masks) (a b : ℕ) : Option ℕ :=
  let d:=a-b
  if d+b==a && fitsMask d s.bits159 && fitsMask b s.bits159 then some d else none

def Masks.minimum (s : Masks) (a b : ℕ) : Option ℕ :=
  if !(fitsMask a s.bits158 && fitsMask b s.bits158) then none else
    let d:=s.high+a-b
    let flags:=(d >>> 158) &&& s.unit
    some (a ^^^ ((a ^^^ b) &&& (flags*(radix-1))))

def Masks.mulDiv (s : Masks) (a c : ℕ) (up : Bool) : Option ℕ :=
  if !fitsMask a s.bits80 || 2^70≤c then none else
    let product:=a*c+(if up then s.rounding else 0)
    some ((product >>> 43) &&& s.bits117)

theorem add_eq (K : ℕ) : (make K).add=checkedAdd K := rfl
theorem sub_eq (K : ℕ) : (make K).sub=checkedSub K := rfl
theorem minimum_eq (K : ℕ) : (make K).minimum=min158 K := rfl

theorem mulDiv_eq (K : ℕ) : (make K).mulDiv=mulDiv80 K := by
  funext a c up
  cases up
  · unfold Masks.mulDiv mulDiv80 extract
    simp only [Bool.false_eq_true,if_false,splat,Nat.zero_mul,Nat.add_zero]
    rfl
  · rfl

def blend (k a b : ℕ) : ℕ :=
  let n:=width*k
  (a &&& ((1 <<< n)-1))+((b >>> n) <<< n)

theorem blend_eq : blend=mix := by
  funext k a b
  simp only [blend,Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,
    mix,radix,←pow_mul,mul_comm (b/2^(width*k))]

def atCount {β : Type} (needle : ℕ) (fast : β) (fallback : ℕ→β) (k : ℕ) : β :=
  if k=needle then fast else fallback k

private theorem atCount_eq {β : Type} (K : ℕ) {v : β} {f : ℕ→β} (verified : v=f K) : atCount K v f=f := by
  funext k
  by_cases eq : k=K
  · subst k;simp [atCount,verified]
  · simp [atCount,eq]

def words (K : ℕ) (s : Masks) : Ops := { leanWords with
  biasWord:=atCount K s.hardBias Simd.words.biasWord
  mix:=blend
  add:=atCount K s.add checkedAdd
  sub:=atCount K s.sub checkedSub
  min:=atCount K s.minimum min158
  mulDiv:=atCount K s.mulDiv mulDiv80 }

theorem words_eq (K : ℕ) : words K (make K)=leanWords := by
  have biasEq : atCount K (make K).hardBias (fun k=>splat k Simd.bias)=(fun k=>splat k Simd.bias) :=
    atCount_eq K rfl
  simp only [words,biasEq,atCount_eq K (add_eq K),atCount_eq K (sub_eq K),atCount_eq K (minimum_eq K),
    atCount_eq K (mulDiv_eq K),blend_eq,leanWords,Simd.words]

def Masks.offset (s : Masks) (p n : ℕ) : Option ℕ := do
  let a←s.add s.signedBias p
  s.sub a n

def Masks.signedAdd (s : Masks) (p n : ℕ) : Option ℕ := do
  let a←s.add p n
  s.sub a s.signedBias

def Masks.parts (s : Masks) (w : ℕ) : Option (ℕ×ℕ) := do
  let z←s.minimum w s.signedBias
  let p←s.sub w z
  let n←s.sub s.signedBias z
  return (p,n)

def Masks.scale (s : Masks) (lo hi w : ℕ) : Option ℕ := do
  let p←s.parts w
  let u←s.mulDiv p.1 hi true
  let l←s.mulDiv p.2 lo false
  s.offset u l

theorem offset_eq (K : ℕ) : (make K).offset=Joint.Packed.offset K := rfl
theorem signedAdd_eq (K : ℕ) : (make K).signedAdd=Joint.Packed.add K := rfl
theorem parts_eq (K : ℕ) : (make K).parts=Joint.Packed.leanParts K := rfl

theorem scale_eq (K : ℕ) : (make K).scale=Joint.Packed.leanScale K := by
  funext lo hi w
  simp only [Masks.scale,parts_eq,mulDiv_eq,offset_eq,Joint.Packed.leanScale]

end LegendreP2.FiniteSieve.Simd.Cache
