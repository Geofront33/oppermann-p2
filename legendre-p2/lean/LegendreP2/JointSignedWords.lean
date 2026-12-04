module

public import LegendreP2.JointLaneProduct
public import LegendreP2.SimdStage
public import LegendreP2.JointLinear

@[expose] public section

namespace LegendreP2.Joint.Packed
open FiniteSieve SimdWords
def bias : ℕ:=2^72
def view (w i : ℕ) : ℤ := (digit w i:ℤ)-bias
def biasWord (K : ℕ):=splat K bias

private theorem bg (K i : ℕ) (hi : i<K) : digit (biasWord K) i=bias := by
  rw [biasWord,digit_splat _ _ _ (by decide),if_pos hi]

/-- Charge values and their signed negatives use a common offset. -/
def add (K a b : ℕ) : Option ℕ := do
  let x←checkedAdd K a b
  checkedSub K x (biasWord K)

theorem add_get {K a b w i : ℕ} (h : add K a b=some w) (hi : i<K) :
    view w i=view a i+view b i := by
  simp only [add,bind,Option.bind_eq_some_iff] at h
  obtain ⟨x,ha,hs⟩:=h
  have h1:=checkedAdd_get ha i
  have h2:=checkedSub_get hs i
  rw [bg _ _ hi] at h2
  unfold view;omega

theorem minimum_get {K a b w i : ℕ} (h : guardedMin K a b=some w) (hi : i<K) :
    view w i=min (view a i) (view b i) := by
  unfold view
  rw [guardedMin_get h hi]
  omega

def parts (K a : ℕ) : Option (ℕ×ℕ) := do
  let z ← guardedMin K a (biasWord K)
  let pos ← checkedSub K a z
  let neg ← checkedSub K (biasWord K) z
  return (pos,neg)

theorem parts_get {K a i : ℕ} {p : ℕ×ℕ} (h : parts K a=some p) (hi : i<K) :
    digit p.1 i=(view a i).toNat ∧ digit p.2 i=(-view a i).toNat := by
  simp only [parts,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨z,hm,l,hl,r,hr,rfl⟩:=h
  have m:=guardedMin_get hm hi
  have x:=checkedSub_get hl i
  have y:=checkedSub_get hr i
  rw [bg _ _ hi] at m y
  change digit l i=_ ∧ digit r i=_
  unfold view
  by_cases le : digit a i≤bias
  · rw [min_eq_left le] at m;omega
  · rw [min_eq_right (by omega)] at m;omega

def offset (K p n : ℕ) : Option ℕ := do
  let x←checkedAdd K (biasWord K) p
  checkedSub K x n

theorem offset_get {K p n w i : ℕ} (h : offset K p n=some w) (hi : i<K) :
    view w i=(digit p i:ℤ)-digit n i := by
  simp only [offset,bind,Option.bind_eq_some_iff] at h
  obtain ⟨x,ha,hs⟩:=h
  have h1:=checkedAdd_get ha i
  have h2:=checkedSub_get hs i
  rw [bg _ _ hi] at h1
  unfold view;omega

def scale (K lo high w : ℕ) : Option ℕ := do
  let p←parts K w
  let u←checkedMulDiv K p.1 high true
  let l←checkedMulDiv K p.2 lo false
  offset K u l

private theorem natural_ceiling (x : ℕ) :
    ceilZ (x:ℤ) Grid.Q = (((x+(Grid.Q-1))/Grid.Q:ℕ):ℤ) := by
  simp only [ceilZ,Grid.Q,Int.natCast_ediv,Nat.cast_add]
  norm_num;omega

theorem scale_get {K w v i : ℕ} (g : Group) (j : ℕ)
    (h : scale K (g.low j) (g.high j) w=some v) (hi : i<K) :
    view v i=addterm Grid.Q g (view w i) j := by
  simp only [scale,bind,Option.bind_eq_some_iff] at h
  obtain ⟨p,hp,x,hx,y,hy,ho⟩:=h
  obtain ⟨a,b⟩:=parts_get hp hi
  rw [offset_get ho hi,checkedMulDiv_get hx hi,checkedMulDiv_get hy hi,a,b]
  by_cases z : 0≤view w i
  · have bz : (-view w i).toNat=0:=Int.toNat_eq_zero.mpr (by omega)
    rw [bz,addterm,if_pos z,←Int.toNat_of_nonneg z,←Nat.cast_mul,natural_ceiling]
    simp [Grid.Q]
  · have bz : (view w i).toNat=0:=Int.toNat_eq_zero.mpr (by omega)
    have vz : view w i= -(((-view w i).toNat:ℕ):ℤ) := by rw [Int.toNat_of_nonneg (by omega)];omega
    simp only [bz,zero_mul,if_true,if_false,Nat.zero_add,Nat.add_zero,show (2^43-1)/2^43=0 by decide,
      Nat.cast_zero,zero_sub,addterm,if_neg z]
    conv_rhs => rw [vz,neg_mul,ceilZ,neg_neg,←Nat.cast_mul,←Int.natCast_ediv]
    rfl

def plainMul (K x c : ℕ) : Option ℕ :=
  if fits K 90 x && c<2^32 then some (x*c) else none

theorem plainMul_get {K x c v i : ℕ} (h : plainMul K x c=some v) :
    digit v i=digit x i*c := by
  unfold plainMul at h
  split at h
  · rename_i good
    have both : fits K 90 x=true ∧ c<2^32 := by simpa using good
    cases h;apply digit_mul;intro j hj
    exact (Nat.mul_le_mul (fits_bound (by decide) both.1 j).le both.2.le).trans_lt
      (by decide : 2^90*2^32<radix)
  · contradiction

end LegendreP2.Joint.Packed
