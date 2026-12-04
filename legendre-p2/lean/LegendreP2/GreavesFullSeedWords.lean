module

public import LegendreP2.GreavesFullWheelSeed
public import LegendreP2.GreavesSoftRowsAgreement
public meta import LegendreP2.GreavesFullWheelFees
public meta import LegendreP2.GreavesStride
public meta import LegendreP2.Grid
public meta import LegendreP2.SimdWords

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.Greaves.Wheel.Full.PackedSeed
open FiniteSieve Simd
open Packed (Pair)
open SimdWords (radix width digit)

/- Cache the 128 mantissas. Their exact values are independently checked against `Grid.cell`. -/
open Lean Meta Elab Term in
elab "jointFullSeedGrid%" : term => do
  let cells := (List.range 128).map fun j => mkNatLit (Grid.cell j).2
  mkAppM ``List.toArray #[←mkListLit (mkConst ``Nat) cells]

def mantissas : Array ℕ := jointFullSeedGrid%

private theorem mantissas_eq : ∀ j : Fin 128, mantissas[j.val]?.getD 0 = (Grid.cell j.val).2 :=
  by decide +kernel

def fastUpper (z : ℤ) : ℕ :=
  let k := z/128
  if 0≤k then (mantissas[(z%128).toNat]?.getD 0)*2^k.toNat
  else if 44≤(-k).toNat then 1 else Elementary.up (mantissas[(z%128).toNat]?.getD 0) (2^(-k).toNat)

private theorem fastUpper_eq (z : ℤ) : fastUpper z = Grid.upper z := by
  have h := mantissas_eq ⟨(z%128).toNat,by omega⟩
  simp only [fastUpper,Grid.upper,h]

def rowSeed (e : ℕ) := Full.seed fun s=>Grid.upper ((s:ℤ)-(e+127:ℕ))

def initialTable := strideTable 4 (Full.seed (fun s=>fastUpper ((s:ℤ)-(First.start+127:ℕ))))

private def packSeed (base : ℕ) : ℕ → Pair
  | 0 => if base≤4095 then ⟨(initialTable.pos base).toNat,(- initialTable.neg base).toNat⟩ else ⟨0,0⟩
  | k+1 =>
    let n := 2^k
    let l := packSeed base k
    let r := packSeed (base+n) k
    ⟨l.a+(r.a <<< (width*n)),l.b+(r.b <<< (width*n))⟩

open Lean Elab Term in
elab "jointFullWords%" : term => do
  let w := packSeed 0 12
  return mkApp2 (mkConst ``Pair.mk) (mkNatLit w.a) (mkNatLit w.b)

/-- An explicit pair of 4096-lane integers, with zeroes outside the master row. -/
def startWords : Pair := jointFullWords%

def checkSeed (base : ℕ) : ℕ → Pair → Bool
  | 0,w => if 4095<base then true else
      decide (initialTable.pos base = (digit w.a 0:ℤ) ∧ initialTable.neg base = -(digit w.b 0:ℤ))
  | k+1,w =>
    let n := 2^k
    checkSeed base k (w.map fun x => SimdWords.mix n x 0) &&
    checkSeed (base+n) k (w.map fun x => SimdWords.drop x n)

private theorem checkSeed_sound {base k : ℕ} {w : Pair} (h : checkSeed base k w = true)
    {i : ℕ} (hi : i<2^k) (hs : base+i≤4095) :
    initialTable.pos (base+i) = (digit w.a i:ℤ) ∧ initialTable.neg (base+i) = -(digit w.b i:ℤ) := by
  induction k generalizing base i w with
  | zero =>
    have e : i=0 := by simpa using hi
    subst i
    simpa [checkSeed,show ¬4095<base by omega] using h
  | succ k ih =>
    rw [checkSeed,Bool.and_eq_true] at h
    by_cases low : i<2^k
    · simpa only [Packed.Pair.map,SimdWords.mix_get,if_pos low] using ih h.1 low hs
    · have had : 2^k+(i-2^k)=i := by omega
      have idx : i-2^k<2^k := by rw [pow_succ] at hi; omega
      have v := ih h.2 idx (by omega)
      simpa only [Packed.Pair.map,SimdWords.digit_drop,Nat.add_assoc,had] using v

theorem checked_join {base k : ℕ} (w : Pair)
    (l : checkSeed base k (w.map fun x => SimdWords.mix (2^k) x 0) = true)
    (r : checkSeed (base+2^k) k (w.map fun x => SimdWords.drop x (2^k)) = true) :
    checkSeed base (k+1) w = true := by
  simp only [checkSeed,Bool.and_eq_true]; exact ⟨l,r⟩

open Lean Meta Elab Term in
private partial def certifyChunk (a k : ℕ) (w : Pair) : TermElabM Expr := do
  let name := (← getCurrNamespace) ++ Name.mkSimple s!"startWordsChunk{a}_{k}"
  let pair := mkApp2 (mkConst ``Pair.mk) (mkNatLit w.a) (mkNatLit w.b)
  let claim ← mkEq (mkApp3 (mkConst ``checkSeed) (mkNatLit a) (mkNatLit k) pair) (mkConst ``Bool.true)
  let proof ← if k≤6 then mkEqRefl (mkConst ``Bool.true) else do
    let j := k-1
    let n := 2^j
    let l ← certifyChunk a j (w.map fun x => SimdWords.mix n x 0)
    let r ← certifyChunk (a+n) j (w.map fun x => SimdWords.drop x n)
    pure (mkAppN (mkConst ``checked_join) #[mkNatLit a,mkNatLit j,pair,l,r])
  addDecl (.thmDecl {name,type:=claim,value:=proof,levelParams:=[]})
  return mkConst name

open Lean Meta Elab Command in
elab "certifyFullWheelStart" : command => liftTermElabM do
  let proof ← certifyChunk 0 12 (packSeed 0 12)
  let type ← mkEq (mkApp3 (mkConst ``checkSeed) (mkNatLit 0) (mkNatLit 12) (mkConst ``startWords)) (mkConst ``Bool.true)
  let name := (← getCurrNamespace) ++ `startWordsChecked
  addDecl (.thmDecl {name,type,value:=proof,levelParams:=[]})

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
certifyFullWheelStart

/-- Every positive and negative entry of the period-2310 Greaves seed agrees
with its explicit 160-bit field. -/
theorem startWords_agrees : Agrees words 4095
    (strideTable 4 (rowSeed First.start)) startWords := by
  intro i hi
  have v := checkSeed_sound startWordsChecked (i:=i) (by norm_num; omega) (by simpa using hi)
  simpa only [Nat.zero_add,initialTable,fastUpper_eq,rowSeed,wordTable,words] using v

/-- Extend this master to any higher grid whose shift is a multiple of four. -/
def extended (d : ℕ) : Pair := startWords.map fun w=>SoftRows.extendWord w d

private theorem digits_extend (w d i : ℕ) :
    SimdWords.digit (SoftRows.extendWord w d) i=SimdWords.digit w (i-d) := by
  rw [SoftRows.extendWord,SimdWords.mix_get]
  by_cases small : i<d
  · rw [if_pos small,SimdWords.digit_splat d _ i (SimdWords.digit_lt ..),if_pos small,
      Nat.sub_eq_zero_of_le small.le]
  · have le : d ≤ i := by omega
    have eq : SimdWords.drop (w*SimdWords.radix^d) d=w := by
      rw [SimdWords.drop,Nat.shiftRight_eq_div_pow,SimdWords.radix,←pow_mul]
      exact Nat.mul_div_cancel _ (by positivity)
    rw [if_neg small,←show d+(i-d)=i by omega,←SimdWords.digit_drop,eq]
    congr 2 <;> omega

private theorem tiny {s : ℤ} (h : s≤ -5632) : Grid.upper s=1 := by
  simp only [Grid.upper,if_neg (by omega : ¬0≤s/128),if_pos (by omega : 44≤(-(s/128)).toNat)]

private theorem mantissa (d i : ℕ) :
    Grid.upper ((4*i:ℕ)-(SoftRows.start d+127:ℕ):ℤ)=
      Grid.upper ((4*(i-d):ℕ)-(First.start+127:ℕ):ℤ) := by
  by_cases h : d ≤ i
  · congr 1;unfold SoftRows.start;omega
  · rw [tiny (by unfold SoftRows.start First.start;omega),tiny (by unfold First.start;omega)]

theorem extended_agrees (d : ℕ) : Agrees words (SoftRows.bound d) (strideTable 4 (rowSeed (SoftRows.start d))) (extended d) := by
  intro i hi
  have h := startWords_agrees (i-d) (by unfold SoftRows.bound First.shortTop at hi;omega)
  have m := mantissa d i
  simpa only [extended,Packed.Pair.map,wordTable,words,rowSeed,strideTable,
    Full.seed,digits_extend,m] using h

end LegendreP2.Greaves.Wheel.Full.PackedSeed
