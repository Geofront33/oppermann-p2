module

public import LegendreP2.DyadicBlockRefundBoxes

@[expose] public section

namespace LegendreP2.DyadicBlockMachine
set_option maxRecDepth 10000
open Finset
open FiniteSieve.SimdWords (digit)

def rowFee (v : ℕ) (w : Pair) := ∑t ∈ Ioc v (1060-v),boxFee v t (digit (lane w false) (v+t))
noncomputable def rowMass (n v : ℕ) := ∑t ∈ Ioc v (1060-v),boxMass n v t

theorem row_fee_physical (theta : DyadicPrimeMass.Theta4) {n v : ℕ} {w : Pair}
    (hn : 0<n) (hv : 212<v) (physical : TrueWord n (prefixPrimes v) 1061 w) :
    (rowFee v w:ℝ)*1027*firstScale n≤S*rowMass n v := by
  simp only [rowFee,rowMass,Nat.cast_sum,sum_mul,mul_sum]
  apply sum_le_sum
  intro t hh
  obtain ⟨lt,cap⟩ := mem_Ioc.mp hh
  exact fee_physical theta hn hv lt (by omega) (by omega) physical

abbrev Record := Pair×ℕ
def observe (lo : ℕ) (start : Record) : ℕ→Option Record
  | 0 => some start
  | j+1 => do
    let (last,fee) ← observe lo start j
    let v := lo+j+1
    let next ← stageAt 1061 v last
    return (next,fee+rowFee v next)

theorem observe_join {lo a b : ℕ} {x y z : Record} (first : observe lo x a=some y)
    (last : observe (lo+a) y b=some z) : observe lo x (a+b)=some z := by
  induction b generalizing z with
  | zero => obtain rfl:=Option.some.inj last; simpa using first
  | succ b ih =>
    simp only [observe,bind,Option.bind_eq_some_iff] at last ⊢
    obtain ⟨p,prior,post⟩:=last
    exact ⟨p,ih prior,by simpa [Nat.add_assoc] using post⟩

theorem observe_true (theta : DyadicPrimeMass.Theta4) {C : ℝ} (dusart : Cutpoints.Dusart56 C)
    {n count : ℕ} {start out : Record} (hn : 0<n) (hx : n^2+2*n≤2^525)
    (initial : TrueWord n (prefixPrimes 212) 1061 start.1) (empty : start.2=0)
    (run : observe 212 start count=some out) :
    TrueWord n (prefixPrimes (212+count)) 1061 out.1 ∧
    (out.2:ℝ)*1027*firstScale n ≤ (S:ℝ)*∑v∈Ioc 212 (212+count),rowMass n v := by
  induction count generalizing out with
  | zero =>
    obtain rfl:=Option.some.inj run; simpa [empty] using initial
  | succ j ih =>
    simp only [observe,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨⟨prev,fee⟩,prior,next,one,rfl⟩:=run
    obtain ⟨old,paid⟩:=ih prior
    have single : iterate 1061 (212+j) prev 1=some next := one
    have newState := iterate_true (h:=524) dusart hn hx old single
    have price := row_fee_physical theta hn (by omega : 212<212+j+1) newState
    refine ⟨newState,?_⟩
    have cmp := add_le_add paid price
    rw [show 212+(j+1)=(212+j)+1 by omega,Finset.sum_Ioc_succ_top (by omega : 212≤212+j),mul_add]
    simpa only [Nat.cast_add,add_mul] using cmp

theorem rows_total (n count : ℕ) (hn : 1≤n) :
    (∑v∈Ioc 212 (212+count),rowMass n v)≤
      ∑m∈Dyadic.survivors n 2096,WindowMass.weight n m*WeightedCertificate.refund 2097 1027 m := by
  let edges := Ioc 212 (212+count)
  let cells (v : ℕ) := (Ioc v (1060-v)).image (fun t=>(v,t))
  have dis : (edges:Set ℕ).PairwiseDisjoint cells := by
    intro a _ b _ ne
    apply disjoint_left.mpr
    intro r x y
    obtain ⟨x,_,ex⟩:=mem_image.mp x
    obtain ⟨y,_,ey⟩:=mem_image.mp y
    exact ne (congrArg Prod.fst (ex.trans ey.symm))
  have b := box_total hn (edges.biUnion cells) (by
    intro r hr
    obtain ⟨v,hv,h⟩:=mem_biUnion.mp hr
    change r∈(Ioc v (1060-v)).image (fun t=>(v,t)) at h
    obtain ⟨t,ht,rfl⟩:=mem_image.mp h
    exact ⟨(mem_Ioc.mp hv).1,(mem_Ioc.mp ht).1⟩)
  rw [sum_biUnion dis] at b
  have each (v : ℕ) : (∑r∈cells v,boxMass n r.1 r.2)=rowMass n v := by
    unfold cells rowMass
    rw [sum_image]
    intro x _ y _ e; exact congrArg Prod.snd e
  simpa only [each,edges] using b

end LegendreP2.DyadicBlockMachine
