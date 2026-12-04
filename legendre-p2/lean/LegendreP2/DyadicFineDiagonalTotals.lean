module

public import LegendreP2.DyadicFineDiagonalPrice

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.Fine
open Finset BlockSieve DoubleMark
set_option maxRecDepth 12000

theorem ordered_total {n : ℕ} (hn : 1≤n) (boxes : Finset (ℕ×ℕ))
    (legit : ∀r∈boxes,212<r.1) :
    (∑r∈boxes,orderedMass n r.1 r.2) ≤
       ∑m∈Dyadic.survivors n 2096, WindowMass.weight n m*WeightedCertificate.refund 2097 1027 m := by
  let f := fun r : ℕ×ℕ=>orderedBox r.1 r.2
  have dis : (boxes: Set (ℕ×ℕ)).PairwiseDisjoint f := by
    intro a _ b _ ne
    apply Finset.disjoint_left.mpr
    intro r ha hb
    obtain ⟨p,q⟩:=mem_product.mp (mem_filter.mp ha).1
    obtain ⟨p',q'⟩:=mem_product.mp (mem_filter.mp hb).1
    exact ne (Prod.ext (unique_block p p') (unique_block q q'))
  let pairs:=boxes.biUnion f
  have valid (r : ℕ×ℕ) (hr : r∈pairs) : r.1.Prime ∧ r.2.Prime ∧ r.1<r.2 ∧ Dyadic.cutoff 2096≤r.1 := by
    obtain ⟨b,hb,mem⟩:= mem_biUnion.mp hr
    obtain ⟨pq,pp⟩:=mem_filter.mp mem
    obtain ⟨p,q⟩:=mem_product.mp pq
    obtain ⟨pr,pl,pu⟩:=mem_block.mp p
    obtain ⟨qr,ql,qu⟩:=mem_block.mp q
    have left:=legit b hb
    refine ⟨pr,qr,pp,le_of_not_gt ?_⟩
    intro hh
    have ep : r.1∈prefixPrimes 212 := by
      rw [cutoff_prefix,DyadicMass.mem_primesBelow]; exact ⟨pr,hh⟩
    exact (mem_prefix.mp ep).2.not_ge ((Nat.pow_le_pow_right (by decide) (by omega : 212≤b.1-1)).trans pl)
  have bound := DyadicMass.actual_refund (n:=n) (a:=2096) hn 2097 1027 pairs
    (fun r=>(r.1:ℝ)+1) (fun r=>max 0 (2097-1027-(score r.1+score r.2))) (by
      intro r hr; obtain ⟨p,q,lt,cut⟩:=valid r hr
      exact ⟨p,q,lt,cut,by linarith,le_rfl⟩)
  change (∑r∈pairs,DyadicMass.pairRefund n 2097 1027 r)≤_ at bound
  simpa only [pairs,Finset.sum_biUnion dis,f,orderedMass] using bound


noncomputable def inclusiveRow (n v : ℕ) := ∑t∈Icc v (1060-v),orderedMass n v t

theorem inclusive_total (n count : ℕ) (hn : 1≤n) :
    (∑v∈Ioc 212 (212+count),inclusiveRow n v)≤
      ∑m∈Dyadic.survivors n 2096,WindowMass.weight n m*WeightedCertificate.refund 2097 1027 m := by
  let edges := Ioc 212 (212+count)
  let cells (v : ℕ) := (Icc v (1060-v)).image (fun t=>(v,t))
  have dis : (edges:Set ℕ).PairwiseDisjoint cells := by
    intro a _ b _ ne
    apply disjoint_left.mpr
    intro r x y
    obtain ⟨x,_,ex⟩:=mem_image.mp x
    obtain ⟨y,_,ey⟩:=mem_image.mp y
    exact ne (congrArg Prod.fst (ex.trans ey.symm))
  have b := ordered_total hn (edges.biUnion cells) (by
    intro r hr
    obtain ⟨v,hv,h⟩:=mem_biUnion.mp hr
    change r∈(Icc v (1060-v)).image (fun t=>(v,t)) at h
    obtain ⟨t,ht,rfl⟩:=mem_image.mp h
    exact (mem_Ioc.mp hv).1)
  rw [sum_biUnion dis] at b
  have each (v : ℕ) : (∑r∈cells v,orderedMass n r.1 r.2)=inclusiveRow n v := by
    unfold cells inclusiveRow
    rw [sum_image]
    intro x _ y _ e; exact congrArg Prod.snd e
  simpa only [each,edges] using b


theorem combine_refunds (n j : ℕ) (hn : 1≤n) (top : j≤100) :
    (∑v∈Ioc 212 (212+j),rowMass n v) + (∑v∈Ioc 212 (212+j),orderedMass n v v) ≤
     ∑m∈Dyadic.survivors n 2096,WindowMass.weight n m*WeightedCertificate.refund 2097 1027 m := by
  rw [←sum_add_distrib]
  apply le_trans _ (inclusive_total n j hn)
  apply sum_le_sum;intro v hv
  obtain ⟨l,r⟩:=mem_Ioc.mp hv
  rw [inclusiveRow,Icc_eq_cons_Ioc (by omega),sum_cons,add_comm]
  apply le_of_eq;congr 1
  apply sum_congr rfl;intro t ht
  rw [orderedMass,off_diagonal (mem_Ioc.mp ht).1];rfl

def diagWatch (lo : ℕ) (start : Record) : ℕ→Option Record
  | 0=>some start
  | j+1=>do
    let (p,paid)←diagWatch lo start j
    let v:=lo+j+1
    let w←run 4241 (4*(lo+j)) p 4
    return (w,paid+diagonalFee v (projected w false (v+v)))

theorem diagWatch_join {lo a b : ℕ} {x y z : Record} (first : diagWatch lo x a=some y)
    (last : diagWatch (lo+a) y b=some z) : diagWatch lo x (a+b)=some z := by
  induction b generalizing z with
  | zero=>obtain rfl:=Option.some.inj last;simpa using first
  | succ b ih =>
    simp only [diagWatch,bind,Option.bind_eq_some_iff] at last ⊢
    obtain ⟨p,previous,post⟩:=last
    exact ⟨p,ih previous,by simpa [Nat.add_assoc] using post⟩

theorem diagWatch_sound {C : ℝ} (d : Cutpoints.Dusart56 C) (theta : DyadicPrimeMass.Theta4) {n j : ℕ}
    {start out : Record} (hn : 0<n) (old : Word 16 n 4241 (prefixPrimes 212) start.1)
    (zero : start.2=0) (top : j≤100) (eq : diagWatch 212 start j=some out) :
    Word 16 n 4241 (prefixPrimes (212+j)) out.1 ∧
    (out.2:ℝ)*1027*firstScale n ≤ (S:ℝ)*∑v∈Ioc 212 (212+j),orderedMass n v v := by
  induction j generalizing out with
  | zero=>obtain rfl:=Option.some.inj eq;simpa [zero] using old
  | succ j ih =>
    simp only [diagWatch,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at eq
    obtain ⟨⟨w,fee⟩,prior,newWord,hs,rfl⟩:=eq
    obtain ⟨state,paid⟩:=ih (by omega) prior
    have pp : primesAt (4*(212+j))=prefixPrimes (212+j) := by rw [high_prefix (by omega)];congr 1;omega
    have ss : primesAt (4*(212+j)+4)=prefixPrimes (212+(j+1)) := by rw [high_prefix (by omega)];congr 1;omega
    rw [←pp] at state
    have next:=run_sound d hn state hs
    rw [ss] at next
    have feeB:=diagonal_physical theta hn (by omega : 212<212+(j+1)) (by omega) next
    refine ⟨next,?_⟩
    rw [show 212+(j+1)=(212+j)+1 by omega,sum_Ioc_succ_top (by omega : 212≤212+j),mul_add]
    simpa only [Nat.cast_add,add_mul,Nat.add_assoc] using add_le_add paid feeB

end LegendreP2.DyadicBlockMachine.Fine
