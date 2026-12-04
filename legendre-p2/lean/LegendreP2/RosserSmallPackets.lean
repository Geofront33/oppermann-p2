module

public import LegendreP2.RosserExactPacket
public import LegendreP2.CompletePrimeCounts
public meta import LegendreP2.RosserExactPacket

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option maxRecDepth 32000

namespace LegendreP2.Rosser.Groups
open Finset BlockSieve
open Lean in
private def natList (xs : List ℕ) : MetaM Expr := Meta.mkListLit (mkConst ``Nat) (xs.map mkNatLit)

def smallPrimes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,
   73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,
   179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,
   283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,
   419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,
   547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,
   661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,
   811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,
   947,953,967,971,977,983,991,997,1009,1013,1019,1021]

def smallBits : ℕ := 28182220701789888395583957103943461995072211371276093773394817721037389106417790289438866172148017890126699187951566217096374886743849126609848603256611393349762448412894354026274823266364850803975048664927981519480733916067958742502208862794925131816984549797804572040263242686667790100524637178534164048044

private theorem bits_id : CompletePrimes.bits%2^1024=smallBits := by rfl
private theorem members_id : CompletePrimes.members 10 0 smallBits=smallPrimes := by rfl
private theorem small_prime_decisions (i : Fin 1024) : i.val∈smallPrimes ↔ Nat.Prime i.val := by
  rw [←members_id,CompletePrimes.mem_members,←bits_id,Nat.testBit_mod_two_pow]
  simp only [Nat.zero_le,zero_add,Nat.sub_zero,true_and,i.isLt,decide_true,Bool.true_and]
  exact (and_iff_right i.isLt).trans (CompletePrimes.bits_spec (i.isLt.trans_le (by decide)))
private theorem small_limit : smallPrimes.all (fun p=>p<1024)=true := by decide +kernel
private theorem small_nodup : smallPrimes.Nodup := by decide +kernel

private theorem small_spec (p : ℕ) : p∈smallPrimes ↔ p<1024 ∧ p.Prime := by
  constructor
  · intro h
    have lt:p<1024:=of_decide_eq_true ((List.all_eq_true.mp small_limit) p h)
    exact ⟨lt,(small_prime_decisions ⟨p,lt⟩).mp h⟩
  · rintro ⟨lt,pr⟩;exact (small_prime_decisions ⟨p,lt⟩).mpr pr

def smallGroup (v : ℕ) := smallPrimes.filter (fun p=>CompletePrimes.score p==v)

theorem small_set {v : ℕ} (bound:v≤40) : (smallGroup v).toFinset=CompletePrimes.bucket v := by
  ext p
  simp only [List.mem_toFinset,smallGroup,List.mem_filter,beq_iff_eq,small_spec,CompletePrimes.bucket,
    mem_filter,CompletePrimes.primeSet_spec (by decide : CompletePrimes.smallLimit≤CompletePrimes.limit)]
  constructor
  · exact fun ⟨⟨l,pr⟩,e⟩=>⟨⟨l.trans_le (by decide),pr⟩,e⟩
  · rintro ⟨⟨_,pr⟩,eq⟩
    have sz:CompletePrimes.score p≤40:=eq.le.trans bound
    rw [CompletePrimes.score,Nat.size_le] at sz
    have p4:p^4≤2^40:=by have z:=Nat.pow_pos pr.pos (n:=4);omega
    have le:p≤1024:=(Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp p4
    have ne:p≠1024:=fun r=>by subst p;exact (by norm_num : ¬Nat.Prime 1024) pr
    exact ⟨⟨by omega,pr⟩,eq⟩

open Lean Meta in
private def stateExpr (a : ExplicitState) : MetaM Expr := do
  let pairs←a.lanes.mapM fun z=>mkAppM ``Prod.mk #[mkNatLit z.1,mkNatLit z.2]
  let ty←mkAppM ``Prod #[mkConst ``Nat,mkConst ``Nat]
  let ar←mkArrayLit ty pairs.toList
  pure (mkApp2 (mkConst ``ExplicitState.mk) ar (mkNatLit a.rho))

open Lean Elab Term in
elab "rosserSmallStates%" : term => do
  let a←(Array.ofFn (fun i:Fin 41=>exactRun (smallGroup i).reverse)).mapM (fun q=>stateExpr q)
  Meta.mkArrayLit (mkConst ``ExplicitState) a.toList

def smallStates : Array ExplicitState := rosserSmallStates%
def smallState (v : ℕ) := smallStates[v]?.getD exactSeed
def smallPacket (v : ℕ) := packetOf (smallState v) (smallGroup v).length

theorem link {p : ℕ} {ps : List ℕ} {a b : ExplicitState}
    (old:exactRun ps=a) (one:appendPrime p a=b) : exactRun (p::ps)=b := by rw [exactRun,old,one]

open Lean Meta Elab Command in
private def certifySmall (v : ℕ) : Term.TermElabM Unit := do
  let mut ps : List Nat := []
  let mut a:=exactSeed
  let mut ae←stateExpr a
  let mut old←mkEqRefl ae
  for p in smallGroup v do
    let next:=appendPrime p a
    let ne←stateExpr next
    let e:=mkAppN (mkConst ``link) #[mkNatLit p,←natList ps,ae,ne,old,←mkEqRefl ne]
    ps:=p::ps
    let ty←mkEq (mkApp (mkConst ``exactRun) (←natList ps)) ne
    let name:=Name.str ``smallStates s!"state{p}"
    addDecl (.thmDecl {name,type:=ty,value:=e,levelParams:=[]})
    old:=mkConst name; a:=next;ae:=ne
  let ty←mkEq (mkApp (mkConst ``exactRun) (←mkAppM ``List.reverse #[mkApp (mkConst ``smallGroup) (mkNatLit v)]))
    (mkApp (mkConst ``smallState) (mkNatLit v))
  addDecl (.thmDecl {name:=Name.str ``smallStates s!"bin{v}",type:=ty,value:=old,levelParams:=[]})

open Lean Elab Command in
elab "checkSmallRosser%" : command => liftTermElabM do
  for v in [:41] do certifySmall v

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
checkSmallRosser%

open Lean Elab Tactic in
elab "closeSmallRosser" : tactic => do
  let gs←getGoals
  for g in gs.zipIdx do
    g.1.assign (mkConst (Name.str ``smallStates s!"bin{g.2}"))
  setGoals []

private theorem small_states : ∀v:Fin 41,exactRun (smallGroup v).reverse=smallState v := by
  intro v;fin_cases v <;> skip
  closeSmallRosser

private theorem small_caps : ∀v:Fin 41,(smallPacket v).ell 1≤Q := by decide +kernel

theorem smallPacket_sound {v : ℕ} (lim:v≤40) : (smallPacket v).Sound (CompletePrimes.bucket v) := by
  let i:Fin 41:=⟨v,by omega⟩
  have eq:explicitPacket (smallGroup v)=smallPacket v:=by
    unfold explicitPacket smallPacket;rw [small_states i]
  have sound:=explicit_sound (smallGroup v) (small_nodup.filter _)
    (fun p hp=>((small_spec p).mp (List.mem_filter.mp hp).1).2) (eq ▸ small_caps i)
  simpa only [eq,small_set lim] using sound

end LegendreP2.Rosser.Groups
