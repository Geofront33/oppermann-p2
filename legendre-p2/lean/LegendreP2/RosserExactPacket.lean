module

public import LegendreP2.RosserImplicitPacket

@[expose] public section

namespace LegendreP2.Rosser.Groups
open Finset BlockSieve
noncomputable section

structure ExplicitState where
  lanes : Array (ℕ×ℕ)
  rho : ℕ
  deriving DecidableEq

def ExplicitState.cell (a : ExplicitState) (i : ℕ) := a.lanes[i]?.getD (0,0)

def exactSeed : ExplicitState := ⟨#[(Q,Q)],Q⟩

def appendPrime (p : ℕ) (a : ExplicitState) : ExplicitState :=
  ⟨Array.ofFn (fun i:Fin 21=>
    if i=0 then (Q,Q) else
    let x:=a.cell i
    let y:=a.cell (i.val-1)
    (x.1+y.1/p,x.2+Elementary.up y.2 p)),Elementary.up (a.rho*p) (p-1)⟩

def exactRun : List ℕ→ExplicitState
  | []=>exactSeed
  | p::ps=>appendPrime p (exactRun ps)

def packetOf (a : ExplicitState) (count : ℕ) : Packet :=
  ⟨fun i=>(a.cell i).2,fun i=>min (a.cell i).2 (((a.cell i).2-(a.cell (i+1)).1)+(a.cell (i+2)).2),a.rho,decide (18<count)⟩

def explicitPacket (ps : List ℕ) := packetOf (exactRun ps.reverse) ps.length

private theorem cell_succ (p : ℕ) (a : ExplicitState) {i : ℕ} (hi:i<20) :
  (appendPrime p a).cell (i+1)=((a.cell (i+1)).1+(a.cell i).1/p,
    (a.cell (i+1)).2+Elementary.up (a.cell i).2 p) := by
  have bound:i+1<21:=by omega
  have nz:(⟨i+1,bound⟩:Fin 21)≠0:=fun e=>Nat.succ_ne_zero i (congrArg Fin.val e)
  unfold ExplicitState.cell appendPrime
  rw [Array.getElem?_ofFn,dif_pos bound];simp only [if_neg nz,Option.getD_some,Nat.add_sub_cancel];rfl

private theorem exact_bounds (ps : List ℕ) (nd:ps.Nodup) (pr:∀p∈ps,p.Prime) :
    (exactRun ps).cell 0=(Q,Q) ∧
    (∀i≤20, ((exactRun ps).cell i).1≤(Q:ℝ)*coeff ps.toFinset i ∧
      (Q:ℝ)*coeff ps.toFinset i≤((exactRun ps).cell i).2) ∧
    (V ps.toFinset)⁻¹*Q≤(exactRun ps).rho := by
  induction ps with
  | nil=>
    refine ⟨rfl,?_,?_⟩
    · intro i _;cases i with
      | zero=>simp [exactRun,exactSeed,ExplicitState.cell,coeff,divisor]
      | succ i=>simp [exactRun,exactSeed,ExplicitState.cell,coeff,powersetCard_eq_empty.mpr (by simp : (∅:Finset ℕ).card < i+1)]
    · simp [exactRun,exactSeed,V]
  | cons p ps ih=>
    obtain ⟨np,ns⟩:=List.nodup_cons.mp nd
    have hp:=pr p List.mem_cons_self
    have absent:p∉ps.toFinset:=by simpa using np
    have pp:0<(p:ℝ):=Nat.cast_pos.mpr hp.pos
    have one:1<(p:ℝ):=Nat.one_lt_cast.mpr hp.one_lt
    obtain ⟨base,bounds,prod⟩:=ih ns (fun q hq=>pr q (List.mem_cons_of_mem p hq))
    have start:(exactRun (p::ps)).cell 0=(Q,Q):=by
      simp [exactRun,appendPrime,ExplicitState.cell,Array.getElem?_ofFn]
    refine ⟨start,?_,?_⟩
    · intro i lim
      cases i with
      | zero=>rw [start];simp [coeff,divisor]
      | succ i=>
        rw [exactRun,cell_succ p _ (by omega),List.toFinset_cons,coeff_insert _ _ _ absent]
        simp only [Nat.cast_add]
        have l:=bounds i (by omega)
        have u:=bounds (i+1) lim
        have dl:((((exactRun ps).cell i).1/p:ℕ):ℝ)≤(((exactRun ps).cell i).1:ℝ)/p := by
          apply (le_div_iff₀ pp).mpr;exact_mod_cast Nat.div_mul_le_self _ _
        have du:=DyadicBlockMachine.coeff_up ((exactRun ps).cell i).2 p hp.pos
        have A:=div_le_div_of_nonneg_right l.1 pp.le
        have B:=div_le_div_of_nonneg_right l.2 pp.le
        rw [mul_add,show (Q:ℝ)*((p:ℝ)⁻¹*coeff ps.toFinset i)=Q*coeff ps.toFinset i/p by ring]
        exact ⟨add_le_add u.1 (dl.trans A),add_le_add u.2 (B.trans du)⟩
    · rw [List.toFinset_cons,V,prod_insert absent,mul_inv_rev]
      have eq:(1-(p:ℝ)⁻¹)⁻¹=(p:ℝ)/((p:ℝ)-1):= by
        rw [show 1-(p:ℝ)⁻¹=((p:ℝ)-1)/p by field_simp,inv_div]
      rw [eq]
      have ceil:=DyadicBlockMachine.coeff_up ((exactRun ps).rho*p) (p-1) (Nat.sub_pos_of_lt hp.one_lt)
      push_cast [Nat.cast_sub hp.one_lt.le] at ceil
      apply le_trans _ ceil
      change (V ps.toFinset)⁻¹*((p:ℝ)/(p-1))*Q≤_
      calc
        _ = ((V ps.toFinset)⁻¹*Q)*p/(p-1) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right prod pp.le) (by linarith)

private theorem one_mass (B : Finset ℕ) : coeff B 1=∑p∈B,(p:ℝ)⁻¹ := by
  induction B using Finset.induction_on with
  | empty=>simp [coeff,powersetCard_eq_empty.mpr (by decide : (∅:Finset ℕ).card < 1)]
  | insert p B hp ih=>
    rw [show 1=0+1 from rfl,coeff_insert _ _ _ hp,sum_insert hp,ih]
    simp [coeff,divisor,add_comm]

theorem explicit_sound (ps : List ℕ) (nd:ps.Nodup) (pr:∀p∈ps,p.Prime)
    (small:(explicitPacket ps).ell 1≤Q) : (explicitPacket ps).Sound ps.toFinset := by
  let a:=exactRun ps.reverse
  obtain ⟨base,bounds,prod⟩:=exact_bounds ps.reverse (by simpa) (by simpa)
  rw [List.toFinset_reverse] at bounds prod
  have qp:0<(Q:ℝ):=Nat.cast_pos.mpr qpos
  have pr':∀p∈ps.toFinset,p.Prime:=by simpa using pr
  refine ⟨pr',?_,congrArg Prod.snd base,?_,?_,?_,?_⟩
  · change (a.cell 1).2≤Q at small
    have cap:((a.cell 1).2:ℝ)≤Q:=by exact_mod_cast small
    have lim:Q*coeff ps.toFinset 1≤(a.cell 1).2:= (bounds 1 (by decide)).2
    rw [←one_mass];nlinarith only [cap,lim,qp]
  · intro i h;apply (le_div_iff₀ qp).mpr
    simpa [mul_comm,explicitPacket,packetOf] using (bounds i (by omega)).2
  · intro i h;change remainder _ _≤(min (a.cell (i+1)).2 (((a.cell (i+1)).2-(a.cell (i+2)).1)+(a.cell (i+3)).2):ℕ)/(Q:ℝ)
    rw [Nat.cast_min,←min_div_div_right qp.le]
    have rem:=remainder_bounds ps.toFinset pr' i
    apply le_min
    · apply (rem.trans (min_le_left ..)).trans
      apply (le_div_iff₀ qp).mpr;simpa [a,mul_comm] using (bounds (i+1) (by omega)).2
    · apply (rem.trans (min_le_right ..)).trans
      apply (le_div_iff₀ qp).mpr;rw [Nat.cast_add]
      have sub:( ↑(a.cell (i+1)).2:ℝ)-(a.cell (i+2)).1≤(((a.cell (i+1)).2-(a.cell (i+2)).1:ℕ):ℝ):=by
        by_cases e:(a.cell (i+2)).1≤(a.cell (i+1)).2
        · rw [Nat.cast_sub e]
        · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero];exact sub_nonpos.mpr (Nat.cast_le.mpr (by omega))
      dsimp only [a] at sub ⊢
      linarith only [sub,(bounds (i+1) (by omega)).2,(bounds (i+2) (by omega)).1,(bounds (i+3) (by omega)).2]
  · exact (le_div_iff₀ qp).mpr prod
  · intro ht;have t:¬18<ps.length:=of_decide_eq_false ht
    exact ps.toFinset_card_le.trans (by omega)

end
end LegendreP2.Rosser.Groups
