module

public import LegendreP2.RosserShortAxis
public import LegendreP2.BlockSieve

@[expose] public section

namespace LegendreP2.Rosser.Groups
open Finset BlockSieve
noncomputable section

abbrev Table := Bool→ℕ→ℝ
def gate (v : ℕ) (b : Bool) (j : ℕ) : Bool := !b || decide (3*v<j)
def move (v : ℕ) (c : ℝ) (f : Table) (b : Bool) (j : ℕ) :=
  if gate v b j then c*f (!b) (j-v) else 0
def path (v : ℕ) (c : ℝ) (f : Table) : ℕ→Table
  | 0=>f
  | n+1=>move v c (path v c f n)
def expansion (v : ℕ) (c : ℝ) (B : Finset ℕ) (f : Table) (b : Bool) (j : ℕ) :=
  ∑i∈range (B.card+1),coeff B i*path v c f i b j

private theorem e0 (B : Finset ℕ) : coeff B 0=1 := by simp [coeff,divisor]
private theorem elast (B : Finset ℕ) : coeff B (B.card+1)=0 := by simp [coeff,powersetCard_eq_empty.mpr (by omega : B.card<B.card+1)]

private theorem polynomial (n : ℕ) (p : ℝ) (a a' F : ℕ→ℝ)
    (base : a' 0=a 0) (step : ∀i,a' (i+1)=a (i+1)+p*a i) (last : a (n+1)=0) :
    (∑i∈range (n+2),a' i*F i)=
      (∑i∈range (n+1),a i*F i)+p*(∑i∈range (n+1),a i*F (i+1)) := by
  rw [sum_range_succ' (fun i=>a' i*F i),base]
  simp_rw [step,add_mul,mul_assoc,sum_add_distrib,←mul_sum]
  have eq := sum_range_succ' (fun i=>a i*F i) (n+1)
  rw [sum_range_succ,last,zero_mul,add_zero] at eq
  linarith only [eq]

/-- One sign parameter treats the signed independent sieve and the positive
support-mass operator on the same admissible paths. -/
theorem expansion_insert (v : ℕ) (c : ℝ) (B : Finset ℕ) {p : ℕ} (hp:p∉B)
    (f : Table) (b : Bool) (j : ℕ) :
    expansion v c (Insert.insert p B) f b j =
      expansion v c B f b j+(p:ℝ)⁻¹*move v c (expansion v c B f) b j := by
  unfold expansion
  rw [card_insert_of_notMem hp,polynomial B.card (p:ℝ)⁻¹ (coeff B) (coeff (Insert.insert p B))
    (fun i=>path v c f i b j) (by rw [e0,e0]) (fun i=>coeff_insert B p i hp) (elast B)]
  unfold move
  by_cases pass : gate v b j
  · simp only [path,move,if_pos pass]
    congr 1;congr 1;rw [mul_sum]
    apply sum_congr rfl;intro i hi;ring
  · simp [path,move,pass]

def step (v : ℕ) (cut : ℕ→Bool) (p : ℕ) : SieveStep := ⟨p,v,cut⟩
def steps (v : ℕ) (ps : List ℕ) := ps.map (step v (fun _=>false))
def read (b : Band) : Table := fun u j=>if u then b.upper j else b.lower j
def model := evaluate (fun s=>(s.prime:ℝ)⁻¹)

/-- Uncut equal-score primes can be added in any order. The expansion is the
one of the actual one-prime Rosser operators against the older sieve. -/
theorem model_expansion (ss : List SieveStep) (v : ℕ) (ps : List ℕ) (nd : ps.Nodup)
    (b : Bool) (j : ℕ) :
    read (model (steps v ps++ss)) b j=expansion v (-1) ps.toFinset (read (model ss)) b j := by
  induction ps generalizing b j with
  | nil=>simp [steps,expansion,e0,path]
  | cons p ps ih=>
    obtain ⟨hp,nt⟩:=List.nodup_cons.mp nd
    have eq:=expansion_insert v (-1) ps.toFinset (p:=p) (by simpa using hp) (read (model ss)) b j
    rw [List.toFinset_cons,eq,←ih nt]
    change read (Rosser.insert (step v (fun _=>false) p) (p:ℝ)⁻¹ (model (steps v ps++ss))) b j=_
    cases b <;> by_cases test:3*v<j <;> simp [read,Rosser.insert,step,move,gate,test,←ih nt,sub_eq_add_neg]

def maskedSteps (v : ℕ) (cut : ℕ→Bool) : List ℕ→List SieveStep
  | []=>[]
  | p::ps=>step v cut p::steps v ps

def mask (cut : ℕ→Bool) (f : Table) : Table :=
  fun b j=>if !b && cut j then 0 else f b j

theorem masked_model (ss : List SieveStep) (v : ℕ) (cut : ℕ→Bool) (p : ℕ) (ps : List ℕ)
    (nd : (p::ps).Nodup) (b : Bool) (j : ℕ) :
    read (model (maskedSteps v cut (p::ps)++ss)) b j =
      mask cut (expansion v (-1) (p::ps).toFinset (read (model ss))) b j := by
  have eq:=(model_expansion ss v (p::ps) nd)
  have funEq : read (model (steps v (p::ps)++ss)) =
      expansion v (-1) (p::ps).toFinset (read (model ss)) := funext (fun u=>funext (eq u))
  rw [←funEq]
  cases b <;> by_cases h : cut j <;> simp [mask,model,steps,maskedSteps,read,evaluate,Rosser.insert,step,h]

end
end LegendreP2.Rosser.Groups
