module

public import LegendreP2.JointStreamRule

@[expose] public section

namespace LegendreP2.Joint.Packed.Stream
open Finset FiniteSieve FiniteTriangle Greaves MarkBuckets Cutpoints BlockSieve
open FiniteSieve.Packed (Pair)
open SimdWords (digit checkedMulDiv)
open Simd (Agrees words)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
variable [Layout]

def fromBase (seed : ℕ→Table) (low : ℕ) : ℕ→Table
  | 0=> seed low
  | i+1=>step Grid.Q (low+639) (group i) (fromBase seed low i)

private theorem harden {n top a b : ℕ} {g : Group} {t : Table}
    (ab : a≤b) (cert : GroupCertificate Grid.Q top (bucket a b) g 1)
    (old : Sound Grid.Q n top (First.prior a) t) :
    Sound Grid.Q n top (First.prior b) (step Grid.Q top g t) := by
  have result := weighted_step cert (hard_start old) (fun m=>by
    unfold oldWeight; split_ifs
    · exact div_nonneg (mul_nonneg (by norm_num) (le_max_left ..)) (radius_pos n).le
    · rfl) (by norm_num) (le_refl _) (by decide) (fun p hp=>(Nat.mem_primesBelow.mp hp).2) First.bucket_disjoint
  have weights (m : ℕ) :
      oldWeight n (First.prior a) m*softFactor (bucket a b) 1 m =
        oldWeight n (First.prior a ∪ bucket a b) m := by
    have null : ((bucket a b).filter (·∣m)).card=0 ↔ Rough (bucket a b) m := by
      simp [Rough,Finset.filter_eq_empty_iff]
    have union : Rough (First.prior a ∪ bucket a b) m ↔ Rough (First.prior a) m ∧ Rough (bucket a b) m := by
      simp only [Rough,Finset.mem_union]; aesop
    by_cases ha : Rough (First.prior a) m <;> by_cases hb : Rough (bucket a b) m
    all_goals first
      | simp [oldWeight,softFactor,union,ha,hb,null.mpr hb]
      | simp [oldWeight,softFactor,union,ha,hb,mt null.mp hb]
  rw [show (fun m=>oldWeight n (First.prior a) m*softFactor (bucket a b) 1 m)=
    oldWeight n (First.prior a ∪ bucket a b) from funext weights,First.prior_union ab] at result
  exact result


private theorem fromBase_sound {seed : ℕ→Table} {C : ℝ} (hd : Dusart56 C) {n low : ℕ} (lo : 4096≤low) (hi : low≤E)
    (first : Sound Grid.Q n (low+639) (First.prior (Stream.level 0)) (seed low)) (i : ℕ) :
    Sound Grid.Q n (low+639) (First.prior (Stream.level i)) (fromBase seed low i) := by
  induction i with
  | zero => exact first
  | succ i ih => rw [fromBase]; exact @harden _ n (low+639) (Stream.level i) (Stream.level (i+1)) (group i) (fromBase seed low i) (level_mono i) (group_cert hd (by dsimp [E] at hi;unfold stop;omega) i) ih

private theorem fromBase_slice {seed : ℕ→Table} {low : ℕ} (hi : low≤E) (shift : seed low=slice (seed E) (E-low)) (i : ℕ) : fromBase seed low i = slice (fromBase seed E i) (E-low) := by
  induction i with
  | zero => exact shift
  | succ i ih =>
    rw [fromBase,fromBase,ih,←step_slice Grid.Q (E+639) (group i) (fromBase seed E i) (l:=E-low) (by omega)]
    rw [show E+639-(E-low)=low+639 by omega]

private theorem fromBase_next {seed : ℕ→Table} (i : ℕ) {prev next : Pair}
    (ag : Agrees words (count-1) (strideTable 4 (fromBase seed E i)) prev)
    (hx : Simd.stage words (count-1) (First.compressed (group i)) prev=some next) :
    Agrees words (count-1) (strideTable 4 (fromBase seed E (i+1))) next := by
  have al:=level_four (i+1)
  have pos:=level_min (i+1)
  have sh : 0<(First.compressed (group i)).score := by
    change 0<(group i).score/4
    rw [group_score];omega
  have done:=Simd.stage_agrees Simd.words_correct sh ag hx
  have proj (t : Table) : First.projection 0 t=strideTable 4 t := by simp [First.projection,slice,strideTable]
  have atStep:=SoftRows.projection_step 2464 (l:=0) (Nat.zero_le _) (g:=group i) (group_score i ▸ al) (fromBase seed E i)
  rw [proj,proj] at atStep
  exact Eq.mp (congrArg (fun t=>Agrees words (count-1) t next) atStep) done

theorem true_empty {seed : ℕ→Table} {C : ℝ} (hd : Dusart56 C) {n low i : ℕ} (lo : 4096≤low)
    (hi : low≤E) (first : Sound Grid.Q n (low+639) (First.prior (Stream.level 0)) (seed low))
    (shift : seed low=slice (seed E) (E-low)) {w : Pair}
    (ag : Agrees words (count-1) (strideTable 4 (fromBase seed E i)) w) : EmptyBounds n low i w := by
  intro d x cl
  obtain ⟨pd,xl,lb,ds,cp⟩:=cl
  have lim : 4*x-(E-low)≤low+639 := by dsimp only [count,E] at xl hi ⊢;omega
  have addr : E-low+(4*x-(E-low))=4*x := by omega
  have a:=(fromBase_sound hd lo hi first i) d _ pd lim ds cp
  have r:=ag x (by omega)
  change (fromBase seed E i).pos (4*x)=(SimdWords.digit w.a x:ℤ) ∧
    (fromBase seed E i).neg (4*x)= -(SimdWords.digit w.b x:ℤ) at r
  have plus:=a true
  have minus:=a false
  rw [fromBase_slice hi shift,Table.atSign] at plus minus
  simp only [if_true,Bool.false_eq_true,if_false,slice,addr,r.1,r.2,Int.cast_neg,Int.cast_natCast,
    sign,mul_one,mul_neg,neg_mul] at plus minus
  unfold emptyMass signedMass FiniteSieve.mass at *
  simp only [sign,if_true,one_mul] 
  constructor <;> linarith only [plus,minus]


private theorem transition_data {baseW : Pair} {s next : State} {i : ℕ}
    (h : update baseW s (group i)=some next) :
    ∃c₁ c₂, Simd.stage words (count-1) (First.compressed (group i)) s.hard=some next.hard ∧
      SimdWords.checkedMulDiv count s.hard.a ((group i).high 1) true=some c₁ ∧
      SimdWords.checkedMulDiv count s.hard.a ((group i).high 2) true=some c₂ ∧
      ∀m≤1,∀u,(rule (group i) m u).run count coords (regs baseW s next.hard c₁ c₂)=some (next.word m u) := by
  simp only [update,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨after,ha,c₁,h₁,c₂,h₂,up,hu,down,hd,r,hr,t,ht,rfl⟩:=h
  refine ⟨c₁,c₂,ha,h₁,h₂,?_⟩
  intro m hm u
  interval_cases m <;> cases u
  · exact hd
  · exact hu
  · exact ht
  · exact hr

/-- A new verified hard seed can use the same two-sided joint sieve and actual
medium supports at every stage. The functions need only certify this square window. -/
theorem sound {seed : ℕ→Table} {baseW : Pair} {states : ℕ→State} {C : ℝ} (hd : Dusart56 C) {n low : ℕ} (lo : 4096≤low) (hi : low≤E)
    (first : Sound Grid.Q n (low+639) (First.prior (Stream.level 0)) (seed low))
    (shift : seed low=slice (seed E) (E-low))
    (baseAg : Agrees words (count-1) (strideTable 4 (seed E)) baseW)
    (init : start baseW=some (states 0)) (i : ℕ)
    (steps : ∀ j, j < i → update baseW (states j) (group j)=some (states (j+1))) :
    Agrees words (count-1) (strideTable 4 (fromBase seed E i)) (states i).hard ∧
      StateSound n low i (states i) := by
  have baseOK:=true_empty (i:=0) hd lo hi first shift baseAg
  induction i with
  | zero =>
    refine ⟨?_,start_sound baseOK init⟩
    have hard : (states 0).hard=baseW := by
      simp only [start,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at init
      obtain ⟨_,_,_,_,_,_,_,_,eq⟩:=init
      rw [←eq]
    exact hard ▸ baseAg
  | succ i ih =>
    obtain ⟨ag,ss⟩:=ih (fun j hj=>steps j (by omega))
    obtain ⟨c₁,c₂,sh,h₁,h₂,columns⟩:=transition_data (steps i (by omega))
    have next:=fromBase_next i ag sh
    have eh:=true_empty hd lo hi first shift ag
    have en:=true_empty hd lo hi first shift next
    refine ⟨next,?_⟩
    intro d x m cl hm anchor u
    rw [Expr.run_get _ _ cl.live (coords_get cl.live) (columns m hm u)]
    exact rule_sound hd h₁ h₂ baseOK eh en ss cl hm anchor u


end
end LegendreP2.Joint.Packed.Stream
