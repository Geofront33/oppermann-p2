module

public import LegendreP2.JointProgram
public import LegendreP2.JointLinear

@[expose] public section

namespace LegendreP2.Joint.Packed
open Finset FiniteSieve FiniteTriangle Greaves MarkBuckets Cutpoints BlockSieve
open FiniteSieve.Packed (Pair)
open Simd (Agrees words)
noncomputable section
set_option maxHeartbeats 1400000

theorem level_min (i : ℕ) : 2048≤level i := by unfold level;split_ifs <;> omega
theorem level_mono (i : ℕ) : level i≤level (i+1) := by unfold level;split_ifs <;> omega
theorem level_four (i : ℕ) : 4∣level i := by unfold level;split_ifs <;> omega
theorem group_score (i : ℕ) : (group i).score=level (i+1) := by unfold group;split <;> rfl

theorem group_cert {C : ℝ} (hd : Dusart56 C) {top : ℕ} (lim : top≤stop) (i : ℕ) :
    GroupCertificate Grid.Q top (bucket (level i) (level (i+1))) (group i) 1 := by
  unfold group
  split_ifs with low
  · apply First.cell_certificate
    · have :=level_min (i+1);omega
    · unfold level;split_ifs <;> omega
  · have lo : 2816≤level i := by unfold level;split_ifs <;> omega
    have h:=Analytic.certificate (top:=stop) hd (by decide : 0<Grid.Q) lo (level_mono i)
    exact ⟨h.score_pos,fun t=>h.full (t.trans lim),h.primes,h.scored,fun j hj=>h.enclosure j (hj.trans lim)⟩

def flow (low : ℕ) : ℕ→Table
  | 0=> Joint25600.baseTable low 448
  | i+1=>step Grid.Q (low+639) (group i) (flow low i)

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


theorem flow_sound {C : ℝ} (hd : Dusart56 C) {n low : ℕ} (lo : 4096≤low) (hi : low≤E)
    (hl : 2^low≤(n+1)^128) (i : ℕ) :
    Sound Grid.Q n (low+639) (First.prior (level i)) (flow low i) := by
  induction i with
  | zero => rw [flow,show level 0=256+4*448 by decide]; exact @Joint25600.base_sound low n lo hl 448 (by decide)
  | succ i ih => rw [flow]; exact @harden n (low+639) (level i) (level (i+1)) (group i) (flow low i) (level_mono i) (group_cert hd (by dsimp [E] at hi;unfold stop;omega) i) ih

theorem flow_slice {low : ℕ} (hi : low≤E) (i : ℕ) : flow low i = slice (flow E i) (E-low) := by
  induction i with
  | zero => exact Joint25600.hard_slice hi 448
  | succ i ih =>
    rw [flow,flow,ih,←step_slice Grid.Q (E+639) (group i) (flow E i) (l:=E-low) (by omega)]
    rw [show E+639-(E-low)=low+639 by omega]

theorem flow_agree_next (i : ℕ) {prev next : Pair}
    (ag : Agrees words (count-1) (strideTable 4 (flow E i)) prev)
    (hx : Simd.stage words (count-1) (First.compressed (group i)) prev=some next) :
    Agrees words (count-1) (strideTable 4 (flow E (i+1))) next := by
  have al:=level_four (i+1)
  have pos:=level_min (i+1)
  have sh : 0<(First.compressed (group i)).score := by
    change 0<(group i).score/4
    rw [group_score];omega
  have done:=Simd.stage_agrees Simd.words_correct sh ag hx
  have proj (t : Table) : First.projection 0 t=strideTable 4 t := by simp [First.projection,slice,strideTable]
  have atStep:=SoftRows.projection_step 2464 (l:=0) (Nat.zero_le _) (g:=group i) (group_score i ▸ al) (flow E i)
  rw [proj,proj] at atStep
  exact Eq.mp (congrArg (fun t=>Agrees words (count-1) t next) atStep) done

/-- A shifted modulus is legitimate when its 128th power lies below the
physical score available on the row's own triangle. -/
structure Cell (low i d x : ℕ) : Prop where
  pos : 0<d
  live : x<count
  starts : E-low ≤ 4*x
  score : d^128≤2^(4*x-(E-low))
  cop : ∀p∈First.prior (level i),d.Coprime p

def EmptyBounds (n low i : ℕ) (w : Pair) : Prop :=
  ∀d x,Cell low i d x →
    emptyMass Grid.Q n d (First.prior (level i))≤(SimdWords.digit w.a x:ℝ) ∧
    -emptyMass Grid.Q n d (First.prior (level i))≤ -(SimdWords.digit w.b x:ℝ)

theorem empty_bounds {C : ℝ} (hd : Dusart56 C) {n low i : ℕ} (lo : 4096≤low)
    (hi : low≤E) (hl : 2^low≤(n+1)^128) {w : Pair}
    (ag : Agrees words (count-1) (strideTable 4 (flow E i)) w) : EmptyBounds n low i w := by
  intro d x cl
  obtain ⟨pd,xl,lb,ds,cp⟩:=cl
  have lim : 4*x-(E-low)≤low+639 := by dsimp only [count,E] at xl hi ⊢;omega
  have addr : E-low+(4*x-(E-low))=4*x := by omega
  have a:=(flow_sound hd lo hi hl i) d _ pd lim ds cp
  have r:=ag x (by omega)
  change (flow E i).pos (4*x)=(SimdWords.digit w.a x:ℤ) ∧
    (flow E i).neg (4*x)= -(SimdWords.digit w.b x:ℤ) at r
  have plus:=a true
  have minus:=a false
  rw [flow_slice hi,Table.atSign] at plus minus
  simp only [if_true,Bool.false_eq_true,if_false,slice,addr,r.1,r.2,Int.cast_neg,Int.cast_natCast,
    sign,mul_one,mul_neg,neg_mul] at plus minus
  unfold emptyMass signedMass FiniteSieve.mass at *
  simp only [sign,if_true,one_mul] 
  constructor <;> linarith only [plus,minus]

end
end LegendreP2.Joint.Packed
