module

public import LegendreP2.JointMediumGeometry

@[expose] public section

namespace LegendreP2.Joint.Packed.Stream
open Finset FiniteSieve FiniteTriangle Greaves MarkBuckets Cutpoints BlockSieve
open FiniteSieve.Packed (Pair)
open SimdWords (digit checkedMulDiv)
open Simd (Agrees words)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
def gate (last : ℕ→ℕ) : ℕ→ℕ
  | 0=>2048
  | i+1=>last i

/-- All score partitions start at the fixed roughness cutoff and must supply
actual prime group certificates with scores divisible by the lane stride. -/
class Layout where
  last : ℕ→ℕ
  descriptor : ℕ→Group
  grow : ∀i,gate last i≤last i
  aligned : ∀i,4∣last i
  label : ∀i,(descriptor i).score=last i
  certificate : ∀{C : ℝ},Dusart56 C→∀i,GroupCertificate Grid.Q stop
    (bucket (gate last i) (last i)) (descriptor i) 1

variable [Layout]

def level (i : ℕ) := gate Layout.last i
def group (i : ℕ) := Layout.descriptor i

theorem level_mono (i : ℕ) : level i≤level (i+1) := Layout.grow i
theorem level_min (i : ℕ) : 2048≤level i := by
  induction i with
  | zero=>rfl
  | succ i ih=>exact ih.trans (level_mono i)
theorem level_four (i : ℕ) : 4∣level i := by
  cases i with
  | zero=>exact (by decide : 4∣2048)
  | succ i=>exact Layout.aligned i
theorem group_score (i : ℕ) : (group i).score=level (i+1) := Layout.label i
theorem group_cert {C : ℝ} (hd : Dusart56 C) {top : ℕ} (lim : top≤stop) (i : ℕ) :
    GroupCertificate Grid.Q top (bucket (level i) (level (i+1))) (group i) 1 := by
  have h:=Layout.certificate hd i
  exact ⟨h.score_pos,fun t=>h.full (t.trans lim),h.primes,h.scored,fun j hj=>h.enclosure j (hj.trans lim)⟩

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

def medium (i : ℕ) := bucket 2048 (level i)
def block (i : ℕ) := bucket (level i) (level (i+1))
def charge : ℕ→ℕ→ℝ
  | 0,_=>0
  | i+1,q=>if q∈block i then (level (i+1)-rebate:ℕ) else charge i q

theorem joined (i : ℕ) : base∪medium i=First.prior (level i) := First.prior_union (level_min i)
theorem medium_zero : medium 0=∅ := by
  exact Packed.medium_zero

private theorem edge_mono' {a b : ℕ} (h : a≤b) : edge a≤edge b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num))

theorem medium_succ (i : ℕ) : medium i∪block i=medium (i+1) := by
  ext q
  simp only [medium,block,mem_union,bucket_mem]
  constructor
  · rintro (⟨pr,z,h⟩|⟨pr,h,b⟩)
    · exact ⟨pr,z,h.trans_le (edge_mono' (level_mono i))⟩
    · exact ⟨pr,(edge_mono' (level_min i)).trans h,b⟩
  · rintro ⟨pr,z,h⟩
    by_cases l : (q:ℝ)<edge (level i)
    · exact Or.inl ⟨pr,z,l⟩
    · exact Or.inr ⟨pr,le_of_not_gt l,h⟩

theorem medium_disjoint (i : ℕ) : Disjoint (medium i) (block i) := by
  apply disjoint_left.mpr
  intro q h b
  exact (bucket_mem.mp h).2.2.not_ge (bucket_mem.mp b).2.1

theorem charge_old {i q : ℕ} (h : q∈medium i) : charge (i+1) q=charge i q := by
  rw [charge,if_neg (Finset.disjoint_left.mp (medium_disjoint i) h)]
theorem charge_block {i q : ℕ} (h : q∈block i) : charge (i+1) q=(level (i+1)-rebate:ℕ) := by
  rw [charge,if_pos h]

theorem charge_bounds {i q : ℕ} (h : q∈medium i) :
    0≤charge i q ∧ score q-rebate≤charge i q ∧ charge i q≤(level i-rebate:ℕ) := by
  induction i with
  | zero => simp [medium_zero] at h
  | succ i ih =>
    rw [←medium_succ,mem_union] at h
    rcases h with old|new
    · rw [charge_old old]
      obtain ⟨a,b,c⟩:=ih old
      exact ⟨a,b,c.trans (by exact_mod_cast Nat.sub_le_sub_right (level_mono i) rebate)⟩
    · rw [charge_block new]
      have hlow:=level_min (i+1)
      have enough : rebate≤level (i+1) := by unfold rebate;omega
      have sc:=(in_bucket_score new).2
      rw [Nat.cast_sub enough]
      exact ⟨by exact_mod_cast Nat.zero_le _,by linarith,le_rfl⟩

theorem valid_old {i low d x j : ℕ} (cl : Cell low (i+1) d x)
    {U : Finset ℕ} (hU : U∈(block i).powersetCard j)
    (fits : 4*x+j*level (i+1)≤stop) :
    Cell low i (d*divisor U) (x+j*(level (i+1)/4)) := by
  obtain ⟨sub,ct⟩:=mem_powersetCard.mp hU
  let v:=level (i+1)
  have al : 4*(v/4)=v:=Nat.mul_div_cancel' (level_four (i+1))
  have addr : 4*(x+j*(v/4))=4*x+j*v := by rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm 4 j,Nat.mul_assoc,al]
  have powbound (p : ℕ) (hp : p∈block i) : p^128≤2^v := by
    obtain ⟨pr,_,lt⟩:=bucket_mem.mp hp
    change (p:ℕ)^128≤2^(level (i+1))
    have r:=(pow_le_pow_left₀ (Nat.cast_nonneg p : 0≤(p:ℝ)) lt.le 128)
    rw [edge,←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)] at r
    norm_num only [Nat.cast_ofNat] at r
    rw [show (level (i+1):ℝ)/128*128=level (i+1) by ring,Real.rpow_natCast] at r
    exact_mod_cast r
  have ps : (divisor U)^128≤2^(j*v) := by
    rw [←ct,pow_mul]
    simpa only [divisor,prod_pow,prod_const] using
      (prod_le_prod' (s:=U) (f:=fun p=>p^128) (g:=fun _=>2^v) (fun p hp=>powbound p (sub hp)))
  have pos : 0<divisor U:=prod_pos fun p hp=>(bucket_mem.mp (sub hp)).1.pos
  have incl (p : ℕ) (hp : p∈First.prior (level i)) : p∈First.prior (level (i+1)) :=
    First.prior_union (level_mono i) ▸ mem_union_left _ hp
  have sc:=cl.score
  have begin_:=cl.starts
  change Cell low i (d*divisor U) (x+j*(v/4))
  refine ⟨Nat.mul_pos cl.pos pos,?_,?_,?_,?_⟩
  · change 4*x+j*v≤26239 at fits; unfold count;omega
  · omega
  · rw [addr,show 4*x+j*v-(E-low)=(4*x-(E-low))+j*v by omega,mul_pow,pow_add]
    exact Nat.mul_le_mul sc ps
  · intro p hp
    apply Nat.coprime_mul_iff_left.mpr ⟨cl.cop p (incl p hp),?_⟩
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    exact (Nat.coprime_primes (bucket_mem.mp (sub hq)).1 (Nat.mem_primesBelow.mp hp).2).mpr
      (fun eq=>Finset.disjoint_left.mp First.bucket_disjoint (sub hq) (eq ▸ hp))

theorem cell_previous {i low d x : ℕ} (cl : Cell low (i+1) d x) : Cell low i d x := by
  refine ⟨cl.pos,cl.live,cl.starts,cl.score,?_⟩
  intro p h;apply cl.cop
  rw [←First.prior_union (level_mono i)]
  exact mem_union_left _ h

theorem cell_base {i low d x : ℕ} (cl : Cell low i d x) : Cell low 0 d x := by
  refine ⟨cl.pos,cl.live,cl.starts,cl.score,?_⟩
  intro p h;apply cl.cop
  rw [←joined];exact mem_union_left _ h

end
end LegendreP2.Joint.Packed.Stream
