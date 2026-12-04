module

public import LegendreP2.JointFamilyProgram

@[expose] public section

namespace LegendreP2.Joint.Packed.Family
open Finset FiniteSieve FiniteTriangle Greaves MarkBuckets Cutpoints BlockSieve
open FiniteSieve.Packed (Pair)
open SimdWords (digit checkedMulDiv)
open Simd (Agrees words)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
variable [Shape]
abbrev gate := Stream.gate

def cutGate (ends : ℕ→ℕ) : ℕ→ℕ
  | 0=>2^16
  | i+1=>ends i

def band (a b : ℕ) := (Finset.Ico a b).filter Nat.Prime
def base := (2^16:ℕ).primesBelow


/-- All score partitions start at the fixed roughness cutoff and must supply
actual prime group certificates with scores divisible by the lane stride. -/
class Layout [Shape] where
  last : ℕ→ℕ
  ends : ℕ→ℕ
  descriptor : ℕ→Group
  cut_grow : ∀i,cutGate ends i≤ends i
  located : ∀i,∀p∈(cutGate ends i).primesBelow,(p:ℝ)<edge (gate last i)
  grow : ∀i,gate last i≤last i
  aligned : ∀i,4∣last i
  label : ∀i,(descriptor i).score=last i
  certificate : ∀{C : ℝ},Dusart56 C→∀i,GroupCertificate Grid.Q stop
    (band (cutGate ends i) (ends i)) (descriptor i) 1

variable [Layout]

def level (i : ℕ) := gate Layout.last i
def group (i : ℕ) := Layout.descriptor i

def boundary (i : ℕ) := cutGate Layout.ends i
def prior (i : ℕ) := (boundary i).primesBelow
def medium (i : ℕ) := band (2^16) (boundary i)
def block (i : ℕ) := band (boundary i) (boundary (i+1))

theorem cut_mono (i : ℕ) : boundary i≤boundary (i+1) := Layout.cut_grow i
theorem cut_min (i : ℕ) : 2^16≤boundary i := by
  induction i with
  | zero=>rfl
  | succ i ih=>exact ih.trans (cut_mono i)
omit [Shape] [Layout] in
theorem in_band {a b q : ℕ} : q∈band a b ↔ a≤q ∧ q<b ∧ q.Prime := by
  simp [band,Finset.mem_Ico,and_assoc]
theorem known {i q : ℕ} (h : q∈prior i) : (q:ℝ)<edge (level i) := Layout.located i q h
theorem prior_union (i : ℕ) : prior i∪block i=prior (i+1) := by
  ext q
  simp only [prior,block,mem_union,in_band,Nat.mem_primesBelow]
  have h:=cut_mono i
  by_cases q.Prime <;> simp_all <;> omega
theorem prior_disjoint (i : ℕ) : Disjoint (block i) (prior i) := by
  apply disjoint_left.mpr
  intro q b t
  exact (Nat.mem_primesBelow.mp t).1.not_ge (in_band.mp b).1

theorem medium_prior {i q : ℕ} (h : q∈medium i) : q∈prior i :=
  Nat.mem_primesBelow.mpr (in_band.mp h).2
theorem block_prior {i q : ℕ} (h : q∈block i) : q∈prior (i+1) :=
  Nat.mem_primesBelow.mpr (in_band.mp h).2
theorem actual_score {i q : ℕ} (h : q∈prior i) : score q<level i := by
  have pr:=(Nat.mem_primesBelow.mp h).2
  have sc:=(Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) (Nat.cast_pos.mpr pr.pos)).mpr (known h)
  unfold score;linarith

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
    GroupCertificate Grid.Q top (block i) (group i) 1 := by
  have h:=Layout.certificate hd i
  exact ⟨h.score_pos,fun t=>h.full (t.trans lim),h.primes,h.scored,fun j hj=>h.enclosure j (hj.trans lim)⟩

/-- A shifted modulus is legitimate when its 128th power lies below the
physical score available on the row's own triangle. -/
structure Cell (low i d x : ℕ) : Prop where
  pos : 0<d
  live : x<count
  starts : E-low ≤ 4*x
  score : d^128≤2^(4*x-(E-low))
  cop : ∀p∈prior i,d.Coprime p

def EmptyBounds (n low i : ℕ) (w : Pair) : Prop :=
  ∀d x,Cell low i d x →
    emptyMass Grid.Q n d (prior i)≤(SimdWords.digit w.a x:ℝ) ∧
    -emptyMass Grid.Q n d (prior i)≤ -(SimdWords.digit w.b x:ℝ)

def charge : ℕ→ℕ→ℝ
  | 0,_=>0
  | i+1,q=>if q∈block i then (level (i+1)-rebate:ℕ) else charge i q

theorem joined (i : ℕ) : base∪medium i=prior i := by
  ext q
  simp only [base,medium,prior,mem_union,in_band,Nat.mem_primesBelow]
  have h:=cut_min i
  by_cases q.Prime <;> simp_all <;> omega

theorem medium_zero : medium 0=∅ := by ext q;simp [medium,boundary,cutGate,band]

theorem medium_succ (i : ℕ) : medium i∪block i=medium (i+1) := by
  ext q
  simp only [medium,block,mem_union,in_band]
  have hi:=cut_min i;have h:=cut_mono i
  by_cases q.Prime <;> simp_all <;> omega

theorem medium_disjoint (i : ℕ) : Disjoint (medium i) (block i) := by
  apply disjoint_left.mpr
  intro q h b
  exact (in_band.mp h).2.1.not_ge (in_band.mp b).1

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
      have enough : rebate≤level (i+1) := Shape.rebate_le.trans hlow
      have sc:=actual_score (block_prior new)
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
    have lt:=known (block_prior hp)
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
  have pos : 0<divisor U:=prod_pos fun p hp=>(in_band.mp (sub hp)).2.2.pos
  have incl (p : ℕ) (hp : p∈prior i) : p∈prior (i+1) :=
    prior_union i ▸ mem_union_left _ hp
  have sc:=cl.score
  have begin_:=cl.starts
  change Cell low i (d*divisor U) (x+j*(v/4))
  refine ⟨Nat.mul_pos cl.pos pos,?_,?_,?_,?_⟩
  · change 4*x+j*v≤stop at fits;have c:=capacity;have cp:=count_pos;omega
  · omega
  · rw [addr,show 4*x+j*v-(E-low)=(4*x-(E-low))+j*v by omega,mul_pow,pow_add]
    exact Nat.mul_le_mul sc ps
  · intro p hp
    apply Nat.coprime_mul_iff_left.mpr ⟨cl.cop p (incl p hp),?_⟩
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    exact (Nat.coprime_primes (in_band.mp (sub hq)).2.2 (Nat.mem_primesBelow.mp hp).2).mpr
      (fun eq=>Finset.disjoint_left.mp (prior_disjoint i) (sub hq) (eq ▸ hp))

theorem cell_previous {i low d x : ℕ} (cl : Cell low (i+1) d x) : Cell low i d x := by
  refine ⟨cl.pos,cl.live,cl.starts,cl.score,?_⟩
  intro p h;apply cl.cop
  rw [←prior_union i]
  exact mem_union_left _ h

theorem cell_base {i low d x : ℕ} (cl : Cell low i d x) : Cell low 0 d x := by
  refine ⟨cl.pos,cl.live,cl.starts,cl.score,?_⟩
  intro p h;apply cl.cop
  rw [←joined];exact mem_union_left _ h

end
end LegendreP2.Joint.Packed.Family
