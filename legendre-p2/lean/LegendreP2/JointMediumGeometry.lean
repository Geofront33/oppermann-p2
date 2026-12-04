module

public import LegendreP2.JointHardMedium

@[expose] public section

namespace LegendreP2.Joint.Packed
open Finset FiniteSieve FiniteTriangle Greaves MarkBuckets Cutpoints BlockSieve
open scoped Classical
noncomputable section

def base := First.prior 2048
def medium (i : ℕ) := bucket 2048 (level i)
def block (i : ℕ) := bucket (level i) (level (i+1))
def charge : ℕ→ℕ→ℝ
  | 0,_=>0
  | i+1,q=>if q∈block i then (level (i+1)-rebate:ℕ) else charge i q

theorem joined (i : ℕ) : base∪medium i=First.prior (level i) := First.prior_union (level_min i)
theorem medium_zero : medium 0=∅ := by
  ext p; simp [medium,level,bucket]

theorem bucket_mem {a b q : ℕ} : q∈bucket a b ↔ q.Prime ∧ edge a≤q ∧ (q:ℝ)<edge b := by
  simp only [bucket,mem_filter,mem_range,Nat.lt_succ_iff]
  exact ⟨And.right,fun h=>⟨Nat.le_floor h.2.2.le,h⟩⟩

theorem in_bucket_score {a b q : ℕ} (h : q∈bucket a b) : (a:ℝ)≤score q ∧ score q<b := by
  obtain ⟨pr,lo,hi⟩:=bucket_mem.mp h
  have pos : 0<(q:ℝ) := by exact_mod_cast pr.pos
  have l:=(Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) pos).mpr lo
  have u:=(Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) pos).mpr hi
  unfold score;constructor <;> linarith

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
end LegendreP2.Joint.Packed
