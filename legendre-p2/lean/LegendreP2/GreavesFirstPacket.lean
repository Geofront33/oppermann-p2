module

public import LegendreP2.GreavesFirstHard

@[expose] public section

namespace LegendreP2.Greaves.First
open Finset FiniteSieve FiniteTriangle MarkBuckets Cutpoints
noncomputable section
set_option maxRecDepth 30000

def V : ℝ := (J:ℝ)-2*Y

theorem zprior : prior Z=(2^20).primesBelow := by
  have e : edge (2560:ℕ)=(2:ℝ)^20 := by
    norm_num [edge,show (2560:ℝ)/128=(20:ℕ) by norm_num,Real.rpow_natCast]
  unfold prior;rw [e];norm_num

private theorem bucket_mem {a b p : ℕ} :
    p∈bucket a b ↔ p.Prime ∧ edge a≤p ∧ (p:ℝ)<edge b := by
  simp only [bucket,mem_filter,mem_range,Nat.lt_succ_iff]
  exact ⟨And.right,fun h=>⟨Nat.le_floor h.2.2.le,h⟩⟩

private theorem edge_mono {a b : ℕ} (h : a≤b) : edge a≤edge b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num))

private theorem partition_sets {a b : ℕ} (za : Z≤a) (ab : a≤b) :
    bucket Z a ∪ bucket a b=bucket Z b ∧ Disjoint (bucket Z a) (bucket a b) := by
  constructor
  · ext p;simp only [mem_union,bucket_mem]
    constructor
    · rintro (⟨pr,z,h⟩|⟨pr,h,b⟩)
      · exact ⟨pr,z,h.trans_le (edge_mono ab)⟩
      · exact ⟨pr,(edge_mono za).trans h,b⟩
    · rintro ⟨pr,z,h⟩
      by_cases l : (p:ℝ)<edge a
      · exact Or.inl ⟨pr,z,l⟩
      · exact Or.inr ⟨pr,le_of_not_gt l,h⟩
  · exact disjoint_left.mpr (fun _ hp hq =>(bucket_mem.mp hp).2.2.not_ge (bucket_mem.mp hq).2.1)

private theorem score_edge {a b p : ℕ} (hp : p∈bucket a b) : (a:ℝ)≤score p ∧ score p<b := by
  obtain ⟨pr,lo,hi⟩ := bucket_mem.mp hp
  have p0 : (0:ℝ)<p := by exact_mod_cast pr.pos
  have ge := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) p0).mpr lo
  have lt := (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) p0).mpr hi
  unfold score;constructor <;> linarith

private theorem nonneg_packet (B : Finset ℕ) (v : ℕ→ℝ) (r m : ℕ) :
    0≤packetFactor B (fun q=>alpha V Y r (v q)) m := by
  apply prod_nonneg
  intro q _
  apply sub_nonneg.mpr
  exact max_le (by norm_num) (min_le_left ..)

def PacketInv (n r a : ℕ) (t : Table) : Prop :=
  ∃ v : ℕ→ℝ, (∀q∈bucket Z a,score q≤v q) ∧
    WeightedSound Grid.Q n top (prior a)
      (fun m=>oldWeight n (2^20).primesBelow m * packetFactor (bucket Z a) (fun q=>alpha V Y r (v q)) m) t

theorem packet_start {n : ℕ} (lo : 2^start≤(n+1)^128) (r : ℕ) : PacketInv n r Z hardTable := by
  have em : bucket Z Z=∅ := by ext p;simp [bucket_mem]
  refine ⟨fun _=>0,by simp [em],?_⟩
  rw [zprior,em]
  simpa [packetFactor] using hard_start (hard_sound lo)

private theorem factor_congr (B : Finset ℕ) {f g : ℕ→ℝ} (h : ∀q∈B,f q=g q) (m : ℕ) :
    packetFactor B f m=packetFactor B g m := by
  apply prod_congr rfl
  intro q hq;rw [h _ (mem_filter.mp hq).1]

/-- One actual hard-to-soft transition for a contiguous prime-score bucket.
The witness v remembers the block's true score ceiling for each prime. -/
theorem packet_next {n r a b : ℕ} {t : Table} {g : Group}
    (old : PacketInv n r a t) (za : Z≤a) (ab : a≤b) (admit : Y+r+b≤J) (rY : r<Y)
    (s : g.score=b) (block : GroupCertificate Grid.Q top (bucket a b) g 1) :
    PacketInv n r b (step Grid.Q top (soften Grid.Q (T-r-b) (Y-r) g) t) := by
  obtain ⟨v,vh,table⟩ := old
  let A := bucket Z a
  let B := bucket a b
  let v' := fun q : ℕ=>if q∈B then (b:ℝ) else v q
  let rate := fun q=>alpha V Y r (v q)
  let rate' := fun q=>alpha V Y r (v' q)
  let x := (T-r-b:ℕ)
  let den := Y-r
  have dp : 0<den := by dsimp [den];omega
  have rr : (x:ℝ)/den=alpha V Y r (b:ℝ) := by
    rw [V,alpha_eq_rate rY (by unfold J Y;omega) admit]
    dsimp [x,den];rw [show T-r-b=J-(Y+r+b) by unfold T J Y;omega]
  have α0 : 0≤(x:ℝ)/den := by positivity
  have α1 : (x:ℝ)/den≤1 := by rw [rr];exact max_le (by norm_num) (min_le_left ..)
  have cert := groupCertificate_of_soften (num:=x) (den:=den) (by decide : 0<Grid.Q) dp
    block.score_pos block.full block.primes block.scored (fun i hi=>by simpa using block.enclosure i hi)
  have hw (m : ℕ) : 0≤oldWeight n (2^20).primesBelow m*packetFactor A rate m := by
    apply mul_nonneg _ (nonneg_packet _ _ _ _)
    unfold oldWeight;split_ifs
    · exact div_nonneg (mul_nonneg (by norm_num) (le_max_left ..)) (radius_pos _).le
    · rfl
  have h := weighted_step cert table hw α0 α1 (by decide)
    (fun p hp=>(Nat.mem_primesBelow.mp hp).2) bucket_disjoint
  have parts := partition_sets za ab
  have dis : Disjoint A B := parts.2
  have ident (m : ℕ) :
      packetFactor (bucket Z b) rate' m=packetFactor A rate m*softFactor B ((x:ℝ)/den) m := by
    rw [←parts.1,packet_union dis]
    have p := factor_congr A (f:=rate') (g:=rate) (fun p hp=>by simp [rate',rate,v',disjoint_left.mp dis hp]) m
    have q := factor_congr B (f:=rate') (g:=fun _=>(x:ℝ)/den) (fun p hp=>by simp [rate',v',hp,rr]) m
    rw [p,q,packet_block]
  refine ⟨v',?_,?_⟩
  · intro q hq
    rw [←parts.1,mem_union] at hq
    rcases hq with hq|hq
    · simpa [v',disjoint_left.mp dis hq] using vh q hq
    · have is : q∈B := hq
      simpa [v',is] using (score_edge hq).2.le
  · rw [prior_union ab] at h
    simpa only [rate',rate,ident,mul_assoc] using h

end
end LegendreP2.Greaves.First
